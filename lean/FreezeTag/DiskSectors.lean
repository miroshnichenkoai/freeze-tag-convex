import FreezeTag.DiskInterval
import FreezeTag.Fact1Proof
import FreezeTag.GaoLau

open Real Set

noncomputable section

namespace FreezeTag.Disk

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem exists_polar [FiniteDimensional ℝ V] (e : V ≃ₗ[ℝ] ℂ) (p : V) :
    ∃ t ∈ Ico 0 (2 * π), p = ‖p‖ • circlePt e t := by
  by_cases hp : p = 0
  · exact ⟨0, ⟨le_rfl, by positivity⟩, by simp [hp]⟩
  have hn := norm_ne_zero_iff.mpr hp
  have hu : ‖(‖p‖⁻¹ : ℝ) • p‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn]
  obtain ⟨t, ht, he⟩ := exists_angle e _ hu
  exact ⟨t, ht, by rw [he, smul_smul, mul_inv_cancel₀ hn, one_smul]⟩

theorem radial_hop {u v : V} (hv : ‖v‖ = 1) {r s : ℝ} (hr : 0 ≤ r) (hrs : r ≤ s) :
    ‖s • v - r • u‖ ≤ s - r + r * ‖v - u‖ := by
  have he : s • v - r • u = (s-r) • v + r • (v-u) := by module
  calc
    ‖s • v - r • u‖ ≤ ‖(s-r) • v‖ + ‖r • (v-u)‖ := he ▸ norm_add_le _ _
    _ = _ := by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hrs),
        Real.norm_of_nonneg hr, hv, mul_one]

structure DiskCoordinates (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] (L : ℝ) where
  direction : V → V
  coordinate : V → ℝ
  unit : ∀ p, ‖direction p‖ = 1
  polar : ∀ p, p = ‖p‖ • direction p
  bounds : ∀ p, coordinate p ∈ Icc 0 L
  chord : ∀ p q, ‖direction q - direction p‖ ≤ |coordinate q - coordinate p| ∧
    ‖direction q - direction p‖ ≤ L - |coordinate q - coordinate p|

def disk_coordinates [FiniteDimensional ℝ V] (e : V ≃ₗ[ℝ] ℂ) : DiskCoordinates V (perimeter e) := by
  choose t ht he using exists_polar e
  let s := fun p => arcLen e 0 (t p)
  refine ⟨fun p => circlePt e (t p), s, fun p => norm_circlePt .., he,
    fun p => ⟨arcLen_nonneg .., ?_⟩, ?_⟩
  · simpa [s, ← arcLen_full e 0] using arcLen_mono e (ht p).1 (ht p).2.le
  have ordered (p q : V) (h : t p ≤ t q) :
      ‖circlePt e (t q) - circlePt e (t p)‖ ≤ |s q - s p| ∧
      ‖circlePt e (t q) - circlePt e (t p)‖ ≤ perimeter e - |s q - s p| := by
    have order : s p ≤ s q := arcLen_mono e (ht p).1 h
    rw [abs_of_nonneg (sub_nonneg.mpr order)]
    have add := arcLen_add e (ht p).1 h
    have wrap : t q ≤ t p + 2 * π := by linarith [(ht q).2, (ht p).1]
    have full := arcLen_add e h wrap
    rw [arcLen_full] at full
    have last := dist_le_arcLen e wrap
    rw [circlePt_add_two_pi, norm_sub_rev] at last
    dsimp [s]; constructor <;> linarith [dist_le_arcLen e h]
  intro p q
  rcases le_total (t p) (t q) with h | h
  · exact ordered p q h
  · rw [norm_sub_rev, abs_sub_comm]; exact ordered q p h

def DiskCoordinates.rotate {L : ℝ} (C : DiskCoordinates V L) (a : ℝ) (ha : a ∈ Icc 0 L) :
    DiskCoordinates V L := by
  let s := fun p => if C.coordinate p < a then C.coordinate p + L - a else C.coordinate p - a
  refine ⟨C.direction, s, C.unit, C.polar, ?_, ?_⟩
  · intro p
    have hp := C.bounds p
    dsimp [s]; split <;> constructor <;> linarith [hp.1, hp.2, ha.1, ha.2]
  intro p q
  obtain ⟨h1,h2⟩ := C.chord p q
  have hp := C.bounds p
  have hq := C.bounds q
  dsimp only [s]
  split <;> split
  · rw [show C.coordinate q + L - a - (C.coordinate p + L - a) =
        C.coordinate q - C.coordinate p by ring]
    exact ⟨h1,h2⟩
  · rw [abs_of_nonpos (by linarith : C.coordinate q - C.coordinate p ≤ 0)] at h1 h2
    rw [abs_of_nonneg (by linarith [hq.1,hp.2] :
      0 ≤ C.coordinate q + L - a - (C.coordinate p - a))]
    constructor <;> linarith
  · rw [abs_of_nonneg (by linarith : 0 ≤ C.coordinate q - C.coordinate p)] at h1 h2
    rw [abs_of_nonpos (by linarith [hp.1,hq.2] :
      C.coordinate q - a - (C.coordinate p + L - a) ≤ 0)]
    constructor <;> linarith
  · simpa only [sub_sub_sub_cancel_right] using And.intro h1 h2

def DiskCoordinates.reverse {L : ℝ} (C : DiskCoordinates V L) : DiskCoordinates V L where
  direction := C.direction
  coordinate := fun p => L - C.coordinate p
  unit := C.unit
  polar := C.polar
  bounds := fun p => ⟨by linarith [(C.bounds p).2], by linarith [(C.bounds p).1]⟩
  chord := fun p q => by
    simpa only [sub_sub_sub_cancel_left, abs_sub_comm (C.coordinate p) (C.coordinate q)] using C.chord p q

theorem DiskCoordinates.radial_bound {L : ℝ} (C : DiskCoordinates V L)
    (p q : V) (hpq : ‖p‖ ≤ ‖q‖) (h1 : ‖p‖ ≤ 1) :
    ‖q-p‖ ≤ ‖q‖ - ‖p‖ + |C.coordinate q - C.coordinate p| := by
  have hh := radial_hop (u := C.direction p) (C.unit q) (norm_nonneg p) hpq
  rw [← C.polar p, ← C.polar q] at hh
  have hd := (C.chord p q).1
  nlinarith [mul_nonneg (sub_nonneg.mpr h1) (norm_nonneg (C.direction q - C.direction p))]

theorem exists_disk_coordinate [FiniteDimensional ℝ V] (e : V ≃ₗ[ℝ] ℂ) :
    ∃ s : V → ℝ, (∀ p, 0 ≤ s p ∧ s p ≤ perimeter e) ∧
      ∀ p q, ‖p‖ ≤ ‖q‖ → ‖p‖ ≤ 1 →
        ‖q - p‖ ≤ ‖q‖ - ‖p‖ + |s q - s p| := by
  let C := disk_coordinates e
  exact ⟨C.coordinate, C.bounds, C.radial_bound⟩

omit [NormedSpace ℝ V] in

theorem sector_tree {ι : Type*} (pos : ι → V) (s : V → ℝ)
    (hedge : ∀ p q, ‖p‖ ≤ ‖q‖ → ‖p‖ ≤ 1 → ‖q - p‖ ≤ ‖q‖ - ‖p‖ + |s q - s p|)
    (P : Finset ι) (a b : ℝ) (hne : P.Nonempty)
    (hP : ∀ p ∈ P, ‖pos p‖ ≤ 1 ∧ a ≤ s (pos p) ∧ s (pos p) ≤ b) :
    ∃ q ∈ P, ∃ T : WTree V, (T.points : Multiset V) = P.val.map pos ∧
      ∀ x, T.span x ≤ ‖pos q - x‖ + (1 - ‖pos q‖) + (13 / 8) * (b - a) := by
  obtain ⟨q,hq,_,T,hT,ht⟩ := weighted_interval_tree pos (fun i => ‖pos i‖)
    (fun i => s (pos i)) (fun _ => 1) 1 P a b hne
    (fun i hi => ⟨(hP i hi).1,(hP i hi).2,by constructor <;> norm_num⟩)
    (fun i hi j _ h => by simpa using hedge (pos i) (pos j) h (hP i hi).1)
  have hw : 0 ≤ b-a := sub_nonneg.mpr ((hP q hq).2.1.trans (hP q hq).2.2)
  refine ⟨q,hq,T,hT,fun x => ?_⟩
  have hh := ht x
  dsimp [splitCost] at hh
  linarith

omit [NormedSpace ℝ V] in

theorem graft_forest_finish (allow : V → Prop) (finish : V → ℝ) (T : WTree V) (x : V) (D : ℝ) (F : List (WTree V))
    (hD : 0 ≤ D) (nonneg : ∀ z, allow z → 0 ≤ finish z) (hx : allow x) (hT : ∀ p ∈ T.points, allow p)
    (hsize : F.length ≤ T.points.length + 1)
    (hF : ∀ U ∈ F, ∀ z : V, allow z → U.span z ≤ finish z + D) :
    ∃ S : WTree V, (S.points : Multiset V) =
      (T.points : Multiset V) + (F.flatMap WTree.points : Multiset V) ∧
      S.span x ≤ finishSpan finish T x + D := by
  induction T generalizing F x with
  | nil =>
    cases F with
    | nil => exact ⟨.nil, by simp [WTree.points], by change 0 ≤ finish x + D; linarith [nonneg x hx]⟩
    | cons U us =>
      have he : us = [] := by simpa [WTree.points] using hsize
      subst us
      exact ⟨U, by simp [WTree.points], by simpa only [finishSpan] using hF U (by simp) x hx⟩
  | node p L R ihL ihR =>
    have hp : allow p := hT p (by simp [WTree.points])
    let k := L.points.length + 1
    have hg := List.take_append_drop k F
    have hlen : F.length ≤ L.points.length + R.points.length + 2 := by
      simpa [WTree.points, Nat.add_assoc] using hsize
    obtain ⟨A, hA, htA⟩ := ihL p (F.take k) hp
      (fun z hz => hT z (by simp [WTree.points, hz]))
      (by simp [k]) (fun U hu => hF U (List.mem_of_mem_take hu))
    obtain ⟨B, hB, htB⟩ := ihR p (F.drop k) hp
      (fun z hz => hT z (by simp [WTree.points, hz]))
      (by simp only [List.length_drop, k]; omega)
      (fun U hu => hF U (List.mem_of_mem_drop hu))
    refine ⟨.node p A B, ?_, ?_⟩
    · have hsplit : (F.flatMap WTree.points : Multiset V) =
          ((F.take k).flatMap WTree.points : Multiset V) +
          ((F.drop k).flatMap WTree.points : Multiset V) := by
        conv_lhs => rw [← hg, List.flatMap_append]
        rfl
      change Multiset.cons p ((A.points : Multiset V) + (B.points : Multiset V)) =
        Multiset.cons p ((L.points : Multiset V) + (R.points : Multiset V)) + _
      rw [hA, hB, hsplit, Multiset.cons_add]
      congr 1
      ac_rfl
    · simp only [WTree.span, finishSpan]
      have h : max (A.span p) (B.span p) ≤ max (finishSpan finish L p) (finishSpan finish R p) + D :=
        max_le (by linarith [le_max_left (finishSpan finish L p) (finishSpan finish R p)])
          (by linarith [le_max_right (finishSpan finish L p) (finishSpan finish R p)])
      linarith

omit [NormedSpace ℝ V] in

theorem graft_forest_on (allow : V → Prop) (T : WTree V) (x : V) (D : ℝ) (F : List (WTree V))
    (hD : 0 ≤ D) (hx : allow x) (hT : ∀ p ∈ T.points, allow p)
    (hsize : F.length ≤ T.points.length + 1)
    (hF : ∀ U ∈ F, ∀ z : V, allow z → U.span z ≤ D) :
    ∃ S : WTree V, (S.points : Multiset V) =
      (T.points : Multiset V) + (F.flatMap WTree.points : Multiset V) ∧
      S.span x ≤ T.span x + D := by
  simpa only [finishSpan_zero] using graft_forest_finish allow (fun _ => 0) T x D F hD
    (fun _ _ => le_rfl) hx hT hsize (by simpa using hF)

omit [NormedSpace ℝ V] in

theorem graft_forest (T : WTree V) (x : V) {r : ℝ} (D : ℝ) (F : List (WTree V))
    (hD : 0 ≤ D) (hx : ‖x‖ ≤ r) (hT : ∀ p ∈ T.points, ‖p‖ ≤ r)
    (hsize : F.length ≤ T.points.length + 1)
    (hF : ∀ U ∈ F, ∀ z : V, ‖z‖ ≤ r → U.span z ≤ D) :
    ∃ S : WTree V, (S.points : Multiset V) =
      (T.points : Multiset V) + (F.flatMap WTree.points : Multiset V) ∧
      S.span x ≤ T.span x + D :=
  graft_forest_on (fun z => ‖z‖ ≤ r) T x D F hD hx hT hsize hF

theorem interval_cell {w y : ℝ} (hy : 0 ≤ y) (k : ℕ) (hk : 0 < k)
    (ht : y ≤ k * w) : ∃ j < k, (j : ℝ) * w ≤ y ∧ y ≤ ((j : ℝ) + 1) * w := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [Nat.cast_succ] at ht
    by_cases h : (k : ℝ) * w ≤ y
    · exact ⟨k, by omega, h, ht⟩
    · have hpos : 0 < k := by
        by_contra!
        have : k = 0 := by omega
        simp [this, hy] at h
      obtain ⟨j, hj, hj'⟩ := ih hpos (le_of_not_ge h)
      exact ⟨j, by omega, hj'⟩

omit [NormedAddCommGroup V] [NormedSpace ℝ V] in

theorem nodes_flatMap {ι : Type*} (is : List ι) (T : ι → WTree V) :
    (((is.map T).flatMap WTree.points : List V) : Multiset V) =
      (is.map fun j => (T j |>.points : Multiset V)).sum := by
  induction is with
  | nil => rfl
  | cons j js ih =>
    simpa only [List.map_cons, List.flatMap_cons, Multiset.coe_add, List.sum_cons] using
      congrArg ((↑(T j).points : Multiset V) + ·) ih

omit [NormedAddCommGroup V] [NormedSpace ℝ V] in

theorem sum_fiber_nodes {ι κ : Type*} [DecidableEq κ] (J : Finset κ)
    (pos : ι → V) (P : Finset ι) (f : ι → κ) (maps : ∀ i ∈ P, f i ∈ J) (T : κ → WTree V)
    (nodes : ∀ j ∈ J, ((T j).points : Multiset V) = (P.filter (fun i => f i = j)).val.map pos) :
    (∑ j ∈ J, ((T j).points : Multiset V)) = P.val.map pos := by
  classical
  let cell := fun j => P.filter (fun i => f i = j)
  have hsum : ∑ j ∈ J, (cell j).val = P.val := by
    simp_rw [← Finset.sum_multiset_singleton]
    exact Finset.sum_fiberwise_of_maps_to maps _
  have hmap (S : Finset κ) : (∑ j ∈ S, (cell j).val).map pos = ∑ j ∈ S, (cell j).val.map pos := by
    induction S using Finset.induction_on with
    | empty => simp
    | insert j S hj ih => simp [hj, Multiset.map_add, ih]
  rw [← hsum, hmap]
  exact Finset.sum_congr rfl nodes

private theorem sector_cells {ι : Type*} [FiniteDimensional ℝ V] (e : V ≃ₗ[ℝ] ℂ)
    (pos : ι → V) (P : Finset ι) (hP : ∀ p ∈ P, ‖pos p‖ ≤ 1) (k : ℕ) (hk : 0 < k) :
    ∃ (f : ι → ℕ) (T : ℕ → WTree V), (∀ p, f p < k) ∧
      (∀ j, ((T j).points : Multiset V) = (P.filter (fun p => f p = j)).val.map pos) ∧
      (∀ j x, (T j).span x ≤ ‖x‖ + 1 + (13 / 8) * (perimeter e / k)) ∧
      (∑ j ∈ Finset.range k, ((T j).points : Multiset V)) = P.val.map pos := by
  classical
  obtain ⟨s, hs, hedge⟩ := exists_disk_coordinate e
  let w := perimeter e / k
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have heq : (k : ℝ) * w = perimeter e := by dsimp [w]; field_simp
  have hw : 0 ≤ w := by
    have := (hs 0).1.trans (hs 0).2
    exact div_nonneg this hk'.le
  choose f hf hcell using fun p =>
    interval_cell (hs (pos p)).1 k (by omega) ((hs (pos p)).2.trans_eq heq.symm)
  let cell := fun j => P.filter (fun p => f p = j)
  have trees (j : ℕ) : ∃ U : WTree V, (U.points : Multiset V) = (cell j).val.map pos ∧
      ∀ x : V, U.span x ≤ ‖x‖ + 1 + (13 / 8) * w := by
    rcases (cell j).eq_empty_or_nonempty with h | h
    · exact ⟨.nil, by simp [h, WTree.points], fun x => by
        simp only [WTree.span]; linarith [norm_nonneg x]⟩
    obtain ⟨q, _, T, hp, ht⟩ := sector_tree pos s hedge (cell j)
      ((j : ℝ) * w) (((j : ℝ) + 1) * w) h (by
        intro p hp
        obtain ⟨hp', he⟩ := Finset.mem_filter.mp hp
        exact ⟨hP p hp', he ▸ hcell p⟩)
    exact ⟨T, hp, fun x => by linarith [ht x, norm_sub_le (pos q) x]⟩
  choose T hnodes htime using trees
  let J := Finset.range k
  have maps (p : ι) (_ : p ∈ P) : f p ∈ J := Finset.mem_range.mpr (hf p)
  exact ⟨f, T, hf, hnodes, htime, sum_fiber_nodes J pos P f maps T (fun j _ => hnodes j)⟩

theorem equal_sectors {ι : Type*} [FiniteDimensional ℝ V] (e : V ≃ₗ[ℝ] ℂ)
    (pos : ι → V) (P : Finset ι) (hP : ∀ p ∈ P, ‖pos p‖ ≤ 1) (k : ℕ) (hk : 3 ≤ k)
    (hn : k * (k - 3) < P.card) :
    ∃ T : WTree V, (T.points : Multiset V) = P.val.map pos ∧
      T.span 0 ≤ 3 + (13 / 4) * (perimeter e / k) := by
  classical
  obtain ⟨f, T, hf, hnodes, htime, hsum⟩ := sector_cells e pos P hP k (by omega)
  let cell := fun j => P.filter (fun p => f p = j)
  change ∀ j, ((T j).points : Multiset V) = (cell j).val.map pos at hnodes
  let J := Finset.range k
  let w := perimeter e / k
  have hper : 0 ≤ perimeter e := by rw [← arcLen_full e 0]; exact arcLen_nonneg ..
  have hw : 0 ≤ w := div_nonneg hper (Nat.cast_nonneg _)
  have maps (p : ι) (_ : p ∈ P) : f p ∈ J := Finset.mem_range.mpr (hf p)
  obtain ⟨i, hi, hmany⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to maps
    (by simpa [J] using hn : J.card * (k - 3) < P.card)
  let F := (J.erase i).toList.map T
  have hlen : (T i).points.length = (cell i).card := by
    simpa using congrArg Multiset.card (hnodes i)
  have hsize : F.length ≤ (T i).points.length + 1 := by
    rw [hlen]
    have hlenF : F.length = k - 1 := by simp [F, Finset.card_erase_of_mem hi, J]
    change k - 3 < (cell i).card at hmany
    omega
  have hdisk : ∀ p ∈ (T i).points, ‖p‖ ≤ 1 := by
    intro p hp
    have hm : p ∈ ((T i).points : Multiset V) := hp
    rw [hnodes] at hm
    obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.mp hm
    exact hP z (Finset.mem_filter.mp hz).1
  obtain ⟨U, hU, htU⟩ := graft_forest (T i) 0 (2 + 13 / 8 * w) F
    (by linarith) (by simp) hdisk hsize (by
      intro A ha x hx
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp ha
      linarith [htime j x])
  refine ⟨U, ?_, by linarith [htime i 0, norm_zero (E := V)]⟩
  rw [hU, show (F.flatMap WTree.points : Multiset V) =
    ∑ j ∈ J.erase i, ((T j).points : Multiset V) from by
      rw [show (F.flatMap WTree.points : Multiset V) = _ from nodes_flatMap _ T,
        Finset.sum_map_toList],
    Finset.add_sum_erase J (fun j => ((T j).points : Multiset V)) hi]
  exact hsum

theorem extend_by_sectors {ι : Type*} [FiniteDimensional ℝ V] (e : V ≃ₗ[ℝ] ℂ)
    (A : WTree V) {r : ℝ} (hr : 0 ≤ r) (ha : ∀ p ∈ A.points, ‖p‖ ≤ r)
    (pos : ι → V) (P : Finset ι) (hP : ∀ i ∈ P, ‖pos i‖ ≤ 1)
    (k : ℕ) (hk : 0 < k) (hsize : k ≤ A.points.length + 1) :
    ∃ T : WTree V, (T.points : Multiset V) = (A.points : Multiset V) + P.val.map pos ∧
      T.span 0 ≤ A.span 0 + (r + 1 + 13 / 8 * (perimeter e / k)) := by
  classical
  obtain ⟨_, U, _, _, htime, hsum⟩ := sector_cells e pos P hP k hk
  let F := (Finset.range k).toList.map U
  have hper : 0 ≤ perimeter e := by simpa [← arcLen_full e 0] using arcLen_nonneg e 0 (0 + 2 * π)
  obtain ⟨T, hm, ht⟩ := graft_forest A 0 (r + 1 + 13 / 8 * (perimeter e / k)) F
    (by positivity) (by simpa using hr) ha (by simpa [F] using hsize) (by
      intro W hw z hz
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hw
      linarith [htime j z])
  refine ⟨T, ?_, ht⟩
  rw [hm, show (F.flatMap WTree.points : Multiset V) = _ from nodes_flatMap _ U,
    Finset.sum_map_toList, hsum]

omit [NormedSpace ℝ V] in

theorem extend_by_singles {ι : Type*} (A : WTree V) {r : ℝ} (hr : 0 ≤ r)
    (ha : ∀ p ∈ A.points, ‖p‖ ≤ r) (pos : ι → V) (P : Finset ι)
    (hP : ∀ i ∈ P, ‖pos i‖ ≤ 1) (hsize : P.card ≤ A.points.length + 1) :
    ∃ T : WTree V, (T.points : Multiset V) = (A.points : Multiset V) + P.val.map pos ∧
      T.span 0 ≤ A.span 0 + (r + 1) := by
  classical
  let leaf := fun i => WTree.node (pos i) .nil .nil
  let F := P.toList.map leaf
  obtain ⟨T, hm, ht⟩ := graft_forest A 0 (r+1) F (by linarith) (by simpa using hr) ha
    (by simpa [F] using hsize) (by
      intro U hU z hz
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hU
      have hh := hP i (Finset.mem_toList.mp hi)
      simp only [leaf, WTree.span, max_self, add_zero]
      linarith [norm_sub_le (pos i) z])
  refine ⟨T, ?_, ht⟩
  have hn (xs : List ι) : (xs.map leaf).flatMap WTree.points = xs.map pos := by
    induction xs with
    | nil => rfl
    | cons i xs ih => simp [leaf, WTree.points, ih]
  rw [hm, show F.flatMap WTree.points = P.toList.map pos from hn _, ← Multiset.map_coe]
  simp

theorem labelled_disk_of_card_ge_701 {ι : Type*} [FiniteDimensional ℝ V]
    (hdim : Module.finrank ℝ V = 2) (pos : ι → V) (P : Finset ι)
    (hP : ∀ i ∈ P, ‖pos i‖ ≤ 1) (hn : 701 ≤ P.card) :
    ∃ T : WTree V, (T.points : Multiset V) = P.val.map pos ∧ T.span 0 ≤ 1 + bigLambda V := by
  let e : V ≃ₗ[ℝ] ℂ := LinearEquiv.ofFinrankEq V ℂ (by rw [hdim, Complex.finrank_real_complex])
  obtain ⟨T, hpts, ht⟩ := equal_sectors e pos P hP 28 (by decide) (by omega)
  have hj := jamesConst_ge_sqrt_two hdim
  have hl := two_sqrt_two_le_bigLambda hdim hj
  have hg := propG hdim (fact1_of_finrank hdim) hj e (9 / 100) (Or.inr rfl)
  have hs : (1414 / 1000 : ℝ) ≤ √2 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  exact ⟨T, hpts, by push_cast at ht; linarith⟩

theorem disk_form_of_card_ge_701 [FiniteDimensional ℝ V] (hdim : Module.finrank ℝ V = 2)
    (P : Finset V) (hP : ∀ p ∈ P, ‖p‖ ≤ 1) (hn : 701 ≤ P.card) :
    ∃ T : WTree V, (∀ p, p ∈ T.points ↔ p ∈ P) ∧ T.points.Nodup ∧ T.span 0 ≤ 1 + bigLambda V := by
  obtain ⟨T, hh, ht⟩ := labelled_disk_of_card_ge_701 hdim id P hP hn
  have hpts : (T.points : Multiset V) = P.val := by simpa using hh
  refine ⟨T, fun p => ?_, ?_, ht⟩
  · change p ∈ (T.points : Multiset V) ↔ _
    rw [hpts]
    rfl
  · change (T.points : Multiset V).Nodup
    rw [hpts]
    exact P.nodup

def DiskBound (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] (n : ℕ) : Prop :=
  ∀ pos : Fin n → V, (∀ i, ‖pos i‖ ≤ 1) →
    ∃ T : WTree V, (T.points : Multiset V) = Finset.univ.val.map pos ∧
      T.span 0 ≤ 1 + bigLambda V

theorem all_iff_through_700 [FiniteDimensional ℝ V] (hdim : Module.finrank ℝ V = 2) :
    (∀ n, DiskBound V n) ↔ ∀ n ≤ 700, DiskBound V n := by
  constructor
  · exact fun h n _ => h n
  · intro h n
    by_cases hn : n ≤ 700
    · exact h n hn
    · intro pos hpos
      exact labelled_disk_of_card_ge_701 hdim pos Finset.univ (fun i _ => hpos i)
        (by simpa using (show 701 ≤ n by omega))

end FreezeTag.Disk
