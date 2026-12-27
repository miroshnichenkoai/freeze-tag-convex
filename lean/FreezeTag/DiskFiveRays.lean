import FreezeTag.DiskRays

open Real Set

noncomputable section

namespace FreezeTag.Disk

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem half_walk [FiniteDimensional ℝ V] (e : V ≃ₗ[ℝ] ℂ) {a b c : ℝ}
    (hab : a ≤ b) (hbc : b ≤ c) (hca : c ≤ a + π) :
    ‖circlePt e b - circlePt e a‖ + ‖circlePt e c - circlePt e b‖ ≤ bigLambda V := by
  have hh := norm_sub_mono e hbc hca (by linarith : a + π ≤ b + π)
  rw [circlePt_add_pi, show -circlePt e a - circlePt e b = -(circlePt e b + circlePt e a) by abel,
    norm_neg] at hh
  linarith [le_bigLambda (norm_circlePt e b).le (norm_circlePt e a).le]

private theorem short_ray_triple [FiniteDimensional ℝ V] (hdim : Module.finrank ℝ V = 2)
    {k : ℕ} (hk : 5 ≤ k) (u : Fin k → V) (unit : ∀ i, ‖u i‖ = 1) (r : Fin k → ℝ) :
    ∃ a b c : Fin k, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ r b ≤ r c ∧
      ‖u b - u a‖ + ‖u c - u b‖ ≤ bigLambda V := by
  letI : NeZero k := ⟨by omega⟩
  let e : V ≃ₗ[ℝ] ℂ := LinearEquiv.ofFinrankEq V ℂ (by rw [hdim, Complex.finrank_real_complex])
  obtain ⟨θ, τ, mono, per, polar⟩ := angular_order e u
  let good (j : ℕ) := θ (j + 2) ≤ θ j + π
  have next (i : ℕ) (h : ¬good i) : good (i + 2) ∧ good (i + 3) := by
    dsimp [good] at *
    have h4 := (mono (show i + 2 + 2 ≤ i + k by omega)).trans_eq (per i)
    have h5 := (mono (show i + 3 + 2 ≤ i + k by omega)).trans_eq (per i)
    constructor <;> linarith [mono (show i + 2 ≤ i + 3 by omega)]
  obtain ⟨j, h0, h1⟩ : ∃ j, good j ∧ good (j + 1) := by
    by_cases h : good 0
    · by_cases h' : good 1
      · exact ⟨0, h, h'⟩
      · exact ⟨3, next 1 h'⟩
    · exact ⟨2, next 0 h⟩
  let f (t : ℕ) := τ (Fin.ofNat k (j + t))
  have rep (t : ℕ) : u (f t) = circlePt e (θ (j + t)) := by simpa [f, unit] using polar (j + t)
  have different (t s : ℕ) (ht : t < k) (hs : s < k) (hne : t ≠ s) : f t ≠ f s := by
    intro he
    have eq := τ.injective he
    have add (l : ℕ) : Fin.ofNat k (j + l) = Fin.ofNat k j + Fin.ofNat k l :=
      Fin.ext (Nat.add_mod ..)
    change Fin.ofNat k (j + t) = Fin.ofNat k (j + s) at eq
    rw [add, add] at eq
    have eq' := congrArg Fin.val (add_left_cancel eq)
    exact hne (by simpa only [Fin.ofNat, Nat.mod_eq_of_lt ht, Nat.mod_eq_of_lt hs] using eq')
  rcases le_total (r (f 1)) (r (f 2)) with hr | hr
  · refine ⟨f 0, f 1, f 2, ?_, ?_, ?_, hr, ?_⟩
    all_goals try exact different _ _ (by omega) (by omega) (by decide)
    simp only [rep, add_zero]
    exact half_walk e (mono (by omega)) (mono (by omega)) h0
  · refine ⟨f 3, f 2, f 1, ?_, ?_, ?_, hr, ?_⟩
    all_goals try exact different _ _ (by omega) (by omega) (by decide)
    rw [norm_sub_rev (u (f 2)), norm_sub_rev (u (f 1)), add_comm]
    simp only [rep]
    exact half_walk e (mono (by omega)) (mono (by omega)) h1

theorem two_ray_sweep {ι : Type*} [FiniteDimensional ℝ V]
    (hdim : Module.finrank ℝ V = 2) (pos : ι → V) (P Q : Finset ι) (A u v : V)
    (hA : ‖A‖ = 1) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (p : ι) (hp : p ∈ P) (s : ℝ)
    (onP : ∀ i ∈ P, ‖pos i‖ ∈ Icc ‖pos p‖ 1 ∧ pos i = ‖pos i‖ • u)
    (onQ : ∀ i ∈ Q, ‖pos i‖ ∈ Icc s 1 ∧ pos i = ‖pos i‖ • v)
    (hps : ‖pos p‖ ≤ s) (hs1 : s ≤ 1) (short : ‖u - A‖ + ‖v - u‖ ≤ bigLambda V) :
    ∃ T : WTree V, (T.points : Multiset V) = P.val.map pos + Q.val.map pos ∧ T.span A ≤ bigLambda V := by
  classical
  obtain ⟨⟨_, hr⟩, ep⟩ := onP p hp
  obtain ⟨L, hL, lt⟩ := ray_sweep pos (P.erase p) u hu hr
    (fun i hi => onP i (Finset.mem_of_mem_erase hi))
  obtain ⟨R, hR, rt⟩ := ray_sweep pos Q v hv hs1 onQ
  have h1 := radial_hop (u := u) hA (norm_nonneg (pos p)) hr
  rw [one_smul, ← ep, norm_sub_rev A (pos p), norm_sub_rev A u] at h1
  have h2 := radial_hop (u := u) hv (norm_nonneg (pos p)) hps
  rw [← ep] at h2
  have travel := move_start R (pos p) (s • v)
  have hΛ := two_le_bigLambda hdim
  have bound : 2 + ‖pos p‖ * (‖u - A‖ + ‖v - u‖ - 2) ≤ bigLambda V := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr hΛ),
      mul_nonneg (norm_nonneg (pos p)) (sub_nonneg.mpr short)]
  refine ⟨.node (pos p) L R, ?_, ?_⟩
  · change Multiset.cons (pos p) ((L.points : Multiset V) + (R.points : Multiset V)) = _
    have erase : Multiset.cons p (P.erase p).val = P.val := Multiset.cons_erase hp
    rw [hL, hR, ← Multiset.cons_add, ← Multiset.map_cons, erase]
  · rw [← ep] at lt
    rw [WTree.span]; apply add_le_of_le_sub_left; apply max_le
    · linarith [norm_sub_le (pos p) A]
    · linarith

theorem balanced_rays {ι : Type*} [FiniteDimensional ℝ V] (hdim : Module.finrank ℝ V = 2)
    {k : ℕ} (hk : 5 ≤ k) (u : Fin k → V) (unit : ∀ j, ‖u j‖ = 1) (pos : ι → V)
    (P : Finset ι) (g : ι → Fin k) (hp : ∀ i ∈ P, ‖pos i‖ ≤ 1)
    (onRay : ∀ i ∈ P, pos i = ‖pos i‖ • u (g i))
    (many : ∀ j, k ≤ (P.filter (fun i => g i = j)).card + 3) :
    ∃ T : WTree V, (T.points : Multiset V) = P.val.map pos ∧ T.span 0 ≤ 1 + bigLambda V := by
  classical
  let S (l : Fin k) := P.filter (fun i => g i = l)
  have size (l : Fin k) : k ≤ (S l).card + 3 := many l
  have ne (l : Fin k) : (S l).Nonempty := Finset.card_pos.mp (by have := size l; omega)
  choose q hq hmin using fun l => Finset.exists_min_image (S l) (fun i => ‖pos i‖) (ne l)
  let r (l : Fin k) := ‖pos (q l)‖
  have site (l : Fin k) (i : ι) (hi : i ∈ S l) : ‖pos i‖ ≤ 1 ∧ pos i = ‖pos i‖ • u l := by
    obtain ⟨hi', he⟩ := Finset.mem_filter.mp hi
    exact ⟨hp i hi', he ▸ onRay i hi'⟩
  have interval (l : Fin k) (i : ι) (hi : i ∈ S l) :
      ‖pos i‖ ∈ Icc (r l) 1 ∧ pos i = ‖pos i‖ • u l :=
    ⟨⟨hmin l i hi, (site l i hi).1⟩, (site l i hi).2⟩
  obtain ⟨a, b, c, hab, hac, hbc, hmin', short⟩ := short_ray_triple hdim hk u unit r
  obtain ⟨U, hU, htU⟩ := two_ray_sweep hdim pos (S b) (S c) (u a) (u b) (u c)
    (unit a) (unit b) (unit c) (q b) (hq b) (r c) (interval b) (interval c) hmin'
    (site c _ (hq c)).1 short
  have forest (l : Fin k) : ∃ T : WTree V, (T.points : Multiset V) = (S l).val.map pos ∧
      T.span (u a) ≤ bigLambda V := by
    obtain ⟨T, hm, ht⟩ := ray_sweep pos (S l) (u l) (unit l) (by norm_num : (0 : ℝ) ≤ 1)
      (fun i hi => ⟨⟨norm_nonneg _, (site l i hi).1⟩, (site l i hi).2⟩)
    have hh := move_start T (u a) 0
    simp only [zero_smul, sub_zero, zero_sub, norm_neg, unit] at hh ht
    exact ⟨T, hm, by linarith [two_le_bigLambda hdim]⟩
  choose T hT ht using forest
  let I := (Finset.univ : Finset (Fin k)).erase a
  let J := I.erase b
  let K := J.erase c
  have hb : b ∈ I := Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ _⟩
  have hc : c ∈ J := Finset.mem_erase.mpr ⟨hbc.symm, Finset.mem_erase.mpr ⟨hac.symm, Finset.mem_univ _⟩⟩
  have c1 : I.card + 1 = k := by simpa [I] using Finset.card_erase_add_one (Finset.mem_univ a)
  have c2 : J.card + 1 = I.card := Finset.card_erase_add_one hb
  have c3 : K.card + 1 = J.card := Finset.card_erase_add_one hc
  let F := U :: K.toList.map T
  have hF (Z : WTree V) (hz : Z ∈ F) : Z.span (u a) ≤ bigLambda V := by
    rcases List.mem_cons.mp hz with rfl | hz
    · exact htU
    · obtain ⟨l, _, rfl⟩ := List.mem_map.mp hz; exact ht l
  obtain ⟨Z, hz, htime⟩ := ray_dispatch pos (u a) (unit a) (S a) 0 (bigLambda V)
    (by norm_num) (by linarith [two_le_bigLambda hdim])
    (fun i hi => ⟨⟨norm_nonneg _, (site a i hi).1⟩, (site a i hi).2⟩) F
    (by simp only [F, List.length_cons, List.length_map, Finset.length_toList]; have := size a; omega) hF
  let nodes (l : Fin k) : Multiset V := (T l).points
  have total : ∑ l, nodes l = P.val.map pos :=
    sum_fiber_nodes Finset.univ pos P g (fun _ _ => Finset.mem_univ _) T (fun l _ => hT l)
  rw [← Finset.add_sum_erase _ nodes (Finset.mem_univ a)] at total
  change nodes a + ∑ l ∈ I, nodes l = _ at total
  rw [← Finset.add_sum_erase I nodes hb] at total
  change nodes a + (nodes b + ∑ l ∈ J, nodes l) = _ at total
  rw [← Finset.add_sum_erase J nodes hc] at total
  simp only [F, List.flatMap_cons, ← Multiset.coe_add, hU, nodes_flatMap, Finset.sum_map_toList] at hz
  rw [← hT a, ← hT b, ← hT c] at hz
  exact ⟨Z, hz.trans (by rw [← total]; dsimp only [K, nodes]; ac_rfl), by simpa using htime⟩

theorem five_rays [FiniteDimensional ℝ V] (hdim : Module.finrank ℝ V = 2) {n : ℕ}
    (u : Fin 5 → V) (unit : ∀ j, ‖u j‖ = 1) (pos : Fin n → V) (g : Fin n → Fin 5)
    (hp : ∀ i, ‖pos i‖ ≤ 1) (onRay : ∀ i, pos i = ‖pos i‖ • u (g i)) :
    ∃ T : WTree V, (T.points : Multiset V) = Finset.univ.val.map pos ∧ T.span 0 ≤ 1 + bigLambda V := by
  classical
  by_cases small : n ≤ 7
  · exact disk_le_seven hdim small pos hp
  let P := (Finset.univ : Finset (Fin n))
  let S (t : Fin 5) := P.filter (fun i => g i = t)
  have nP : P.card = n := by simp [P]
  have sub (j : Fin 5) : S j ⊆ P := Finset.filter_subset ..
  have sites (j : Fin 5) (i : Fin n) (hi : i ∈ S j) : pos i = ‖pos i‖ • u j :=
    (Finset.mem_filter.mp hi).2 ▸ onRay i
  by_cases large : ∃ j, 3 ≤ (S j).card
  · obtain ⟨j, hj⟩ := large
    obtain ⟨T, hm, ht⟩ := ray_team u unit pos P g (fun i _ => hp i) (fun i _ => onRay i) j
      (by change 5 ≤ (S j).card + 2; omega)
    exact ⟨T, hm, by linarith [two_le_bigLambda hdim]⟩
  push Not at large
  have total : ∑ j : Fin 5, (S j).card = n := by
    simpa [S, P] using (Finset.sum_card_fiberwise_eq_card_filter
      (s := P) (t := (Finset.univ : Finset (Fin 5))) g)
  by_cases h9 : n ≤ 9
  · obtain ⟨j, _, hj⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
      (fun i (_ : i ∈ P) => Finset.mem_univ (g i))
      (by simpa [P] using (by omega : 5 < n) :
        (Finset.univ : Finset (Fin 5)).card * 1 < P.card)
    change 1 < (S j).card at hj
    exact ray_recruitment hdim pos P (S j) (sub j) (u j) (unit j) (fun i _ => hp i)
      (sites j) (by omega)
  apply balanced_rays hdim (by decide) u unit pos P g (fun i _ => hp i) (fun i _ => onRay i)
  intro j
  change 5 ≤ (S j).card + 3
  by_contra! h
  have hh : (∑ l : Fin 5, (S l).card) < ∑ _ : Fin 5, 2 :=
    Finset.sum_lt_sum (fun l _ => by have := large l; omega) ⟨j, by simp, by omega⟩
  simp [total] at hh
  omega

end FreezeTag.Disk
