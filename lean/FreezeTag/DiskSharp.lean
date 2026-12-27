import FreezeTag.DiskHalf

open Real Set

noncomputable section

namespace FreezeTag.Disk

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

private theorem extremal_units [FiniteDimensional ℝ V] (hdim : Module.finrank ℝ V = 2) :
    ∃ u v : V, ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ ‖u + v‖ + ‖u - v‖ = bigLambda V := by
  obtain ⟨p, q, hp, hq, he⟩ := Octagon.exists_extremal_pair (V := V)
  obtain ⟨a, ha⟩ := exists_unit_of_finrank hdim
  obtain ⟨u, hu, r, hr, hr', hu'⟩ := exists_unit_smul p hp a ha
  obtain ⟨v, hv, s, hs, hs', hv'⟩ := exists_unit_smul q hq a ha
  refine ⟨u, v, hu, hv, le_antisymm (le_bigLambda hu.le hv.le) ?_⟩
  have h1 := norm_add_add_norm_sub_le_of_smul q hr hr' hu'
  have h2 := norm_add_add_norm_sub_le_of_smul u hs hs' hv'
  rw [← he]
  rw [add_comm q u, norm_sub_rev q u, add_comm v u, norm_sub_rev v u] at h2
  exact h1.trans h2

omit [NormedSpace ℝ V] in
theorem tree_span_nonnegative (T : WTree V) (x : V) : 0 ≤ T.span x := by
  induction T generalizing x with
  | nil => rfl
  | node p L R ihL _ => exact add_nonneg (norm_nonneg _) ((ihL p).trans (le_max_left ..))

omit [NormedSpace ℝ V] in
private theorem first_edge (T : WTree V) (x : V) (hn : T.points ≠ []) :
    ∃ p ∈ T.points, ‖p - x‖ ≤ T.span x := by
  cases T with
  | nil => exact (hn rfl).elim
  | node p L R =>
    exact ⟨p, by simp [WTree.points], by
      simp only [WTree.span]
      linarith [tree_span_nonnegative L p, le_max_left (L.span p) (R.span p)]⟩

omit [NormedSpace ℝ V] in
private theorem two_edges (T : WTree V) (x : V) (hc : 2 ≤ T.points.length) (hd : T.points.Nodup) :
    ∃ p ∈ T.points, ∃ q ∈ T.points, p ≠ q ∧ ‖p - x‖ + ‖q - p‖ ≤ T.span x := by
  cases T with
  | nil => simp [WTree.points] at hc
  | node p L R =>
    have hn := (List.nodup_cons.mp hd).1
    have right (q : V) (hq : q ∈ L.points ++ R.points)
        (hh : ‖q - p‖ ≤ max (L.span p) (R.span p)) :
        ∃ y ∈ (WTree.node p L R).points, ∃ z ∈ (WTree.node p L R).points,
          y ≠ z ∧ ‖y - x‖ + ‖z - y‖ ≤ (WTree.node p L R).span x := by
      exact ⟨p, by simp [WTree.points], q, List.mem_cons_of_mem _ hq,
        fun he => hn (he ▸ hq), by simpa [WTree.span] using add_le_add_right hh ‖p-x‖⟩
    by_cases hL : L.points = []
    · have hR : R.points ≠ [] := by intro h; simp [WTree.points, hL, h] at hc
      obtain ⟨q, hq, hh⟩ := first_edge R p hR
      exact right q (List.mem_append_right _ hq) (hh.trans (le_max_right ..))
    · obtain ⟨q, hq, hh⟩ := first_edge L p hL
      exact right q (List.mem_append_left _ hq) (hh.trans (le_max_left ..))

omit [NormedSpace ℝ V] in
private theorem four_site_lower (T : WTree V) {D : ℝ} (hc : 4 ≤ T.points.length)
    (hd : T.points.Nodup) (hu : ∀ p ∈ T.points, ‖p‖ = 1)
    (hpath : ∀ p ∈ T.points, ∀ q ∈ T.points, ∀ r ∈ T.points, p ≠ q → p ≠ r → q ≠ r →
      D ≤ ‖q - p‖ + ‖r - q‖) : 1 + D ≤ T.span 0 := by
  cases T with
  | nil => simp [WTree.points] at hc
  | node p L R =>
    have hp : p ∈ (WTree.node p L R).points := by simp [WTree.points]
    have hn := List.nodup_cons.mp hd
    have branch (S : WTree V) (hs : 2 ≤ S.points.length) (hsd : S.points.Nodup)
        (hmem : ∀ q ∈ S.points, q ∈ L.points ++ R.points) : D ≤ S.span p := by
      obtain ⟨q, hq, r, hr, hqr, hspan⟩ := two_edges S p hs hsd
      have hq' := hmem q hq
      have hr' := hmem r hr
      exact (hpath p hp q (List.mem_cons_of_mem _ hq') r (List.mem_cons_of_mem _ hr')
        (fun h => hn.1 (h ▸ hq')) (fun h => hn.1 (h ▸ hr')) hqr).trans hspan
    simp only [WTree.points, List.length_cons, List.length_append] at hc
    have h : D ≤ max (L.span p) (R.span p) := by
      by_cases hl : 2 ≤ L.points.length
      · exact (branch L hl (List.nodup_append.mp hn.2).1
          (fun _ => List.mem_append_left _)).trans (le_max_left ..)
      · exact (branch R (by omega) (List.nodup_append.mp hn.2).2.1
          (fun _ => List.mem_append_right _)).trans (le_max_right ..)
    simpa only [WTree.span, sub_zero, hu p hp, add_le_add_iff_left] using h

theorem four_attain [FiniteDimensional ℝ V] (hdim : Module.finrank ℝ V = 2) :
    ∃ pos : Fin 4 → V, Function.Injective pos ∧ (∀ i, ‖pos i‖ = 1) ∧
      IsLeast {time : ℝ | ∃ T : WTree V, T.points.Perm (List.ofFn pos) ∧ T.span 0 = time}
        (1 + bigLambda V) := by
  classical
  obtain ⟨u, v, hu, hv, hΛ⟩ := extremal_units hdim
  let pos : Fin 4 → V := ![u, -u, v, -v]
  have hunit (i : Fin 4) : ‖pos i‖ = 1 := by fin_cases i <;> simp [pos, hu, hv]
  have h2 : (2 : ℝ) < bigLambda V := by
    have hh := two_sqrt_two_le_bigLambda hdim (jamesConst_ge_sqrt_two hdim)
    have hroot : 1 < √2 := by
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
    linarith
  have huv : u ≠ v := by
    rintro rfl
    rw [← two_smul ℝ u, norm_smul, hu] at hΛ
    norm_num at hΛ; linarith
  have huv' : u ≠ -v := by
    rintro rfl
    rw [show -v - v = -(2 : ℝ) • v by module, norm_smul, hv] at hΛ
    norm_num at hΛ; linarith
  have antipode (x : V) (hx : ‖x‖ = 1) : x ≠ -x := by
    intro he
    have hh := norm_neg_sub_self x hx
    rw [← he, sub_self, norm_zero] at hh
    norm_num at hh
  have un := antipode u hu
  have vn := antipode v hv
  have hneg : -u ≠ v := fun h => huv' (by simpa using congrArg Neg.neg h)
  have inj : Function.Injective pos := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [pos, huv, huv.symm, huv', huv'.symm, hneg, hneg.symm,
      un, un.symm, vn, vn.symm]
  have hd1 := norm_add_le u v
  have hd2 := norm_sub_le u v
  have hnu : ‖-u - u‖ = 2 := norm_neg_sub_self u hu
  have hnv : ‖-v - v‖ = 2 := norm_neg_sub_self v hv
  have huu : ‖u + u‖ = 2 := by rw [← two_smul ℝ u, norm_smul, hu]; norm_num
  have hvv : ‖v + v‖ = 2 := by rw [← two_smul ℝ v, norm_smul, hv]; norm_num
  have hinv : ‖-v + -u‖ = ‖u + v‖ := by rw [← neg_add, norm_neg, add_comm v u]
  have walk (i j k : Fin 4) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
      bigLambda V ≤ ‖pos j - pos i‖ + ‖pos k - pos j‖ := by
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      simp_all [pos, sub_neg_eq_add, add_comm v u, norm_sub_rev v u,
        show -u - v = -(u + v) by abel, show -v - u = -(u + v) by abel,
        show -u + v = v - u by abel, show -v + u = u - v by abel] <;> linarith
  have lower (T : WTree V) (hn : T.points.Perm (List.ofFn pos)) : 1 + bigLambda V ≤ T.span 0 := by
    have mem {p : V} (hp : p ∈ T.points) : ∃ i, pos i = p := by
      exact List.mem_ofFn.mp (hn.mem_iff.mp hp)
    apply four_site_lower T (by simp [hn.length_eq])
      (hn.nodup_iff.mpr (List.nodup_ofFn_ofInjective inj))
    · intro p hp; obtain ⟨i,rfl⟩ := mem hp; exact hunit i
    · intro p hp q hq r hr hpq hpr hqr
      obtain ⟨i,rfl⟩ := mem hp
      obtain ⟨j,rfl⟩ := mem hq
      obtain ⟨k,rfl⟩ := mem hr
      exact walk i j k (fun h => hpq (congrArg pos h)) (fun h => hpr (congrArg pos h))
        (fun h => hqr (congrArg pos h))
  obtain ⟨T, hm, ht⟩ := disk_le_seven hdim (by decide : 4 ≤ 7) pos (fun i => (hunit i).le)
  rw [Fin.univ_val_map, Multiset.coe_eq_coe] at hm
  exact ⟨pos, inj, hunit, ⟨T, hm, le_antisymm ht (lower T hm)⟩,
    fun _ ⟨U, hU, he⟩ => he ▸ lower U hU⟩

def UniversalTime (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] (B : ℝ) : Prop :=
  ∀ (n : ℕ) (pos : Fin n → V), (∀ i, ‖pos i‖ ≤ 1) →
    ∃ T : WTree V, T.points.Perm (List.ofFn pos) ∧ T.span 0 ≤ B

theorem sharp_time_iff_all [FiniteDimensional ℝ V] (hdim : Module.finrank ℝ V = 2) :
    IsLeast {B | UniversalTime V B} (1 + bigLambda V) ↔ ∀ n, DiskBound V n := by
  constructor
  · intro h n pos hp
    obtain ⟨T, hm, ht⟩ := h.1 n pos hp
    exact ⟨T, by rwa [Fin.univ_val_map, Multiset.coe_eq_coe], ht⟩
  · intro h
    constructor
    · intro n pos hp
      obtain ⟨T, hm, ht⟩ := h n pos hp
      rw [Fin.univ_val_map, Multiset.coe_eq_coe] at hm
      exact ⟨T, hm, ht⟩
    · intro B hB
      obtain ⟨pos, _, hu, hleast⟩ := four_attain hdim
      obtain ⟨T, hm, ht⟩ := hB 4 pos (fun i => (hu i).le)
      exact (hleast.2 ⟨T, hm, rfl⟩).trans ht

end FreezeTag.Disk
