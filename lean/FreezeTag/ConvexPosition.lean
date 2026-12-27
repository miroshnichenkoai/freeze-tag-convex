import FreezeTag.DiskConvexAll

open Set Metric

noncomputable section

namespace FreezeTag

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

omit [NormedSpace ℝ V] in
private theorem add_copy (T : WTree V) (p : V) (hp : p ∈ T.points) :
    ∃ U : WTree V, (U.points : Multiset V) = Multiset.cons p T.points ∧
      ∀ x, U.span x = T.span x := by
  classical
  induction T with
  | nil => simp [WTree.points] at hp
  | node z L R ihL ihR =>
    rw [WTree.points, List.mem_cons, List.mem_append] at hp
    rcases hp with rfl | h | h
    · refine ⟨.node p (.node p L R) .nil, ?_, ?_⟩
      · simp [WTree.points]
      · intro x
        simp [WTree.span, max_eq_left ((Disk.tree_span_nonnegative L p).trans (le_max_left ..))]
    · obtain ⟨U, hU, ht⟩ := ihL h
      refine ⟨.node z U R, ?_, by simp [WTree.span, ht]⟩
      change Multiset.cons z ((U.points : Multiset V) + (R.points : Multiset V)) =
        Multiset.cons p (Multiset.cons z ((L.points : Multiset V) + (R.points : Multiset V)))
      rw [hU, Multiset.cons_add, Multiset.cons_swap]
    · obtain ⟨U, hU, ht⟩ := ihR h
      refine ⟨.node z L U, ?_, by simp [WTree.span, ht]⟩
      change Multiset.cons z ((L.points : Multiset V) + (U.points : Multiset V)) =
        Multiset.cons p (Multiset.cons z ((L.points : Multiset V) + (R.points : Multiset V)))
      rw [hU, Multiset.add_cons, Multiset.cons_swap]

omit [NormedSpace ℝ V] in
private theorem add_copies (T : WTree V) (E : Multiset V) (h : ∀ p ∈ E, p ∈ T.points) :
    ∃ U : WTree V, (U.points : Multiset V) = (T.points : Multiset V) + E ∧
      ∀ x, U.span x = T.span x := by
  induction E using Multiset.induction_on with
  | empty => exact ⟨T, by simp, fun _ => rfl⟩
  | cons p E ih =>
    obtain ⟨U, hU, hu⟩ := ih (fun q hq => h q (Multiset.mem_cons_of_mem hq))
    have hp : p ∈ (U.points : Multiset V) := by
      rw [hU]; exact Multiset.mem_add.mpr (Or.inl (h p (Multiset.mem_cons_self ..)))
    obtain ⟨R, hR, hr⟩ := add_copy U p hp
    exact ⟨R, by rw [hR, hU, Multiset.add_cons], fun x => (hr x).trans (hu x)⟩

omit [NormedSpace ℝ V] in
private theorem restore_sites [DecidableEq V] (M : Multiset V) (T : WTree V) {B : ℝ} {start : V}
    (hn : (T.points : Multiset V) = M.toFinset.val) (ht : T.span start ≤ B) :
    ∃ U : WTree V, (U.points : Multiset V) = M ∧ U.span start ≤ B := by
  classical
  have hle : M.toFinset.val ≤ M := M.dedup_le
  obtain ⟨U, hU, hu⟩ := add_copies T (M - M.toFinset.val) (by
    intro x hx
    change x ∈ (T.points : Multiset V)
    rw [hn]
    exact Multiset.mem_toFinset.mpr (Multiset.mem_of_le (tsub_le_self (a := M)) hx))
  exact ⟨U, by rw [hU, hn, add_tsub_cancel_of_le hle], (hu start).le.trans ht⟩

def ConvexDeadline (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] (B : ℝ) : Prop :=
  ∀ (n : ℕ) (pos : Fin n → V), (∀ i, ‖pos i‖ ≤ 1) →
    (∀ i, pos i ∈ frontier (convexHull ℝ (range pos))) →
    ∃ T : WTree V, T.points.Perm (List.ofFn pos) ∧ T.span 0 ≤ B

private theorem deadline_attained (hdim : Module.finrank ℝ V = 2) :
    ConvexDeadline V (1 + bigLambda V) := by
  classical
  have : FiniteDimensional ℝ V := Module.finite_of_finrank_pos (by omega)
  intro n pos hp hf
  let M := (List.ofFn pos : Multiset V)
  have hM : (M.toFinset : Set V) = range pos := by
    ext z
    simp [M, List.mem_ofFn]
  have mem {z : V} (hz : z ∈ M.toFinset) : ∃ i, pos i = z := by
    change z ∈ range pos
    rwa [← hM]
  obtain ⟨T, hn, ht⟩ := Disk.convex_all_sizes hdim M.toFinset
    (fun z hz => by obtain ⟨i, rfl⟩ := mem hz; exact hp i)
    (fun z hz => by obtain ⟨i, rfl⟩ := mem hz; rw [hM]; exact hf i)
  obtain ⟨U, hu, htU⟩ := restore_sites M T hn ht
  exact ⟨U, Multiset.coe_eq_coe.mp hu, htU⟩

private theorem deadline_forced (hdim : Module.finrank ℝ V = 2) {B : ℝ}
    (hB : ConvexDeadline V B) : 1 + bigLambda V ≤ B := by
  have : FiniteDimensional ℝ V := Module.finite_of_finrank_pos (by omega)
  obtain ⟨pos, _, hu, hleast⟩ := Disk.four_attain hdim
  have inBall : convexHull ℝ (range pos) ⊆ closedBall 0 1 := by
    apply convexHull_min _ (convex_closedBall ..)
    rintro _ ⟨i, rfl⟩
    simp [mem_closedBall, dist_zero_right, hu]
  have hf (i : Fin 4) : pos i ∈ frontier (convexHull ℝ (range pos)) := by
    refine ⟨subset_closure (subset_convexHull ℝ _ ⟨i, rfl⟩), fun hint => ?_⟩
    have hh := interior_mono inBall hint
    rw [interior_closedBall 0 one_ne_zero] at hh
    simp [mem_ball, hu] at hh
  obtain ⟨T, hm, ht⟩ := hB 4 pos (fun i => (hu i).le) hf
  exact (hleast.2 ⟨T, hm, rfl⟩).trans ht

theorem convex_position_sharp (hdim : Module.finrank ℝ V = 2) :
    IsLeast {B | ConvexDeadline V B} (1 + bigLambda V) :=
  ⟨deadline_attained hdim, fun _ hB => deadline_forced hdim hB⟩

end FreezeTag
