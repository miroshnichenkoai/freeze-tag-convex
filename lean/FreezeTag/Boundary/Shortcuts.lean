import FreezeTag.Boundary.Cycle

open Real Set
noncomputable section
namespace FreezeTag.Disk.Boundary

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

private theorem shortcut (C : Cycle V 14) (hdim : Module.finrank ℝ V = 2)
    (half : ∀ i, C.arc i 6 ≤ 1/2) :
    ∃ i < 14, C.chord (i+5) 1 + C.chord (i+4) 1 + C.chord i 4 ≤ bigLambda V := by
  let J := Finset.range 14
  let S (k : ℕ) : ℝ := ∑ i ∈ J, C.chord i k
  have rotate (a k : ℕ) : ∑ i ∈ J, C.chord (i+a) k = S k := C.sum_chords a k
  have short : S 1 ≤ C.length := by
    have hh := Finset.sum_le_sum (s := J) (fun i _ => C.travel hdim i 1)
    rw [← Finset.sum_mul, C.sum_arcs hdim] at hh
    simpa only [Nat.cast_one, one_mul] using hh
  have q : ∀ i, C.chord i 4 + C.chord (i+4) 4 + C.chord (i+8) 4 + C.chord (i+12) 2 ≤ 2*bigLambda V :=
    fun i => C.quadrilateral i 4 4 4 2 rfl
  have qsum := Finset.sum_le_sum (s := J) (fun i _ => q i)
  simp only [Finset.sum_add_distrib, rotate, Finset.sum_const, nsmul_eq_mul] at qsum
  have card : J.card = 14 := Finset.card_range _
  rw [card] at qsum
  have lower := Finset.sum_le_sum (s := J) (fun i _ => C.antipodal_lower hdim i 6 (by decide) (half i))
  simp only [Finset.sum_sub_distrib, ← Finset.sum_mul, Finset.sum_const, nsmul_eq_mul, C.sum_arcs hdim,
    card] at lower
  have three (i : ℕ) : C.chord i 6 ≤ C.chord i 2 + C.chord (i+2) 2 + C.chord (i+4) 2 := by
    have a := norm_sub_le_norm_sub_add_norm_sub (C.point (i+6)) (C.point (i+4)) (C.point i)
    have b := norm_sub_le_norm_sub_add_norm_sub (C.point (i+4)) (C.point (i+2)) (C.point i)
    dsimp only [Cycle.chord]; linarith
  have upper := Finset.sum_le_sum (s := J) (fun i _ => three i)
  simp only [Finset.sum_add_distrib, rotate] at upper
  change _ ≤ S 6 at lower
  have ar : ∑ i ∈ J, C.arc i 6 = 6 := C.sum_arcs hdim 6
  rw [ar] at lower
  change S 6 ≤ S 2 + S 2 + S 2 at upper
  change S 4 + S 4 + S 4 + S 2 ≤ _ at qsum
  have ratio := (C.radial_budget hdim).1
  have b4 := bigLambda_le_four (V := V)
  have avg : ∑ i ∈ J, (C.chord (i+5) 1 + C.chord (i+4) 1 + C.chord i 4) ≤
      ∑ _ ∈ J, bigLambda V := by
    simp only [Finset.sum_add_distrib, rotate, Finset.sum_const, nsmul_eq_mul, card]
    change S 1 + S 1 + S 4 ≤ _
    norm_num only [Nat.cast_ofNat] at qsum lower ⊢
    linarith
  obtain ⟨i, hi, h⟩ := Finset.exists_le_of_sum_le (Finset.nonempty_range_iff.mpr (by decide : 14 ≠ 0)) avg
  exact ⟨i, Finset.mem_range.mp hi, h⟩

private def leaf (i : Fin 14) : WTree (Fin 14) := .node i .nil .nil

private def shortcutTree : WTree (Fin 14) :=
  .node 6
    (.node 5 (.node 4 (leaf 0) (.node 2 (leaf 1) (leaf 3))) (leaf 13))
    (.node 7 (.node 8 (.node 9 (.node 10 (leaf 11) .nil) .nil) .nil) (leaf 12))

theorem fourteen_shortcut (C : Cycle V 14) (hdim : Module.finrank ℝ V = 2)
    (near : ∀ i, C.arc i 1 ≤ 1/8) (five : ∀ i, C.arc i 5 ≤ 17/40)
    (back : ∀ i, C.arc i 4 + C.arc i 1 ≤ 17/40) (half : ∀ i, C.arc i 6 ≤ 1/2) :
    ∃ T : WTree V, (T.points : Multiset V) = Finset.univ.val.map C.sites ∧ T.span 0 ≤ 1+bigLambda V := by
  obtain ⟨i, _, cut⟩ := shortcut C hdim half
  let f (k : ℕ) := C.point (i+k)
  let t (k : ℕ) := C.clock (i+k) * C.length
  have pos := (C.length_pos hdim).le
  have budgets := C.radial_budget hdim
  have edge (a b : ℕ) (ab : a ≤ b) : ‖f b-f a‖ ≤ t b-t a := by
    have h := C.travel hdim (i+a) (b-a)
    dsimp only [Cycle.chord, Cycle.arc] at h
    rw [show i+a+(b-a) = i+b by omega] at h
    dsimp only [f,t]; linarith
  have maxEdge (a b : ℕ) : ‖f b - f a‖ ≤ 2 := by
    have base := norm_sub_le (f b) (f a)
    have h1 : ‖f a‖ = 1 := C.unit _
    have h2 : ‖f b‖ = 1 := C.unit _
    linarith
  have gap (k : ℕ) : t (k+1)-t k + 2 ≤ bigLambda V := by
    have h := mul_le_mul_of_nonneg_right (near (i+k)) pos
    dsimp only [t, Cycle.arc] at *; rw [← Nat.add_assoc]; linarith
  have five' (k : ℕ) : t (k+5)-t k ≤ bigLambda V := by
    have h := mul_le_mul_of_nonneg_right (five (i+k)) pos
    dsimp only [t, Cycle.arc] at *; rw [← Nat.add_assoc]; linarith
  have back' : t 6-t 2 + (t 3-t 2) ≤ bigLambda V := by
    have h := mul_le_mul_of_nonneg_right (back (i+2)) pos
    dsimp only [t, Cycle.arc] at *; linarith
  change ‖f 6-f 5‖ + ‖f 5-f 4‖ + ‖f 4-f 0‖ ≤ _ at cut
  let T := shortcutTree.relabel (fun j => f j.val)
  refine ⟨T, C.rotated_nodes i shortcutTree (by decide +kernel), ?_⟩
  have reverse (a b : ℕ) (ab : a ≤ b) := (norm_sub_rev (f a) (f b)).le.trans (edge a b ab)
  have hx : ‖f 6‖ = 1 := C.unit _
  simp only [T,shortcutTree,leaf,WTree.relabel,WTree.span,sub_zero,max_self,add_zero,
    add_max, max_le_iff]
  simp only [(show ((0 : Fin 14) : ℕ) = 0 from rfl), (show ((1 : Fin 14) : ℕ) = 1 from rfl), (show ((2 : Fin 14) : ℕ) = 2 from rfl), (show ((3 : Fin 14) : ℕ) = 3 from rfl), (show ((4 : Fin 14) : ℕ) = 4 from rfl), (show ((5 : Fin 14) : ℕ) = 5 from rfl), (show ((6 : Fin 14) : ℕ) = 6 from rfl), (show ((7 : Fin 14) : ℕ) = 7 from rfl), (show ((8 : Fin 14) : ℕ) = 8 from rfl), (show ((9 : Fin 14) : ℕ) = 9 from rfl), (show ((10 : Fin 14) : ℕ) = 10 from rfl), (show ((11 : Fin 14) : ℕ) = 11 from rfl), (show ((12 : Fin 14) : ℕ) = 12 from rfl), (show ((13 : Fin 14) : ℕ) = 13 from rfl), hx]
  rw [norm_sub_rev (f 5) (f 6), norm_sub_rev (f 4) (f 5), norm_sub_rev (f 0) (f 4)]
  have nonneg := norm_nonneg (f 11 - f 10)
  repeat' apply And.intro
  all_goals
    linarith [gap 5, gap 6, five' 1, five' 6, back', cut, edge 5 6 (by decide),
      edge 4 5 (by decide), reverse 2 4 (by decide), reverse 1 2 (by decide), edge 2 3 (by decide),
      edge 6 7 (by decide), edge 7 8 (by decide), edge 8 9 (by decide), edge 9 10 (by decide),
      edge 10 11 (by decide), maxEdge 7 12, maxEdge 5 13, norm_nonneg (f 10 - f 9),
      norm_nonneg (f 9 - f 8), norm_nonneg (f 11-f 10)]

end FreezeTag.Disk.Boundary
