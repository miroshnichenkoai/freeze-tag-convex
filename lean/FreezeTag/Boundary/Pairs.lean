import FreezeTag.Boundary.Cycle

open Real Set
noncomputable section
namespace FreezeTag.Disk.Boundary

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

private theorem pair_shortcut (C : Cycle V 14) (hdim : Module.finrank ℝ V = 2) (a : ℕ)
    (budget : ∑ j ∈ Finset.range 7, C.arc (a+2*j) 1 ≤ 1/7) :
    ∃ j < 7, let i := a+2*j
      (C.arc i 1 + C.arc (i+6) 1)*C.length + C.chord i 2 + C.chord (i+2) 4 ≤ bigLambda V := by
  let c (j k : ℕ) := C.chord (a+2*j) k
  let h (j : ℕ) := C.clock (a+2*j)
  let ε (j : ℕ) := C.arc (a+2*j) 1
  let J := Finset.range 7
  let S (k : ℕ) : ℝ := ∑ j ∈ J, c j k
  have shift (b k : ℕ) : ∑ j ∈ J, c (j+b) k = S k := by
    apply (Cycle.sum_shift (fun j => c j k) 7 b 0 (fun j => ?_)).trans (by simp [S,J])
    change C.chord (a+2*(j+7)) k = C.chord (a+2*j) k + 0
    rw [show a+2*(j+7) = a+2*j+14 by omega, C.chord_period, add_zero]
  have hper (j : ℕ) : h (j+7) = h j + 1 := by
    dsimp [h]; rw [show a+2*(j+7) = a+2*j+14 by omega, C.clock_period hdim]
  have eshift : ∑ j ∈ J, ε (j+3) = ∑ j ∈ J, ε j := by
    have ep (j : ℕ) : ε (j+7) = ε j + 0 := by
      dsimp [ε, Cycle.arc]
      rw [show a+2*(j+7)+1 = a+2*j+1+14 by omega, show a+2*(j+7) = a+2*j+14 by omega,
        C.clock_period hdim, C.clock_period hdim]; ring
    simpa [J] using Cycle.sum_shift ε 7 3 0 ep
  have total : ∑ j ∈ J, (h (j+1)-h j) = 1 := by
    rw [Finset.sum_sub_distrib, show ∑ j ∈ J, h (j+1) = _ from Cycle.sum_shift h 7 1 1 hper]
    ring
  have step (j : ℕ) : c j 2 ≤ (h (j+1)-h j)*C.length := by
    simpa only [c,h,Cycle.arc,show a+2*(j+1) = a+2*j+2 by omega] using C.travel hdim (a+2*j) 2
  have near : S 2 ≤ C.length := by
    have hh := Finset.sum_le_sum (s := J) (fun j _ => step j)
    rwa [← Finset.sum_mul,total,one_mul] at hh
  have quad (j : ℕ) : c j 4 + c (j+2) 4 + c (j+4) 4 + c (j+6) 2 ≤ 2*bigLambda V := by
    dsimp only [c]
    rw [show a+2*(j+2) = a+2*j+4 by omega, show a+2*(j+4) = a+2*j+4+4 by omega,
      show a+2*(j+6) = a+2*j+4+4+4 by omega]
    exact C.quadrilateral _ 4 4 4 2 rfl
  have cq := Finset.sum_le_sum (s := J) (fun j _ => quad j)
  simp only [Finset.sum_add_distrib, shift, Finset.sum_const, nsmul_eq_mul] at cq
  change S 4 + S 4 + S 4 + S 2 ≤ (J.card:ℝ)*(2*bigLambda V) at cq
  have jc : J.card = 7 := Finset.card_range _
  rw [jc] at cq
  have sumE := mul_le_mul_of_nonneg_right budget (C.length_pos hdim).le
  change (∑ j ∈ J, ε j)*C.length ≤ _ at sumE
  have bound : ∑ j ∈ J, ((ε j + ε (j+3))*C.length + c j 2 + c (j+1) 4) ≤
      ∑ _ ∈ J, bigLambda V := by
    simp only [Finset.sum_add_distrib, shift, ← Finset.sum_mul, eshift, Finset.sum_const, nsmul_eq_mul, jc]
    change ((∑ j ∈ J, ε j)+(∑ j ∈ J, ε j))*C.length + S 2 + S 4 ≤ _
    norm_num only [Nat.cast_ofNat] at cq ⊢
    linarith [(C.radial_budget hdim).1, (C.length_pos hdim).le]
  obtain ⟨j,hj,b⟩ := Finset.exists_le_of_sum_le (Finset.nonempty_range_iff.mpr (by decide : 7 ≠ 0)) bound
  refine ⟨j,Finset.mem_range.mp hj,?_⟩
  dsimp only [ε,c] at b
  rw [show a+2*(j+3) = a+2*j+6 by omega, show a+2*(j+1) = a+2*j+2 by omega] at b
  exact b

private def pairsTree : WTree (Fin 14) :=
  .node 1
    (.node 0 (.node 2 (chain [3,4,5]) (chain [6,7])) (chain [13,12,11,10]))
    (chain [8,9])

theorem fourteen_paired (C : Cycle V 14) (hdim : Module.finrank ℝ V = 2) (a : ℕ)
    (within : ∀ j, C.arc (a+2*j) 1 ≤ 1/25) (between : ∀ j, C.arc (a+2*j) 2 ≤ 1/6)
    (total : ∑ j ∈ Finset.range 7, C.arc (a+2*j) 1 ≤ 1/7) :
    ∃ T : WTree V, (T.points : Multiset V) = Finset.univ.val.map C.sites ∧ T.span 0 ≤ 1+bigLambda V := by
  obtain ⟨j, _, hard⟩ := pair_shortcut C hdim a total
  let i := a+2*j
  let f (k : ℕ) := C.point (i+k)
  let t (k : ℕ) := C.clock (i+k)*C.length
  have L0 := (C.length_pos hdim).le
  have cap := (C.radial_budget hdim).1
  have diam := (C.radial_budget hdim).2
  have edge (b c : ℕ) (h : b ≤ c) : ‖f c - f b‖ ≤ t c-t b := by
    have hh := C.travel hdim (i+b) (c-b)
    dsimp only [Cycle.chord,Cycle.arc] at hh
    rw [show i+b+(c-b) = i+c by omega] at hh; dsimp only [t,f]; linarith
  have rev (b c : ℕ) (h : b ≤ c) := (norm_sub_rev (f b) (f c)).le.trans (edge b c h)
  have short (k : ℕ) : t (2*k+1)-t (2*k) ≤ C.length/25 := by
    have hh := mul_le_mul_of_nonneg_right (within (j+k)) L0
    dsimp only [Cycle.arc] at hh
    rw [show a+2*(j+k) = i+2*k by dsimp [i]; omega] at hh
    dsimp only [t]; rw [← Nat.add_assoc]; linarith
  have stride (k : ℕ) : t (2*k+2)-t (2*k) ≤ C.length/6 := by
    have hh := mul_le_mul_of_nonneg_right (between (j+k)) L0
    dsimp only [Cycle.arc] at hh
    rw [show a+2*(j+k) = i+2*k by dsimp [i]; omega] at hh
    dsimp only [t]; rw [← Nat.add_assoc]; linarith
  have wrap : f 14 = f 0 := by dsimp only [f]; rw [C.point_period, Nat.add_zero]
  have ret := rev 13 14 (by decide)
  rw [wrap] at ret
  have far : ‖f 8 - f 1‖ ≤ 2 := by linarith [norm_sub_le (f 8) (f 1), C.unit (i+8), C.unit (i+1)]
  have hard' : t 1-t 0 + (t 7-t 6) + ‖f 2-f 0‖ + ‖f 6-f 2‖ ≤ bigLambda V := by
    dsimp only [Cycle.arc, Cycle.chord] at hard
    dsimp only [i,f,t]; simp only [Nat.add_zero] at *; linarith
  have hx : ‖f 1‖ = 1 := C.unit _
  let T := pairsTree.relabel (fun k => f k.val)
  refine ⟨T, C.rotated_nodes i pairsTree (by decide +kernel), ?_⟩
  simp only [T,pairsTree,chain,WTree.relabel,WTree.span,sub_zero,max_self,add_zero,add_max,max_le_iff]
  norm_num1
  simp only [(show ((0 : Fin 14) : ℕ) = 0 from rfl), (show ((1 : Fin 14) : ℕ) = 1 from rfl), (show ((2 : Fin 14) : ℕ) = 2 from rfl), (show ((3 : Fin 14) : ℕ) = 3 from rfl), (show ((4 : Fin 14) : ℕ) = 4 from rfl), (show ((5 : Fin 14) : ℕ) = 5 from rfl), (show ((6 : Fin 14) : ℕ) = 6 from rfl), (show ((7 : Fin 14) : ℕ) = 7 from rfl), (show ((8 : Fin 14) : ℕ) = 8 from rfl), (show ((9 : Fin 14) : ℕ) = 9 from rfl), (show ((10 : Fin 14) : ℕ) = 10 from rfl), (show ((11 : Fin 14) : ℕ) = 11 from rfl), (show ((12 : Fin 14) : ℕ) = 12 from rfl), (show ((13 : Fin 14) : ℕ) = 13 from rfl), hx]
  have u := edge 0 1 (by decide)
  rw [norm_sub_rev (f 0) (f 1)]
  repeat' apply And.intro
  all_goals
    linarith [hard', u, edge 6 7 (by decide), edge 2 3 (by decide), edge 3 4 (by decide),
      edge 4 5 (by decide), edge 0 2 (by decide), rev 12 13 (by decide), rev 11 12 (by decide),
      rev 10 11 (by decide), ret, far, edge 8 9 (by decide), short 0, short 2, short 4,
      stride 0,stride 1,stride 5,stride 6, norm_nonneg (f 9-f 8), norm_nonneg (f 7-f 6),
      norm_nonneg (f 5-f 4), norm_nonneg (f 4-f 3), norm_nonneg (f 10-f 11),
      norm_nonneg (f 11-f 12), norm_nonneg (f 12-f 13)]

end FreezeTag.Disk.Boundary
