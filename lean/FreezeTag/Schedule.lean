import FreezeTag.Defs

open Real

noncomputable section

namespace FreezeTag

variable {V : Type*} [NormedAddCommGroup V]

def walkLen : V → List V → ℝ
  | _, [] => 0
  | x, y :: ys => ‖y - x‖ + walkLen y ys

def chain : List V → WTree V
  | [] => .nil
  | y :: ys => .node y (chain ys) .nil

def serverStart (p : V) : List V → V × ℝ
  | [] => (p, 0)
  | a :: _ => (a, ‖a - p‖)

def SideServed (lam : ℝ) (p : V) (A C : List V) : Prop :=
  walkLen p A ≤ lam ∧
    ∃ Cw Cs : List V, C = Cw ++ Cs ∧ (A = [] → Cw = [] ∨ Cs = []) ∧ walkLen p (A ++ Cw) ≤ lam ∧
      (Cs = [] ∨ ∃ (B : List V) (xk : V) (F : List V), Cs = B ++ xk :: F ∧
        (serverStart p A).2 + ‖xk - (serverStart p A).1‖ + max (walkLen xk B.reverse) (walkLen xk F) ≤ lam)

theorem walkLen_nonneg (x : V) (ys : List V) : 0 ≤ walkLen x ys := by
  induction ys generalizing x with
  | nil => simp [walkLen]
  | cons y ys ih => simp only [walkLen]; exact add_nonneg (norm_nonneg _) (ih y)

theorem walkLen_append (x : V) (ys zs : List V) :
    walkLen x (ys ++ zs) = walkLen x ys + walkLen ((x :: ys).getLast (by simp)) zs := by
  induction ys generalizing x with
  | nil => simp [walkLen]
  | cons y ys ih =>
    simp only [List.cons_append, walkLen, ih y, List.getLast_cons_cons]
    ring

theorem span_chain (x : V) (ys : List V) : (chain ys).span x = walkLen x ys := by
  induction ys generalizing x with
  | nil => simp [chain, WTree.span, walkLen]
  | cons y ys ih =>
    simp only [chain, WTree.span, walkLen, ih y]
    rw [max_eq_left (walkLen_nonneg y ys)]

omit [NormedAddCommGroup V] in
theorem points_chain (ys : List V) : (chain ys).points = ys := by
  induction ys with
  | nil => simp [chain, WTree.points]
  | cons y ys ih => simp [chain, WTree.points, ih]

theorem exists_tree_of_sideServed {lam : ℝ} {p : V} {A C : List V} (h : SideServed lam p A C) :
    ∃ T : WTree V, (∀ x, x ∈ T.points ↔ x ∈ A ∨ x ∈ C) ∧ T.span p ≤ lam := by
  obtain ⟨hA, Cw, Cs, rfl, hempty, hwalk, hserve⟩ := h

  have server : ∀ s : V, ∃ S : WTree V, (∀ x, x ∈ S.points ↔ x ∈ Cs) ∧
      (Cs = [] → S.span s = 0) ∧
      (Cs ≠ [] → (serverStart p A).2 + S.span (serverStart p A).1 ≤ lam) := by
    intro _
    rcases hserve with hCs | ⟨B, xk, F, hCs, hle⟩
    · exact ⟨.nil, by simp [hCs, WTree.points], fun _ => by simp [WTree.span], fun h => absurd hCs h⟩
    · refine ⟨.node xk (chain B.reverse) (chain F), ?_, ?_, ?_⟩
      · intro x; simp [WTree.points, points_chain, hCs]; tauto
      · intro h; simp [hCs] at h
      · intro _
        simp only [WTree.span, span_chain]
        linarith
  cases A with
  | nil =>
    rcases hempty rfl with hCw | hCs
    · subst hCw
      obtain ⟨S, hSpts, hS0, hSle⟩ := server p
      refine ⟨S, fun x => by simp [hSpts], ?_⟩
      by_cases hCs : Cs = []
      · rw [hS0 hCs]; simpa [walkLen] using hA
      · simpa [serverStart] using hSle hCs
    · subst hCs
      refine ⟨chain Cw, fun x => by simp [points_chain], ?_⟩
      rw [span_chain]; simpa using hwalk
  | cons a A' =>
    obtain ⟨S, hSpts, hS0, hSle⟩ := server a
    refine ⟨.node a (chain (A' ++ Cw)) S, ?_, ?_⟩
    · intro x; simp [WTree.points, points_chain, hSpts]; tauto
    · simp only [WTree.span, span_chain]
      simp only [List.cons_append, walkLen] at hwalk
      apply add_le_of_le_sub_left
      apply max_le
      · linarith
      · by_cases hCs : Cs = []
        · rw [hS0 hCs]; linarith [walkLen_nonneg a (A' ++ Cw)]
        · have := hSle hCs; simp only [serverStart] at this; linarith

theorem exists_tree_of_served [NormedSpace ℝ V] {lam : ℝ} {p : V} (hp : ‖p‖ = 1) {A C A' C' : List V}
    (h : SideServed lam p A C) (h' : SideServed lam p A' C') :
    ∃ T : WTree V, (∀ x, x ∈ T.points ↔ x = p ∨ x ∈ A ∨ x ∈ C ∨ x ∈ A' ∨ x ∈ C') ∧ T.span 0 ≤ 1 + lam := by
  obtain ⟨T1, h1pts, h1le⟩ := exists_tree_of_sideServed h
  obtain ⟨T2, h2pts, h2le⟩ := exists_tree_of_sideServed h'
  refine ⟨.node p T1 T2, ?_, ?_⟩
  · intro x; simp [WTree.points, h1pts, h2pts]; tauto
  · simp only [WTree.span, sub_zero, hp]
    linarith [max_le h1le h2le]

end FreezeTag
