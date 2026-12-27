import Mathlib

open Real Set Metric

noncomputable section

namespace FreezeTag

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

def bigLambda (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] : ℝ :=
  sSup {r : ℝ | ∃ u v : V, ‖u‖ ≤ 1 ∧ ‖v‖ ≤ 1 ∧ r = ‖u + v‖ + ‖u - v‖}

inductive WTree (V : Type*) where
  | nil : WTree V
  | node : V → WTree V → WTree V → WTree V

def WTree.points : WTree V → List V
  | .nil => []
  | .node p l r => p :: (l.points ++ r.points)

def WTree.span : V → WTree V → ℝ
  | _, .nil => 0
  | x, .node p l r => ‖p - x‖ + max (WTree.span p l) (WTree.span p r)

def ConvexDeadline (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] (B : ℝ) : Prop :=
  ∀ (n : ℕ) (pos : Fin n → V), (∀ i, ‖pos i‖ ≤ 1) →
    (∀ i, pos i ∈ frontier (convexHull ℝ (range pos))) →
    ∃ T : WTree V, T.points.Perm (List.ofFn pos) ∧ T.span 0 ≤ B

theorem convex_position_sharp (hdim : Module.finrank ℝ V = 2) :
    IsLeast {B | ConvexDeadline V B} (1 + bigLambda V) := by
  sorry

end FreezeTag
