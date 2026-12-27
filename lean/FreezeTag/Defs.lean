import Mathlib

open Real Set Metric

noncomputable section

namespace FreezeTag

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

def bigLambda (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] : ℝ :=
  sSup {r : ℝ | ∃ u v : V, ‖u‖ ≤ 1 ∧ ‖v‖ ≤ 1 ∧ r = ‖u + v‖ + ‖u - v‖}

def jamesConst (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] : ℝ :=
  sSup {r : ℝ | ∃ x y : V, ‖x‖ = 1 ∧ ‖y‖ = 1 ∧ r = min ‖x + y‖ ‖x - y‖}

inductive WTree (V : Type*) where
  | nil : WTree V
  | node : V → WTree V → WTree V → WTree V

def WTree.points : WTree V → List V
  | .nil => []
  | .node p l r => p :: (l.points ++ r.points)

def WTree.span : V → WTree V → ℝ
  | _, .nil => 0
  | x, .node p l r => ‖p - x‖ + max (WTree.span p l) (WTree.span p r)

def circlePt (e : V ≃ₗ[ℝ] ℂ) (θ : ℝ) : V :=
  ‖e.symm (Complex.exp (θ * Complex.I))‖⁻¹ • e.symm (Complex.exp (θ * Complex.I))

def perimeter (e : V ≃ₗ[ℝ] ℂ) : ℝ :=
  (eVariationOn (circlePt e) (Icc 0 (2 * π))).toReal

end FreezeTag
