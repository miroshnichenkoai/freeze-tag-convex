import FreezeTag.Circle
import FreezeTag.PropGAlg
import FreezeTag.PropGGeomAuxCore

open Real Set

noncomputable section

namespace FreezeTag

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

def Fact1 (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] : Prop :=
  ∀ (e : V ≃ₗ[ℝ] ℂ) (m : ℕ) (q : Fin (m + 1) → V),
    Metric.closedBall (0 : V) 1 ⊆ convexHull ℝ (Set.range q) →
    (∀ i : Fin (m + 1), ∃ f : V →L[ℝ] ℝ, f ≠ 0 ∧ f (q (i + 1)) = f (q i) ∧ ∀ j, f (q j) ≤ f (q i)) →
    perimeter e ≤ ∑ i, ‖q (i + 1) - q i‖

theorem exists_octagon (hdim : Module.finrank ℝ V = 2) (hF : Fact1 V) (hJames : √2 ≤ jamesConst V)
    (e : V ≃ₗ[ℝ] ℂ) :
    ∃ A B al be : ℝ, PropG.InPi A B al be ∧ A + B = bigLambda V ∧ perimeter e / 2 ≤ PropG.octagonBound A B al be := by

  obtain ⟨A, B, al, be, hPi, hlam, hper⟩ := Octagon.octagon_core hdim e (hF e 7) hJames
  exact ⟨A, B, al, be, hPi, hlam, hper⟩

theorem propG (hdim : Module.finrank ℝ V = 2) (hF : Fact1 V) (hJames : √2 ≤ jamesConst V) (e : V ≃ₗ[ℝ] ℂ)
    (margin : ℝ) (hm : margin = 0 ∨ margin = 9 / 100) :
    margin < 2 * bigLambda V - perimeter e / 2 - 2 := by
  obtain ⟨A, B, al, be, hPi, hlam, hper⟩ := exists_octagon hdim hF hJames e
  have := PropG.propG_alg margin hm hPi
  rw [← hlam]
  linarith

theorem lemmaB (hdim : Module.finrank ℝ V = 2) (hF : Fact1 V) (hJames : √2 ≤ jamesConst V) (e : V ≃ₗ[ℝ] ℂ)
    {lo hi b : ℚ} (hrow : (lo, hi, b) ∈ PropG.lemmaBRows) (hlo : (lo : ℝ) ≤ bigLambda V)
    (hhi : bigLambda V ≤ hi) :
    perimeter e / 2 - bigLambda V < b := by
  obtain ⟨A, B, al, be, hPi, hlam, hper⟩ := exists_octagon hdim hF hJames e
  rw [← hlam] at hlo hhi ⊢
  have := PropG.lemmaB_alg hrow hPi hlo hhi
  linarith

end FreezeTag
