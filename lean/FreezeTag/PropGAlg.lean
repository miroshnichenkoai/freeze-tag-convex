import Mathlib
import FreezeTag.PropGFinal

noncomputable section

namespace FreezeTag.PropG

def octagonBound (A B al be : ℝ) : ℝ :=
  let lam := A + B
  let su := (lam + al + be) / 2
  let sv := (lam - al - be) / 2
  let D := A * B - al * be
  let t := be + B - A - al
  let t' := A - al + be - B
  (lam - 2) * (min (2 * |be| + A * |B - be|) (2 * |be| + A * |B + be|) / D +
      min (2 * |al| + B * |A - al|) (2 * |al| + B * |A + al|) / D) +
    (2 - su) * (min (2 * (A + be) + A * |t'|) (2 * (B + al) + B * |t'|) / D) +
    (2 - sv) * (min (2 * (A - be) + A * |t|) (2 * (B - al) + B * |t|) / D)

def InPi (A B al be : ℝ) : Prop :=
  A ≤ 2 ∧ B ≤ 2 ∧ (28284271 : ℝ) / 10000000 ≤ A + B ∧ |al| ≤ 2 - A ∧ |be| ≤ 2 - B

theorem propG_alg (margin : ℝ) (hm : margin = 0 ∨ margin = 9 / 100) {A B al be : ℝ} (h : InPi A B al be) :
    octagonBound A B al be < 2 * (A + B) - 2 - margin := by
  have h' : inPi A B al be := h
  have e : octagonBound A B al be = octB A B al be := rfl
  obtain ⟨h1, h2, h3, -, -⟩ := h
  have hlo : ((28284271 : ℤ) : ℝ) / ((10000000 : ℕ) : ℝ) ≤ A + B := by push_cast; linarith
  have hhi : A + B ≤ (((28284271 : ℤ) : ℝ) + ((11715729 : ℤ) : ℝ)) / ((10000000 : ℕ) : ℝ) := by
    push_cast; linarith
  rw [e]
  rcases hm with rfl | rfl
  · have := boundG0 A B al be h' hlo hhi
    push_cast at this; linarith
  · have := boundG9 A B al be h' hlo hhi
    push_cast at this; linarith

def lemmaBRows : List (ℚ × ℚ × ℚ) :=
  [(28284 / 10000, 284 / 100, 747 / 1000), (284 / 100, 286 / 100, 733 / 1000), (286 / 100, 288 / 100, 708 / 1000),
   (288 / 100, 29 / 10, 683 / 1000), (29 / 10, 295 / 100, 658 / 1000), (295 / 100, 3, 601 / 1000),
   (3, 31 / 10, 55 / 100), (31 / 10, 32 / 10, 44 / 100), (32 / 10, 34 / 10, 35 / 100), (34 / 10, 36 / 10, 20 / 100),
   (36 / 10, 38 / 10, 95 / 1000), (38 / 10, 4, 35 / 1000)]

theorem lemmaB_alg {lo hi b : ℚ} (hrow : (lo, hi, b) ∈ lemmaBRows) {A B al be : ℝ} (h : InPi A B al be)
    (hlo : (lo : ℝ) ≤ A + B) (hhi : A + B ≤ hi) :
    octagonBound A B al be < (A + B) + b := by
  have h' : inPi A B al be := h
  have e : octagonBound A B al be = octB A B al be := rfl
  rw [e]
  simp only [lemmaBRows, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hrow
  rcases hrow with hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr
  · obtain ⟨rfl, rfl, rfl⟩ := hr
    have := boundB1 A B al be h' (by push_cast at hlo ⊢; linarith) (by push_cast at hhi ⊢; linarith)
    push_cast at this ⊢; linarith
  · obtain ⟨rfl, rfl, rfl⟩ := hr
    have := boundB2 A B al be h' (by push_cast at hlo ⊢; linarith) (by push_cast at hhi ⊢; linarith)
    push_cast at this ⊢; linarith
  · obtain ⟨rfl, rfl, rfl⟩ := hr
    have := boundB3 A B al be h' (by push_cast at hlo ⊢; linarith) (by push_cast at hhi ⊢; linarith)
    push_cast at this ⊢; linarith
  · obtain ⟨rfl, rfl, rfl⟩ := hr
    have := boundB4 A B al be h' (by push_cast at hlo ⊢; linarith) (by push_cast at hhi ⊢; linarith)
    push_cast at this ⊢; linarith
  · obtain ⟨rfl, rfl, rfl⟩ := hr
    have := boundB5 A B al be h' (by push_cast at hlo ⊢; linarith) (by push_cast at hhi ⊢; linarith)
    push_cast at this ⊢; linarith
  · obtain ⟨rfl, rfl, rfl⟩ := hr
    have := boundB6 A B al be h' (by push_cast at hlo ⊢; linarith) (by push_cast at hhi ⊢; linarith)
    push_cast at this ⊢; linarith
  · obtain ⟨rfl, rfl, rfl⟩ := hr
    have := boundB7 A B al be h' (by push_cast at hlo ⊢; linarith) (by push_cast at hhi ⊢; linarith)
    push_cast at this ⊢; linarith
  · obtain ⟨rfl, rfl, rfl⟩ := hr
    have := boundB8 A B al be h' (by push_cast at hlo ⊢; linarith) (by push_cast at hhi ⊢; linarith)
    push_cast at this ⊢; linarith
  · obtain ⟨rfl, rfl, rfl⟩ := hr
    have := boundB9 A B al be h' (by push_cast at hlo ⊢; linarith) (by push_cast at hhi ⊢; linarith)
    push_cast at this ⊢; linarith
  · obtain ⟨rfl, rfl, rfl⟩ := hr
    have := boundB10 A B al be h' (by push_cast at hlo ⊢; linarith) (by push_cast at hhi ⊢; linarith)
    push_cast at this ⊢; linarith
  · obtain ⟨rfl, rfl, rfl⟩ := hr
    have := boundB11 A B al be h' (by push_cast at hlo ⊢; linarith) (by push_cast at hhi ⊢; linarith)
    push_cast at this ⊢; linarith
  · obtain ⟨rfl, rfl, rfl⟩ := hr
    have := boundB12 A B al be h' (by push_cast at hlo ⊢; linarith) (by push_cast at hhi ⊢; linarith)
    push_cast at this ⊢; linarith

end FreezeTag.PropG
