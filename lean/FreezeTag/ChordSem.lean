import FreezeTag.Circle
import FreezeTag.ArcGeom
import FreezeTag.ChordOpts
import FreezeTag.LinCheckH

open Real Set

noncomputable section

namespace FreezeTag

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

namespace Chord

open FreezeTag.Lin

def pairOf (P : Params) (k : ℕ) : Option (ℕ × ℕ × Bool) :=
  ((pairs P.n).find? (fun ij => cIdx P ij.1 ij.2 == k || cIdx P ij.1 ij.2 + 1 == k)).map
    (fun ij => (ij.1, ij.2, cIdx P ij.1 ij.2 + 1 == k))

def pt (e : V ≃ₗ[ℝ] ℂ) (θ : ℕ → ℝ) (n a : ℕ) : V :=
  if a < n then circlePt e (θ a) else -circlePt e (θ (a - n))

def chordX (P : Params) (e : V ≃ₗ[ℝ] ℂ) (θ : ℕ → ℝ) : ℕ → ℝ := fun k =>
  if k < P.n then arcLen e (θ k) (θ (k + 1))
  else if k = P.n then perimeter e / 2 - bigLambda V
  else
    match pairOf P k with
    | some (i, j, false) => ‖circlePt e (θ j) - circlePt e (θ i)‖
    | some (i, j, true) => ‖circlePt e (θ i) + circlePt e (θ j)‖
    | none => 0

def evalF (f : Form) (x : ℕ → ℝ) : ℝ := dot f.coef x + f.const

structure Config (e : V ≃ₗ[ℝ] ℂ) (n : ℕ) (θ : ℕ → ℝ) : Prop where
  mono : StrictMono θ
  per : ∀ k, θ (k + n) = θ k + 2 * π

def Nondegenerate (e : V ≃ₗ[ℝ] ℂ) (n : ℕ) (θ : ℕ → ℝ) : Prop :=
  ∀ i < n, ∀ s, 1 ≤ s → s ≤ n - 1 →
    arcLen e (θ i) (θ (i + s)) ≠ bigLambda V ∧ arcLen e (θ i) (θ (i + s)) ≠ perimeter e / 2 ∧
      arcLen e (θ i) (θ (i + s)) ≠ perimeter e - bigLambda V

namespace DistEvalAux

theorem evalF_zero (x : ℕ → ℝ) : evalF Form.zero x = 0 := by simp [evalF, Form.zero, dot]

theorem evalF_cnst (c : ℤ) (x : ℕ → ℝ) : evalF (Form.cnst c) x = c := by simp [evalF, Form.cnst, dot]

theorem dot_replicate_zero_append (k : ℕ) (l : List ℤ) (x : ℕ → ℝ) :
    dot (List.replicate k 0 ++ l) x = dot l (fun j => x (j + k)) := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, List.cons_append, dot, ih]
    simp only [Int.cast_zero, zero_mul, zero_add]
    rfl

theorem evalF_var (k : ℕ) (x : ℕ → ℝ) : evalF (Form.var k) x = 10000 * x k := by
  show dot (List.replicate k 0 ++ [D]) x + ((0 : ℤ) : ℝ) = 10000 * x k
  rw [dot_replicate_zero_append]
  simp [dot, D]

theorem pairSum_succ (n i : ℕ) :
    ((List.range (i + 1)).map (fun i' => n - 1 - i')).sum =
      ((List.range i).map (fun i' => n - 1 - i')).sum + (n - 1 - i) := by
  simp [List.range_succ]

theorem pairSum_mono (n : ℕ) {i i' : ℕ} (h : i ≤ i') :
    ((List.range i).map (fun i' => n - 1 - i')).sum ≤
      ((List.range i').map (fun i'' => n - 1 - i'')).sum := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => rw [pairSum_succ]; omega

theorem pairIndex_lt (P : Params) {i j i' j' : ℕ} (hij : i < j) (hj : j < P.n) (hii : i < i') :
    pairIndex P i j < pairIndex P i' j' := by
  unfold pairIndex
  have h1 := pairSum_succ P.n i
  have h2 := pairSum_mono P.n (show i + 1 ≤ i' from hii)
  omega

theorem pairIndex_inj (P : Params) {i j i' j' : ℕ} (hij : i < j) (hj : j < P.n) (hij' : i' < j')
    (hj' : j' < P.n) (h : pairIndex P i j = pairIndex P i' j') : i = i' ∧ j = j' := by
  rcases lt_trichotomy i i' with hlt | heq | hgt
  · exact absurd h (ne_of_lt (pairIndex_lt P hij hj hlt))
  · subst heq
    unfold pairIndex at h
    omega
  · exact absurd h (ne_of_gt (pairIndex_lt P hij' hj' hgt))

theorem find?_eq_some_of_unique {α : Type*} (p : α → Bool) (l : List α) (x : α) (hx : x ∈ l)
    (hp : p x = true) (hu : ∀ y ∈ l, p y = true → y = x) : l.find? p = some x := by
  induction l with
  | nil => simp at hx
  | cons y ys ih =>
    by_cases hy : p y = true
    · rw [List.find?_cons_of_pos hy, hu y (by simp) hy]
    · rw [List.find?_cons_of_neg hy]
      have hxy : x ≠ y := fun h => hy (h ▸ hp)
      exact ih (by simpa [hxy] using hx) (fun z hz => hu z (by simp [hz]))

theorem mem_pairs {m i j : ℕ} : (i, j) ∈ pairs m ↔ i < j ∧ j < m := by
  simp only [pairs, List.mem_flatMap, List.mem_range, List.mem_filterMap]
  constructor
  · rintro ⟨a, _, b, hb, h⟩
    split_ifs at h with hab
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨hab, hb⟩
  · rintro ⟨h1, h2⟩
    exact ⟨i, by omega, j, h2, by simp [h1]⟩

theorem find_pair (P : Params) {i j k : ℕ} (hij : i < j) (hj : j < P.n)
    (hk : k = cIdx P i j ∨ k = cIdx P i j + 1) :
    (pairs P.n).find? (fun ij => cIdx P ij.1 ij.2 == k || cIdx P ij.1 ij.2 + 1 == k) = some (i, j) := by
  apply find?_eq_some_of_unique
  · exact mem_pairs.mpr ⟨hij, hj⟩
  · rcases hk with rfl | rfl <;> simp
  · rintro ⟨i', j'⟩ hy hp
    obtain ⟨h1, h2⟩ := mem_pairs.mp hy
    simp only [Bool.or_eq_true, beq_iff_eq] at hp
    have : pairIndex P i' j' = pairIndex P i j := by unfold cIdx at hp hk; omega
    obtain ⟨rfl, rfl⟩ := pairIndex_inj P h1 h2 hij hj this
    rfl

theorem pairOf_c (P : Params) {i j : ℕ} (hij : i < j) (hj : j < P.n) :
    pairOf P (cIdx P i j) = some (i, j, false) := by
  unfold pairOf
  rw [find_pair P hij hj (Or.inl rfl)]
  simp

theorem pairOf_e (P : Params) {i j : ℕ} (hij : i < j) (hj : j < P.n) :
    pairOf P (cIdx P i j + 1) = some (i, j, true) := by
  unfold pairOf
  rw [find_pair P hij hj (Or.inr rfl)]
  simp

omit [FiniteDimensional ℝ V] in
theorem chordX_c (P : Params) (e : V ≃ₗ[ℝ] ℂ) (θ : ℕ → ℝ) {i j : ℕ} (hij : i < j) (hj : j < P.n) :
    chordX P e θ (cIdx P i j) = ‖circlePt e (θ j) - circlePt e (θ i)‖ := by
  have h1 : ¬ cIdx P i j < P.n := by unfold cIdx; omega
  have h2 : cIdx P i j ≠ P.n := by unfold cIdx; omega
  simp only [chordX, h1, h2, ite_false, pairOf_c P hij hj]

omit [FiniteDimensional ℝ V] in
theorem chordX_e (P : Params) (e : V ≃ₗ[ℝ] ℂ) (θ : ℕ → ℝ) {i j : ℕ} (hij : i < j) (hj : j < P.n) :
    chordX P e θ (cIdx P i j + 1) = ‖circlePt e (θ i) + circlePt e (θ j)‖ := by
  have h1 : ¬ cIdx P i j + 1 < P.n := by unfold cIdx; omega
  have h2 : cIdx P i j + 1 ≠ P.n := by unfold cIdx; omega
  simp only [chordX, h1, h2, ite_false, pairOf_e P hij hj]

omit [FiniteDimensional ℝ V] in
theorem chordX_c_sym (P : Params) (e : V ≃ₗ[ℝ] ℂ) (θ : ℕ → ℝ) {i j : ℕ} (hij : i ≠ j) (hi : i < P.n)
    (hj : j < P.n) :
    chordX P e θ (cIdx P (min i j) (max i j)) = ‖circlePt e (θ j) - circlePt e (θ i)‖ := by
  rcases Nat.lt_or_gt_of_ne hij with h | h
  · rw [min_eq_left h.le, max_eq_right h.le, chordX_c P e θ h hj]
  · rw [min_eq_right h.le, max_eq_left h.le, chordX_c P e θ h hi, norm_sub_rev]

omit [FiniteDimensional ℝ V] in
theorem chordX_e_sym (P : Params) (e : V ≃ₗ[ℝ] ℂ) (θ : ℕ → ℝ) {i j : ℕ} (hij : i ≠ j) (hi : i < P.n)
    (hj : j < P.n) :
    chordX P e θ (cIdx P (min i j) (max i j) + 1) = ‖circlePt e (θ i) + circlePt e (θ j)‖ := by
  rcases Nat.lt_or_gt_of_ne hij with h | h
  · rw [min_eq_left h.le, max_eq_right h.le, chordX_e P e θ h hj]
  · rw [min_eq_right h.le, max_eq_left h.le, chordX_e P e θ h hi, add_comm]

end DistEvalAux

theorem dist_eval (P : Params) (e : V ≃ₗ[ℝ] ℂ) (θ : ℕ → ℝ) (hn : 2 ≤ P.n) {a b : ℕ} (ha : a < 2 * P.n)
    (hb : b < 2 * P.n) :
    evalF (dist P a b) (chordX P e θ) = 10000 * ‖pt e θ P.n b - pt e θ P.n a‖ := by
  by_cases hab : a = b
  · subst hab
    simp [dist, DistEvalAux.evalF_zero]
  have hmod : ∀ c, P.n ≤ c → c < 2 * P.n → c % P.n = c - P.n := fun c h1 h2 => by
    rw [Nat.mod_eq_sub_mod h1, Nat.mod_eq_of_lt (by omega)]
  rcases Nat.lt_or_ge a P.n with ha' | ha' <;> rcases Nat.lt_or_ge b P.n with hb' | hb'
  · have hna : decide (P.n ≤ a) = false := by simp; omega
    have hnb : decide (P.n ≤ b) = false := by simp; omega
    simp only [dist, hab, ite_false, Nat.mod_eq_of_lt ha', Nat.mod_eq_of_lt hb', hna, hnb, ite_true,
      DistEvalAux.evalF_var, DistEvalAux.chordX_c_sym P e θ hab ha' hb', pt, ha', hb']
  · have hna : decide (P.n ≤ a) = false := by simp; omega
    have hnb : decide (P.n ≤ b) = true := by simp; omega
    have hnb' : ¬ b < P.n := by omega
    simp only [dist, hab, ite_false, Nat.mod_eq_of_lt ha', hmod b hb' hb, hna, hnb, pt, ha', hnb',
      ite_true]
    by_cases hi : a = b - P.n
    · simp only [hi, Bool.false_eq_true, ↓reduceIte]
      rw [DistEvalAux.evalF_cnst, norm_neg_sub_self _ (norm_circlePt e _)]
      simp only [D]
      push_cast
      ring
    · simp only [hi, ite_false, Bool.false_eq_true, DistEvalAux.evalF_var,
        DistEvalAux.chordX_e_sym P e θ hi ha' (by omega)]
      rw [show -circlePt e (θ (b - P.n)) - circlePt e (θ a) = -(circlePt e (θ a) + circlePt e (θ (b - P.n)))
        by abel, norm_neg]
  · have hna : decide (P.n ≤ a) = true := by simp; omega
    have hnb : decide (P.n ≤ b) = false := by simp; omega
    have hna' : ¬ a < P.n := by omega
    simp only [dist, hab, ite_false, hmod a ha' ha, Nat.mod_eq_of_lt hb', hna, hnb, pt, hna', hb',
      ite_true]
    by_cases hi : a - P.n = b
    · simp only [hi, Bool.true_eq_false, ↓reduceIte]
      rw [DistEvalAux.evalF_cnst, sub_neg_eq_add, ← two_smul ℝ, norm_smul, norm_circlePt]
      simp only [D]
      push_cast
      norm_num
    · simp only [hi, ite_false, Bool.true_eq_false, DistEvalAux.evalF_var,
        DistEvalAux.chordX_e_sym P e θ hi (by omega) hb']
      rw [sub_neg_eq_add, add_comm]
  · have hna : decide (P.n ≤ a) = true := by simp; omega
    have hnb : decide (P.n ≤ b) = true := by simp; omega
    have hna' : ¬ a < P.n := by omega
    have hnb' : ¬ b < P.n := by omega
    have hi : a - P.n ≠ b - P.n := by omega
    simp only [dist, hab, ite_false, hmod a ha' ha, hmod b hb' hb, hna, hnb, pt, hna', hnb', ite_true,
      DistEvalAux.evalF_var, DistEvalAux.chordX_c_sym P e θ hi (by omega) (by omega)]
    rw [neg_sub_neg, norm_sub_rev]

def trueR (e : V ≃ₗ[ℝ] ℂ) (θ : ℕ → ℝ) (n i side : ℕ) : ℕ :=
  if side = 0 then (sideA e (θ i) (fun s => θ (i + s)) n).length
  else (sideA (e.trans conjL) (-θ i) (fun s => 2 * π - θ (i + n - s)) n).length

def trueM (e : V ≃ₗ[ℝ] ℂ) (θ : ℕ → ℝ) (n i side : ℕ) : ℕ :=
  if side = 0 then (sideC e (θ i) (fun s => θ (i + s)) n true).length
  else (sideC (e.trans conjL) (-θ i) (fun s => 2 * π - θ (i + n - s)) n false).length

def sideAof (e : V ≃ₗ[ℝ] ℂ) (θ : ℕ → ℝ) (n i side : ℕ) : List V :=
  if side = 0 then sideA e (θ i) (fun s => θ (i + s)) n
  else sideA (e.trans conjL) (-θ i) (fun s => 2 * π - θ (i + n - s)) n

def sideCof (e : V ≃ₗ[ℝ] ℂ) (θ : ℕ → ℝ) (n i side : ℕ) : List V :=
  if side = 0 then sideC e (θ i) (fun s => θ (i + s)) n true
  else sideC (e.trans conjL) (-θ i) (fun s => 2 * π - θ (i + n - s)) n false

end Chord

end FreezeTag
