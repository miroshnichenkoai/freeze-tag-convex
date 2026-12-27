import FreezeTag.Defs

open Set

noncomputable section

namespace FreezeTag.Disk

def splitCost : ℝ := 89 / 55

private theorem split_interval {a b q r : ℝ} (hq : q ∈ Icc a b) (hr : r ∈ Icc 0 1) :
    ∃ m ∈ Icc a b,
      (∀ s ∈ Icc a m, r * |s - q| + splitCost * (m - a) ≤ splitCost / 2 * (1 + r) * (b - a)) ∧
      (∀ s ∈ Icc m b, r * |s - q| + splitCost * (b - m) ≤ splitCost / 2 * (1 + r) * (b - a)) := by
  let w := b - a
  let t := (1 - r) / 2 + r / splitCost
  have hw : 0 ≤ w := sub_nonneg.mpr (hq.1.trans hq.2)
  have ht : 1 / 2 ≤ t ∧ t ≤ 1 := by dsimp [t, splitCost]; constructor <;> linarith [hr.1, hr.2]
  have hw0 : 0 ≤ t * w := mul_nonneg (by linarith [ht.1]) hw
  have hw1 : t * w ≤ w := by simpa using mul_le_mul_of_nonneg_right ht.2 hw
  have hw2 : w / 2 ≤ t * w := by linarith [mul_le_mul_of_nonneg_right ht.1 hw]
  have near (s : ℝ) (h : |s - q| ≤ t * w) :
      r * |s - q| + splitCost * (t * w) ≤ splitCost / 2 * (1 + r) * w := by
    have hc : (r + splitCost) * t ≤ splitCost / 2 * (1 + r) := by
      dsimp [t, splitCost]
      nlinarith [mul_nonneg hr.1 (sub_nonneg.mpr hr.2), hr.1]
    nlinarith [mul_le_mul_of_nonneg_right hc hw, mul_le_mul_of_nonneg_left h hr.1]
  have far (s : ℝ) (h : |s - q| ≤ w) :
      r * |s - q| + splitCost * (w - t * w) ≤ splitCost / 2 * (1 + r) * w := by
    have he : r * w + splitCost * (w - t * w) = splitCost / 2 * (1 + r) * w := by dsimp [splitCost, t]; ring
    linarith [mul_le_mul_of_nonneg_left h hr.1]
  have ha := hq.1
  have hb := hq.2
  rcases le_total q ((a + b) / 2) with hq' | hq'
  · refine ⟨a + t * w, ⟨by linarith, by dsimp [w] at *; linarith⟩, ?_, ?_⟩
    · intro s hs
      have hh := near s (by rw [abs_le]; dsimp [w] at *; constructor <;> linarith [hs.1, hs.2])
      linarith
    · intro s hs
      have hh := far s (by rw [abs_le]; dsimp [w] at *; constructor <;> linarith [hs.1, hs.2])
      change _ ≤ splitCost / 2 * (1 + r) * w
      rw [show b - (a + t * w) = w - t * w by dsimp [w]; ring]
      exact hh
  · refine ⟨b - t * w, ⟨by dsimp [w] at *; linarith, by linarith⟩, ?_, ?_⟩
    · intro s hs
      have hh := far s (by rw [abs_le]; dsimp [w] at *; constructor <;> linarith [hs.1, hs.2])
      rw [show b - t * w - a = w - t * w by dsimp [w]; ring]
      exact hh
    · intro s hs
      have hh := near s (by rw [abs_le]; dsimp [w] at *; constructor <;> linarith [hs.1, hs.2])
      rw [show b - (b - t * w) = t * w by ring]; exact hh

def finishSpan {V : Type*} [NormedAddCommGroup V] (finish : V → ℝ) : WTree V → V → ℝ
  | .nil, x => finish x
  | .node p L R, x => ‖p - x‖ + max (finishSpan finish L p) (finishSpan finish R p)

@[simp] theorem finishSpan_zero {V : Type*} [NormedAddCommGroup V] (T : WTree V) (x : V) :
    finishSpan (fun _ => 0) T x = T.span x := by
  induction T generalizing x with
  | nil => rfl
  | node p L R l r => simp only [finishSpan, WTree.span, l, r]

theorem weighted_interval_finish {V ι : Type*} [NormedAddCommGroup V] (pos : ι → V)
    (height s weight : ι → ℝ) (H : ℝ) (finish : V → ℝ) (P : Finset ι) (a b : ℝ) (hne : P.Nonempty)
    (hP : ∀ i ∈ P, height i ≤ H ∧ s i ∈ Icc a b ∧ weight i ∈ Icc 0 1)
    (terminal : ∀ i ∈ P, finish (pos i) ≤ H - height i)
    (edge : ∀ i ∈ P, ∀ j ∈ P, height i ≤ height j →
      ‖pos j - pos i‖ ≤ height j - height i + weight i * |s j - s i|) :
    ∃ q ∈ P, (∀ j ∈ P, height q ≤ height j) ∧ ∃ T : WTree V,
      (T.points : Multiset V) = P.val.map pos ∧
      ∀ x, finishSpan finish T x ≤ ‖pos q - x‖ + (H - height q) + splitCost / 2 * (1 + weight q) * (b - a) := by
  classical
  induction P using Finset.strongInduction generalizing a b with
  | H P ih =>
    obtain ⟨q, hq, hmin⟩ := Finset.exists_min_image P height hne
    obtain ⟨hqH, hqs, hqw⟩ := hP q hq
    obtain ⟨m, hm, hleft, hright⟩ := split_interval hqs hqw
    let rest := P.erase q
    let A := rest.filter (fun i => s i ≤ m)
    let B := rest.filter (fun i => ¬s i ≤ m)
    let cost := splitCost / 2 * (1 + weight q) * (b - a)
    have hcost : 0 ≤ cost := by
      dsimp [cost, splitCost]
      exact mul_nonneg (mul_nonneg (by norm_num) (by linarith [hqw.1]))
        (sub_nonneg.mpr (hqs.1.trans hqs.2))
    have branch (S : Finset ι) (hh : S ⊆ rest) (l u : ℝ) (hs : ∀ j ∈ S, s j ∈ Icc l u)
        (htar : ∀ j ∈ S, weight q*|s j - s q| + splitCost * (u - l) ≤ cost) :
        ∃ T : WTree V, (T.points : Multiset V) = S.val.map pos ∧ finishSpan finish T (pos q) ≤ H - height q + cost := by
      rcases S.eq_empty_or_nonempty with rfl | hS
      · exact ⟨.nil, rfl, by simp only [finishSpan]; linarith [terminal q hq]⟩
      have hsub := Finset.ssubset_of_subset_of_ssubset hh (Finset.erase_ssubset hq)
      have inc := hsub.subset
      obtain ⟨z, hz, _, T, hT, ht⟩ := ih S hsub l u hS
        (fun i hi => ⟨(hP _ (inc hi)).1, hs i hi, (hP _ (inc hi)).2.2⟩)
        (fun i hi => terminal i (inc hi))
        (fun i hi j hj => edge i (inc hi) j (inc hj))
      have hc : splitCost / 2 * (1 + weight z) ≤ splitCost := by
        dsimp [splitCost]; linarith [(hP _ (inc hz)).2.2.2]
      have hwidth := mul_le_mul_of_nonneg_right hc (sub_nonneg.mpr ((hs z hz).1.trans (hs z hz).2))
      exact ⟨T, hT, by linarith [ht (pos q), edge q hq z (inc hz) (hmin _ (inc hz)), htar z hz]⟩
    have left (i : ι) (hi : i ∈ A) : s i ∈ Icc a m :=
      ⟨(hP _ (Finset.mem_of_mem_erase (Finset.mem_filter.mp hi).1)).2.1.1, (Finset.mem_filter.mp hi).2⟩
    have right (i : ι) (hi : i ∈ B) : s i ∈ Icc m b :=
      ⟨(lt_of_not_ge (Finset.mem_filter.mp hi).2).le,
        (hP _ (Finset.mem_of_mem_erase (Finset.mem_filter.mp hi).1)).2.1.2⟩
    obtain ⟨L, hL, htL⟩ := branch A (Finset.filter_subset ..) a m left (fun i hi => hleft _ (left i hi))
    obtain ⟨U, hU, htU⟩ := branch B (Finset.filter_subset ..) m b right (fun i hi => hright _ (right i hi))
    refine ⟨q, hq, hmin, .node (pos q) L U, ?_, fun x => ?_⟩
    · change Multiset.cons (pos q) ((L.points : Multiset V) + (U.points : Multiset V)) = _
      rw [hL, hU, ← Multiset.map_add, show A.val + B.val = rest.val from Multiset.filter_add_not _ _,
        ← Multiset.map_cons]
      exact congrArg (Multiset.map pos) (Multiset.cons_erase hq)
    · simp only [finishSpan]
      change _ ≤ ‖pos q - x‖ + (H - height q) + cost
      linarith [max_le htL htU]

theorem weighted_interval_tree {V ι : Type*} [NormedAddCommGroup V] (pos : ι → V)
    (height s weight : ι → ℝ) (H : ℝ) (P : Finset ι) (a b : ℝ) (hne : P.Nonempty)
    (hP : ∀ i ∈ P, height i ≤ H ∧ s i ∈ Icc a b ∧ weight i ∈ Icc 0 1)
    (edge : ∀ i ∈ P, ∀ j ∈ P, height i ≤ height j →
      ‖pos j - pos i‖ ≤ height j - height i + weight i * |s j - s i|) :
    ∃ q ∈ P, (∀ j ∈ P, height q ≤ height j) ∧ ∃ T : WTree V,
      (T.points : Multiset V) = P.val.map pos ∧
      ∀ x, T.span x ≤ ‖pos q - x‖ + (H - height q) + splitCost / 2 * (1 + weight q) * (b - a) := by
  simpa only [finishSpan_zero] using weighted_interval_finish pos height s weight H (fun _ => 0)
    P a b hne hP (fun i hi => sub_nonneg.mpr (hP i hi).1) edge

end FreezeTag.Disk
