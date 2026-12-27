import FreezeTag.Circle

open Real Set

noncomputable section

namespace FreezeTag.Disk

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

private theorem weighted_norm (x y : V) {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) :
    ‖r • x + s • y‖ ≤ r * ‖x‖ + s * ‖y‖ := by
  simpa only [norm_smul, Real.norm_of_nonneg hr, Real.norm_of_nonneg hs] using
    norm_add_le (r • x) (s • y)

private theorem norm_le_on_segment {x y : V} {D t : ℝ} (ht : t ∈ Icc 0 1)
    (hx : ‖x‖ ≤ D) (hy : ‖y‖ ≤ D) : ‖(1 - t) • x + t • y‖ ≤ D := by
  have h := weighted_norm x y (sub_nonneg.mpr ht.2) ht.1
  nlinarith [mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr hx),
    mul_nonneg ht.1 (sub_nonneg.mpr hy)]

theorem diameter_tie [FiniteDimensional ℝ V] (A U : V) (hA : ‖A‖ = 1) (hU : ‖U‖ = 1) :
    ‖U - A‖ + ‖U + (‖U - A‖ - 1) • A‖ ≤ bigLambda V := by
  let d := ‖U - A‖
  let Z := U + (d - 1) • A
  let b := ‖Z‖
  have hΛ := le_bigLambda hU.le hA.le
  have h2 : (2 : ℝ) ≤ bigLambda V := by
    have := le_bigLambda hA.le hA.le
    rw [← two_smul ℝ A, norm_smul, hA] at this
    norm_num at this
    exact this
  have hd0 : 0 ≤ d := norm_nonneg _
  have hd2 : d ≤ 2 := by dsimp [d]; linarith [norm_sub_le U A]
  change d + b ≤ _
  rcases le_or_gt d 1 with hd | hd
  · have hb := norm_add_le U ((d - 1) • A)
    rw [norm_smul, Real.norm_of_nonpos (by linarith), hA, hU] at hb
    change d + ‖U + (d - 1) • A‖ ≤ _
    linarith
  have hz : Z = (2 - d) • U + (d - 1) • (U + A) := by dsimp [Z]; module
  by_cases hc : 1 ≤ ‖U + A‖
  · have hb := norm_le_on_segment (t := d - 1) (by constructor <;> linarith)
      (hU.le.trans hc) (le_refl ‖U + A‖)
    rw [show 1 - (d - 1) = 2 - d by ring, ← hz] at hb
    exact (add_le_add_right hb d).trans (by simpa [add_comm, d] using hΛ)
  have hb1 : b ≤ 1 := by
    have h := norm_le_on_segment (t := d - 1) (by constructor <;> linarith)
      hU.le (le_of_not_ge hc)
    rwa [show 1 - (d - 1) = 2 - d by ring, ← hz] at h
  by_cases h0 : b = 0
  · rw [h0, add_zero]; exact hd2.trans h2
  have hb : 0 < b := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
  let W := b⁻¹ • Z
  have hW : ‖W‖ = 1 := by
    dsimp [W]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hb.le)]
    exact inv_mul_cancel₀ h0
  have hZ : b • W = Z := by simp [W, smul_smul, h0]
  have hw : d - 1 ≤ ‖W - U‖ := by
    have he : (d - b) • A = b • (W - U) + (1 - b) • (A - U) := by
      rw [smul_sub, hZ]; dsimp [Z]; module
    have h := weighted_norm (W - U) (A - U) hb.le (sub_nonneg.mpr hb1)
    rw [← he, norm_smul, Real.norm_of_nonneg (by linarith), hA, norm_sub_rev A U] at h
    change (d - b) * 1 ≤ b * ‖W - U‖ + (1 - b) * d at h
    exact le_of_mul_le_mul_left (a := b) (by linarith : b * (d - 1) ≤ b * ‖W - U‖) hb
  have he : (b + (2 - d)) • W = (d - 1) • (U + A) + (2 - d) • (U + W) := by
    rw [add_smul, hZ]; dsimp [Z]; module
  have h := weighted_norm (U + A) (U + W) (by linarith : 0 ≤ d - 1) (by linarith : 0 ≤ 2 - d)
  rw [← he, norm_smul, Real.norm_of_nonneg (by linarith), hW] at h
  have hΛ' := le_bigLambda hU.le hW.le
  rw [norm_sub_rev U W] at hΛ'
  change ‖U + A‖ + d ≤ _ at hΛ
  nlinarith [mul_nonneg (sub_nonneg.mpr hd.le) (sub_nonneg.mpr hΛ),
    mul_nonneg (sub_nonneg.mpr hd2) (sub_nonneg.mpr hΛ'),
    mul_nonneg (sub_nonneg.mpr hd2) (sub_nonneg.mpr hw)]

private theorem ray_cost (x y : V) (hy : ‖y‖ = 1) {r R M : ℝ} (hr : r ≤ R)
    (htie : ‖x‖ + ‖‖x‖ • y - x‖ ≤ M) (hend : ‖x‖ + ‖R • y - x‖ ≤ M) :
    min ‖x‖ r + ‖r • y - x‖ ≤ M := by
  rcases le_or_gt r ‖x‖ with h | h
  · have he : r • y - x = (‖x‖ • y - x) + (r - ‖x‖) • y := by module
    have hh := norm_add_le (‖x‖ • y - x) ((r - ‖x‖) • y)
    rw [← he, norm_smul, Real.norm_of_nonpos (by linarith), hy] at hh
    rw [min_eq_right h]; linarith
  · let t := (r - ‖x‖) / (R - ‖x‖)
    have hR : 0 < R - ‖x‖ := by linarith
    have ht : t ∈ Icc 0 1 := ⟨div_nonneg (by linarith) hR.le,
      (div_le_one hR).mpr (by linarith)⟩
    have he : (1 - t) • (‖x‖ • y - x) + t • (R • y - x) = r • y - x := by
      have hh : t * (R - ‖x‖) = r - ‖x‖ := div_mul_cancel₀ _ hR.ne'
      linear_combination (norm := module) hh • y
    have hh := norm_le_on_segment ht (by linarith : ‖‖x‖ • y - x‖ ≤ M - ‖x‖)
      (by linarith : ‖R • y - x‖ ≤ M - ‖x‖)
    rw [he] at hh
    rw [min_eq_left h.le]; linarith

private theorem wedge_pair [FiniteDimensional ℝ V] (A U W : V) (hA : ‖A‖ = 1) (hU : ‖U‖ = 1)
    {t : ℝ} (ht : t ∈ Icc 0 1) {k l : ℝ} (hk : 0 ≤ k) (hl : 0 ≤ l)
    (hcone : W - A = k • (U - A) + l • (-A))
    (hend : ‖U - A‖ + ‖W - U‖ ≤ bigLambda V) :
    min ‖U - A‖ ‖t • (W - A)‖ + ‖A + t • (W - A) - U‖ ≤ bigLambda V := by
  let d := ‖U - A‖
  let R := ‖W - A‖
  by_cases hR : R = 0
  · have he : W = A := sub_eq_zero.mp (norm_eq_zero.mp hR)
    subst W; simp at *; linarith [norm_nonneg (U - A)]
  by_cases hd : d = 0
  · have he : U = A := sub_eq_zero.mp (norm_eq_zero.mp hd)
    subst U
    simp only [sub_self, norm_zero, add_sub_cancel_left, zero_add,
      norm_smul, Real.norm_of_nonneg ht.1] at hend ⊢
    rw [min_eq_left (mul_nonneg ht.1 (norm_nonneg _)), zero_add]
    simpa using (mul_le_mul_of_nonneg_right ht.2 (norm_nonneg (W - A))).trans (by simpa using hend)
  let X := d⁻¹ • (U - A)
  let Y := R⁻¹ • (W - A)
  have hX : ‖X‖ = 1 := by
    dsimp [X]; rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    exact inv_mul_cancel₀ hd
  have hY : ‖Y‖ = 1 := by
    dsimp [Y]; rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    exact inv_mul_cancel₀ hR
  have hx : d • X = U - A := by simp [X, smul_smul, hd]
  have hy : R • Y = W - A := by simp [Y, smul_smul, hR]
  have hi : Y = (R⁻¹ * k * d) • X + (R⁻¹ * l) • (-A) := by
    calc Y = R⁻¹ • (k • (d • X) + l • (-A)) := by rw [hx, ← hcone]
      _ = _ := by module
  have hmon := norm_sub_le_of_combo hX (by simpa using hA : ‖-A‖ = 1) hY
    (by dsimp [R,d]; positivity) (by dsimp [R]; positivity) hi
  have tie := diameter_tie A U hA hU
  have hbound : d + ‖d • Y - (U - A)‖ ≤ bigLambda V := by
    have he : d • (-A - X) = -(U + (d - 1) • A) := by rw [smul_sub, hx]; module
    have hm := mul_le_mul_of_nonneg_left hmon (norm_nonneg (U - A))
    rw [← Real.norm_of_nonneg (norm_nonneg (U - A)), ← norm_smul, ← norm_smul] at hm
    change ‖d • (Y - X)‖ ≤ ‖d • (-A - X)‖ at hm
    rw [he, norm_neg, smul_sub, hx] at hm
    linarith
  have he : R • Y - (U - A) = W - U := by rw [hy]; abel
  have hh := ray_cost (U - A) Y hY (r := t * R) (R := R)
    (by simpa using mul_le_mul_of_nonneg_right ht.2 (norm_nonneg (W - A)))
    hbound (by rwa [he])
  have heq : (t * R) • Y - (U - A) = A + t • (W - A) - U := by rw [← smul_smul, hy]; abel
  rwa [heq, ← show ‖t • (W - A)‖ = t * R by rw [norm_smul, Real.norm_of_nonneg ht.1]] at hh

private theorem boundary_near [FiniteDimensional ℝ V] (A U C : V)
    (hA : ‖A‖ = 1) (hU : ‖U‖ = 1) (hC : ‖C‖ = 1)
    (hmon : ‖C - U‖ ≤ ‖U + A‖) {k l : ℝ} (hk : 0 ≤ k) (hl : 0 ≤ l)
    (hcone : C = k • U + l • (-A)) {t : ℝ} (ht : t ∈ Icc 0 1) :
    min ‖U - A‖ ‖t • C - A‖ + ‖t • C - U‖ ≤ bigLambda V := by
  let v := 2 * t / (1 + t)
  let c := (1 + t) / 2
  have hp : 0 < 1 + t := by linarith [ht.1]
  have hv : v ∈ Icc 0 1 := ⟨div_nonneg (by linarith [ht.1]) hp.le,
    (div_le_one hp).mpr (by linarith [ht.2])⟩
  have hc : c ∈ Icc 0 1 := by dsimp [c]; constructor <;> linarith [ht.1, ht.2]
  have hcv : c * v = t := by dsimp [c,v]; field_simp
  have hc2 : c + c = 1 + t := by dsimp [c]; ring
  let W := (1 - v) • (-A) + v • C
  have hw : A + c • (W - A) = t • C := by
    dsimp [W]
    linear_combination (norm := module) hcv • C + (hcv - hc2) • A
  have hkl : k ≤ 1 + l := by
    have he : k • U = C + l • A := by rw [hcone]; simp
    have hh := norm_add_le C (l • A)
    rw [← he, norm_smul, norm_smul, Real.norm_of_nonneg hk,
      Real.norm_of_nonneg hl, hA, hU, hC] at hh
    linarith
  have hco : W - A = (v * k) • (U - A) + (2 - v + v * l - v * k) • (-A) := by
    dsimp [W]; rw [hcone]; module
  have hch : ‖W - U‖ ≤ ‖U + A‖ := by
    have he : W - U = (1 - v) • (-A - U) + v • (C - U) := by dsimp [W]; module
    rw [he]
    apply norm_le_on_segment hv _ hmon
    rw [show -A - U = -(U + A) by abel, norm_neg]
  have he := wedge_pair A U W hA hU hc (mul_nonneg hv.1 hk)
    (by nlinarith [mul_nonneg hv.1 (sub_nonneg.mpr hkl), hv.2]) hco
    (by linarith [le_bigLambda hU.le hA.le])
  have hd : c • (W - A) = t • C - A := eq_sub_of_add_eq' hw
  rwa [hw, hd] at he

private theorem scaled_edge (u z : V) {r : ℝ} (hr : r ∈ Icc 0 1) :
    ‖r • u - z‖ ≤ (1 - r) * ‖z‖ + r * ‖u - z‖ := by
  have he : r • u - z = (1 - r) • (-z) + r • (u - z) := by module
  rw [he]
  simpa only [norm_neg] using weighted_norm (-z) (u - z) (sub_nonneg.mpr hr.2) hr.1

private theorem scale_pair (A P Q : V) {M c : ℝ} (hc : c ∈ Icc 0 1) (hA : ‖A‖ ≤ M)
    (h : min ‖P - A‖ ‖Q - A‖ + ‖Q - P‖ ≤ M) :
    min ‖c • P - A‖ ‖c • Q - A‖ + ‖c • Q - c • P‖ ≤ M := by
  rw [← smul_sub, norm_smul, Real.norm_of_nonneg hc.1]
  rcases le_total ‖P - A‖ ‖Q - A‖ with hp | hq
  · rw [min_eq_left hp] at h
    nlinarith [scaled_edge P A hc, min_le_left ‖c • P - A‖ ‖c • Q - A‖,
      mul_nonneg (sub_nonneg.mpr hc.2) (sub_nonneg.mpr hA),
      mul_nonneg hc.1 (sub_nonneg.mpr h)]
  · rw [min_eq_right hq] at h
    nlinarith [scaled_edge Q A hc, min_le_right ‖c • P - A‖ ‖c • Q - A‖,
      mul_nonneg (sub_nonneg.mpr hc.2) (sub_nonneg.mpr hA),
      mul_nonneg hc.1 (sub_nonneg.mpr h)]

theorem half_pair [FiniteDimensional ℝ V] (e : V ≃ₗ[ℝ] ℂ)
    {a b c r t : ℝ} (hab : a ≤ b) (hbc : b ≤ c) (hca : c ≤ a + π)
    (hr : r ∈ Icc 0 1) (ht : t ∈ Icc 0 1) :
    min ‖r • circlePt e b - circlePt e a‖ ‖t • circlePt e c - circlePt e a‖ +
      ‖t • circlePt e c - r • circlePt e b‖ ≤ bigLambda V := by
  let A := circlePt e a
  let U := circlePt e b
  let C := circlePt e c
  have hA : ‖A‖ = 1 := norm_circlePt ..
  have hU : ‖U‖ = 1 := norm_circlePt ..
  have hC : ‖C‖ = 1 := norm_circlePt ..
  have h2 : (2 : ℝ) ≤ bigLambda V := by
    have hh := le_bigLambda hA.le hA.le
    rw [← two_smul ℝ A, norm_smul, hA] at hh
    norm_num at hh
    exact hh
  have hstart : ‖A‖ ≤ bigLambda V := by linarith
  have hmon : ‖C - U‖ ≤ ‖U + A‖ := by
    have hm := norm_sub_mono e (a := b) (s := c) (t := a + π) hbc hca (by linarith)
    rwa [circlePt_add_pi, show -circlePt e a - circlePt e b =
      -(circlePt e b + circlePt e a) by abel, norm_neg] at hm
  have far (s : ℝ) (hs : s ∈ Icc 0 1) :
      min ‖s • U - A‖ ‖C - A‖ + ‖C - s • U‖ ≤ bigLambda V := by
    have hh := scaled_edge U C hs
    rw [norm_sub_rev (s • U) C, norm_sub_rev U C] at hh
    have hb : ‖U - A‖ + ‖C - U‖ ≤ bigLambda V := by linarith [le_bigLambda hU.le hA.le]
    have he := scaled_edge U A hs
    rw [hC] at hh
    rw [hA] at he
    nlinarith [min_le_left ‖s • U - A‖ ‖C - A‖,
      mul_nonneg hs.1 (sub_nonneg.mpr hb),
      mul_nonneg (sub_nonneg.mpr hs.2) (sub_nonneg.mpr h2)]
  have near (s : ℝ) (hs : s ∈ Icc 0 1) :
      min ‖U - A‖ ‖s • C - A‖ + ‖s • C - U‖ ≤ bigLambda V := by
    rcases eq_or_lt_of_le hab with hh | hh
    · have he : U = A := congrArg (circlePt e) hh.symm
      rw [he, sub_self, norm_zero, min_eq_left (norm_nonneg _), zero_add]
      have h := norm_sub_le (s • C) A
      rw [norm_smul, Real.norm_of_nonneg hs.1, hC, hA] at h
      linarith [hs.2]
    · obtain ⟨k, l, hk, hl, hcl⟩ := circlePt_cone e hbc hca (by linarith)
      rw [circlePt_add_pi] at hcl
      exact boundary_near A U C hA hU hC hmon hk hl hcl hs
  change min ‖r • U - A‖ ‖t • C - A‖ + ‖t • C - r • U‖ ≤ _
  rcases le_or_gt r t with hrt | hrt
  · by_cases h0 : t = 0
    · have hr0 : r = 0 := by linarith [hr.1]
      simpa [h0, hr0, hA] using (show (1 : ℝ) ≤ bigLambda V by linarith)
    have htp : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm h0)
    have hrat : r / t ∈ Icc 0 1 := ⟨div_nonneg hr.1 ht.1, (div_le_one htp).mpr hrt⟩
    simpa [smul_smul, mul_div_cancel₀ _ h0] using scale_pair A ((r / t) • U) C ht hstart
      (far _ hrat)
  · have hrp : 0 < r := ht.1.trans_lt hrt
    have hrat : t / r ∈ Icc 0 1 := ⟨div_nonneg ht.1 hr.1, (div_le_one hrp).mpr hrt.le⟩
    simpa [smul_smul, mul_div_cancel₀ _ hrp.ne'] using scale_pair A U ((t / r) • C) hr hstart
      (near _ hrat)

end FreezeTag.Disk
