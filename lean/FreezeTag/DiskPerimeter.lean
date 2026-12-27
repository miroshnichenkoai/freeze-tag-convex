import FreezeTag.Fact1Proof
import FreezeTag.Golab
import FreezeTag.GaoLau

open Real Set

noncomputable section

namespace FreezeTag.Disk

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

structure DeterminantFrame (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] where
  x : V
  y : V
  f : V →L[ℝ] ℝ
  g : V →L[ℝ] ℝ
  x_unit : ‖x‖ = 1
  y_unit : ‖y‖ = 1
  short_ge : 1 ≤ ‖x - y‖
  long_ge : 1 ≤ ‖x + y‖
  fx : f x = 1
  fy : f y = 0
  gx : g x = 0
  gy : g y = 1
  reconstruct : ∀ p : V, p = f p • x + g p • y
  strips : ∀ p : V, ‖p‖ ≤ 1 → |f p| ≤ 1 ∧ |g p| ≤ 1 ∧
    |f p + g p| ≤ ‖x - y‖ ∧ |f p - g p| ≤ ‖x + y‖

theorem determinant_frame [FiniteDimensional ℝ V] (e : V ≃ₗ[ℝ] ℂ) :
    Nonempty (DeterminantFrame V) := by
  obtain ⟨x, y, hx, hy, hmax⟩ := exists_max_planeCross e
  let D := planeCross (e x) (e y)
  have hD : 0 < D :=
    (planeCross_circlePt_pos e (x := 0) (y := π / 2) (by positivity)
      (by linarith [pi_pos])).trans_le (hmax _ _ (norm_circlePt e 0) (norm_circlePt e (π / 2)))
  have hb (p w : V) (hp : ‖p‖ ≤ 1) : |planeCross (e p) (e w)| ≤ D * ‖w‖ := by
    by_cases h0 : w = 0
    · simp [h0, planeCross]
    have hn : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr h0
    let v := ‖w‖⁻¹ • w
    have hv : ‖v‖ = 1 := by dsimp [v]; rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn]
    have hh := abs_planeCross_le_left e (fun z hz => hmax z v hz hv) hp
    have he : ‖w‖ • v = w := by simp [v, smul_smul, hn]
    conv_lhs => rw [← he, map_smul, planeCross_smul_right, abs_mul, abs_of_nonneg (norm_nonneg w)]
    nlinarith [mul_le_mul_of_nonneg_left hh (norm_nonneg w)]
  have hs := hb x (x - y) hx.le
  have hp := hb x (x + y) hx.le
  rw [map_sub, planeCross_sub_right, planeCross_self, zero_sub, abs_neg, abs_of_pos hD] at hs
  rw [map_add, planeCross_add_right, planeCross_self, zero_add, abs_of_pos hD] at hp
  obtain ⟨f, hf⟩ := exists_clm_planeCross e (-1 / D) (e y)
  obtain ⟨g, hg⟩ := exists_clm_planeCross e (1 / D) (e x)
  have fval (p : V) : f p = planeCross (e p) (e y) / D := by
    rw [hf, planeCross_swap (e p) (e y)]; ring
  have gval (p : V) : g p = planeCross (e x) (e p) / D := by rw [hg]; ring
  refine ⟨⟨x, y, f, g, hx, hy, le_of_mul_le_mul_left (a := D) (by linarith) hD,
    le_of_mul_le_mul_left (a := D) (by linarith) hD, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · rw [fval]; exact div_self hD.ne'
  · simp [fval, planeCross_self]
  · simp [gval, planeCross_self]
  · rw [gval]; exact div_self hD.ne'
  · intro p; rw [fval, gval]; exact eq_combo_planeCross e hD p
  intro p h
  rw [fval, gval, abs_div, abs_div, abs_of_pos hD]
  refine ⟨(div_le_one hD).mpr ?_, (div_le_one hD).mpr ?_, ?_, ?_⟩
  · simpa [hy] using hb p y h
  · rw [planeCross_swap (e p) (e x), abs_neg]
    simpa [hx] using hb p x h
  · rw [← add_div, abs_div, abs_of_pos hD, div_le_iff₀ hD]
    have h' := hb p (y - x) h
    rw [map_sub, planeCross_sub_right, norm_sub_rev y x] at h'
    rw [planeCross_swap (e p) (e x), ← sub_eq_add_neg, mul_comm]
    exact h'
  · rw [← sub_div, abs_div, abs_of_pos hD, div_le_iff₀ hD]
    have h' := hb p (y + x) h
    rw [map_add, planeCross_add_right, add_comm y x] at h'
    rw [planeCross_swap (e p) (e x), sub_neg_eq_add, mul_comm]
    exact h'

theorem perimeter_le_lambda_quadratic [FiniteDimensional ℝ V] (hdim : Module.finrank ℝ V = 2)
    (e : V ≃ₗ[ℝ] ℂ) : perimeter e ≤ 8 - (4 - bigLambda V)^2 := by
  obtain ⟨F⟩ := determinant_frame e
  let m := ‖F.x - F.y‖
  let M := ‖F.x + F.y‖
  have h1 : 1 ≤ m := F.short_ge
  have h2 : 1 ≤ M := F.long_ge
  have hm : m ≤ 2 := by dsimp [m]; linarith [norm_sub_le F.x F.y, F.x_unit, F.y_unit]
  have hM : M ≤ 2 := by dsimp [M]; linarith [norm_add_le F.x F.y, F.x_unit, F.y_unit]
  have hmM : 2 < m + M := by
    by_contra! h
    have hu : ‖F.x + F.y‖ ≤ 1 := by change M ≤ 1; linarith
    have hh := (F.strips _ hu).2.2.1
    rw [map_add, map_add, F.fx, F.fy, F.gx, F.gy] at hh
    change |_ + _| ≤ m at hh
    norm_num at hh; linarith
  let q (i : Fin 8) := Octagon.octA m M i • F.x + Octagon.octB m M i • F.y
  have qa (i : Fin 8) : F.f (q i) = Octagon.octA m M i := by simp [q, F.fx, F.fy]
  have qb (i : Fin 8) : F.g (q i) = Octagon.octB m M i := by simp [q, F.gx, F.gy]
  have ext' (u v : V) (hf : F.f u = F.f v) (hg : F.g u = F.g v) : u = v := by
    calc u = F.f u • F.x + F.g u • F.y := F.reconstruct u
      _ = F.f v • F.x + F.g v • F.y := by rw [hf, hg]
      _ = v := (F.reconstruct v).symm
  have hball := Octagon.octagon_hull F.f F.g ext' (by linarith : 0 < m) hm (by linarith : 0 < M) hM
    hmM q qa qb (fun p h => (F.strips p h).1) (fun p h => (F.strips p h).2.1)
    (fun p h => (le_abs_self _).trans (F.strips p h).2.2.1)
    (fun p h => (le_abs_self _).trans (F.strips p h).2.2.2)
  have supp := Octagon.octagon_supports F.f F.g (by linarith : 0 < m) hm (by linarith : 0 < M)
    hM hmM q qa qb
  have per := fact1_of_finrank hdim e 7 q hball supp
  have edge := Octagon.octagon_edges F.f F.g ext' hm hM hmM q qa qb F.fx F.gx F.fy F.gy
    (w11 := F.x + F.y) (w1m := F.x - F.y)
    (by simp [F.fx, F.fy]) (by simp [F.gx, F.gy]) (by simp [F.fx, F.fy]) (by simp [F.gx, F.gy])
  rw [edge, F.x_unit, F.y_unit] at per
  change _ ≤ 2 * ((m + M - 2) * 1 + (m + M - 2) * 1 + (2 - m) * m + (2 - M) * M) at per
  have sum : m + M ≤ bigLambda V := by simpa [m, M, add_comm] using le_bigLambda F.x_unit.le F.y_unit.le
  have h4 := bigLambda_le_four (V := V)
  nlinarith [sq_nonneg (m - M),
    mul_nonneg (sub_nonneg.mpr sum) (show 0 ≤ (4 - bigLambda V) + (4 - (m + M)) by linarith)]

theorem perimeter_le_lambda_ratio [FiniteDimensional ℝ V] (hdim : Module.finrank ℝ V = 2)
    (e : V ≃ₗ[ℝ] ℂ) : perimeter e ≤ (8 - 4 * √2) * bigLambda V := by
  have h := perimeter_le_lambda_quadratic hdim e
  nlinarith [sq_nonneg (bigLambda V - 2 * √2), Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

theorem close_gap_lower [FiniteDimensional ℝ V] (hdim : Module.finrank ℝ V = 2)
    (e : V ≃ₗ[ℝ] ℂ) :
    (bigLambda V - 2)^2 / 2 ≤ 2 * bigLambda V - perimeter e / 2 - 2 := by
  nlinarith [perimeter_le_lambda_quadratic hdim e]

theorem perimeter_excess_le [FiniteDimensional ℝ V] (hdim : Module.finrank ℝ V = 2)
    (e : V ≃ₗ[ℝ] ℂ) : perimeter e / 2 - bigLambda V ≤ (1 - (bigLambda V - 3)^2) / 2 := by
  nlinarith [perimeter_le_lambda_quadratic hdim e]

theorem perimeter_fifth_gap [FiniteDimensional ℝ V] (hdim : Module.finrank ℝ V = 2)
    (e : V ≃ₗ[ℝ] ℂ) : 3 / 2 + perimeter e / 5 ≤ bigLambda V := by
  have h := two_sqrt_two_le_bigLambda hdim (jamesConst_ge_sqrt_two hdim)
  have hs : (707 / 500 : ℝ) ≤ √2 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]
    norm_num
  have hl : 707 / 250 ≤ bigLambda V := by linarith
  nlinarith [perimeter_le_lambda_quadratic hdim e,
    mul_nonneg (sub_nonneg.mpr hl) (show 0 ≤ bigLambda V + 707 / 250 - 3 by linarith)]

end FreezeTag.Disk
