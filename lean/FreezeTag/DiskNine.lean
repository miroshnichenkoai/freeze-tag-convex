import FreezeTag.DiskEight

open Real Set

noncomputable section

namespace FreezeTag.Disk

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2400000 in
private theorem eight_blocks : ∀ G : Finset (Fin 8),
    (∃ i ∈ G, i + 3 ∈ G ∨ i + 4 ∈ G) ∨
      ∃ j, j ∉ G ∧ j + 2 ∉ G ∧ j + 4 ∉ G := by
  decide +kernel

private theorem disjoint_short_blocks (d : Fin 8 → ℝ) (hd : ∀ i, 0 ≤ d i) {C : ℝ}
    (ht : ∑ i, d i ≤ C) : ∃ i, d i + d (i + 1) ≤ C / 3 ∧
      (d (i + 3) + d (i + 3 + 1) ≤ C / 3 ∨ d (i + 4) + d (i + 4 + 1) ≤ C / 3) := by
  classical
  let G := Finset.univ.filter (fun i => d i + d (i + 1) ≤ C / 3)
  have good (i : Fin 8) : i ∈ G ↔ d i + d (i + 1) ≤ C / 3 := by simp [G]
  rcases eight_blocks G with ⟨i, hi, h⟩ | ⟨j, h0, h2, h4⟩
  · exact ⟨i, (good _).mp hi, h.imp (good _).mp (good _).mp⟩
  · have total : ∑ t : Fin 8, d (j + t) ≤ C :=
      (Equiv.sum_comp (Equiv.addLeft j) d).le.trans ht
    rw [Fin.sum_univ_eight] at total
    simp only [add_zero] at total
    rw [good] at h0 h2 h4
    have e3 : j + 2 + 1 = j + 3 := (by decide : ∀ x : Fin 8, x + 2 + 1 = x + 3) j
    have e5 : j + 4 + 1 = j + 5 := (by decide : ∀ x : Fin 8, x + 4 + 1 = x + 5) j
    rw [e3] at h2
    rw [e5] at h4
    linarith [hd (j + 6), hd (j + 7)]

theorem four_from_three {a b c extra u v w : V} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hw : ‖w‖ = 1) (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (hc : ‖c‖ ≤ 1) (hx : ‖extra‖ ≤ 1)
    (ea : ‖a‖ • u = a) (eb : ‖b‖ • v = b) (ec : ‖c‖ • w = c) {D : ℝ}
    (hd : ‖v - u‖ + ‖w - v‖ ≤ D) :
    ∃ T : WTree V, (T.points : Multiset V) = ([a, b, c, extra] : List V) ∧
      T.span 0 ≤ max 3 (1 + D) := by
  let tree (x y z : V) := WTree.node x (.node y (.node z .nil .nil) .nil) (.node extra .nil .nil)
  have budget (x y z : V) (h1 : ‖x‖ ≤ 1)
      (hs : ‖x‖ + ‖y - x‖ + ‖z - y‖ ≤ max 3 (1 + D)) :
      (tree x y z).span 0 ≤ max 3 (1 + D) := by
    have hh := norm_sub_le extra x
    have h3 : 3 ≤ max 3 (1 + D) := le_max_left ..
    simp only [tree, WTree.span, sub_zero, max_self, add_zero, max_eq_left (norm_nonneg _)]
    exact add_le_of_le_sub_left (max_le (by linarith) (by linarith))
  rcases le_total ‖a‖ ‖c‖ with h | h
  · have ht := radial_three_walk hu hv hw ⟨norm_nonneg _, ha⟩ ⟨norm_nonneg _, hb⟩
      ⟨norm_nonneg _, hc⟩ h
    rw [ea, eb, ec] at ht
    exact ⟨tree a b c, rfl, budget a b c ha (ht.trans (max_le_max_left _ (by linarith)))⟩
  · have ht := radial_three_walk hw hv hu ⟨norm_nonneg _, hc⟩ ⟨norm_nonneg _, hb⟩
      ⟨norm_nonneg _, ha⟩ h
    rw [ea, eb, ec, norm_sub_rev v w, norm_sub_rev u v] at ht
    refine ⟨tree c b a, ?_, budget c b a hc (ht.trans (max_le_max_left _ (by linarith)))⟩
    change Multiset.cons c (Multiset.cons b (Multiset.cons a {extra})) =
      Multiset.cons a (Multiset.cons b (Multiset.cons c {extra}))
    simp only [← Multiset.singleton_add]
    ac_rfl

theorem two_for_eight [FiniteDimensional ℝ V] (hdim : Module.finrank ℝ V = 2)
    (e : V ≃ₗ[ℝ] ℂ) (pos : Fin 8 → V) (hp : ∀ i, ‖pos i‖ ≤ 1) :
    ∃ L R : WTree V, (L.points : Multiset V) + (R.points : Multiset V) =
      Finset.univ.val.map pos ∧ max (L.span 0) (R.span 0) ≤ 1 + perimeter e / 3 := by
  obtain ⟨τ, u, hu, rep, total⟩ := ordered_chords (by decide : 2 ≤ 8) e pos
  let d (i : Fin 8) := ‖u (i + 1) - u i‖
  obtain ⟨i, h0, hcase⟩ := disjoint_short_blocks d (fun _ => norm_nonneg _) total
  let p (t : Fin 8) := pos (τ (i + t))
  have block (a b : Fin 8) (hs : d (i + a) + d (i + a + 1) ≤ perimeter e / 3) :
      ∃ T : WTree V, (T.points : Multiset V) = ([p a, p (a + 1), p (a + 2), p b] : List V) ∧
        T.span 0 ≤ max 3 (1 + perimeter e / 3) := by
    have e2 : (i + a + 1 + 1) = i + (a + 2) :=
      (by decide : ∀ x y : Fin 8, x + y + 1 + 1 = x + (y + 2)) i a
    apply four_from_three (hu (i + a)) (hu (i + (a + 1))) (hu (i + (a + 2)))
      (hp _) (hp _) (hp _) (hp _) (rep _).symm (rep _).symm (rep _).symm
    simpa only [d, e2, ← add_assoc] using hs
  have applyBlocks (a b : Fin 8) (h : d (i + a) + d (i + a + 1) ≤ perimeter e / 3)
      (all : (([0, 1, 2, b, a, a + 1, a + 2, 7] : List (Fin 8)) : Multiset (Fin 8)) = Finset.univ.val) :
      ∃ L R : WTree V, (L.points : Multiset V) + (R.points : Multiset V) =
        Finset.univ.val.map pos ∧ max (L.span 0) (R.span 0) ≤ 1 + perimeter e / 3 := by
    obtain ⟨L, hL, lt⟩ := block 0 b (by simpa using h0)
    obtain ⟨R, hR, rt⟩ := block a 7 h
    have hper := perimeter_ge_six hdim e
    refine ⟨L, R, ?_, (max_le lt rt).trans (max_le (by linarith) le_rfl)⟩
    rw [hL, hR]
    have hm := congrArg (Multiset.map p) all
    change _ = Finset.univ.val.map p at hm
    have equiv : p = pos ∘ ((Equiv.addLeft i).trans τ) := rfl
    have nod : Finset.univ.val.map p = Finset.univ.val.map pos := by
      rw [equiv, ← Multiset.map_map, Multiset.map_univ_val_equiv]
    exact hm.trans nod
  rcases hcase with h | h
  · exact applyBlocks 3 6 h (by decide +kernel)
  · exact applyBlocks 4 3 h (by decide +kernel)

theorem nine_by_first_radius [FiniteDimensional ℝ V] (hdim : Module.finrank ℝ V = 2)
    (e : V ≃ₗ[ℝ] ℂ) (pos : Fin 9 → V) (hp : ∀ i, ‖pos i‖ ≤ 1) (i : Fin 9) :
    ∃ T : WTree V, (T.points : Multiset V) = Finset.univ.val.map pos ∧
      T.span 0 ≤ 2 * ‖pos i‖ + (1 + perimeter e / 3) :=
  first_then_two _ (two_for_eight hdim e) pos hp i

theorem nine_inner_radius [FiniteDimensional ℝ V] (hdim : Module.finrank ℝ V = 2)
    (pos : Fin 9 → V) (hp : ∀ i, ‖pos i‖ ≤ 1) (hi : ∃ i, ‖pos i‖ ≤ (8 - 5 * √2) / 3) :
    ∃ T : WTree V, (T.points : Multiset V) = Finset.univ.val.map pos ∧
      T.span 0 ≤ 1 + bigLambda V := by
  let e : V ≃ₗ[ℝ] ℂ := LinearEquiv.ofFinrankEq V ℂ (by rw [hdim, Complex.finrank_real_complex])
  obtain ⟨i, hr⟩ := hi
  obtain ⟨T, hm, ht⟩ := nine_by_first_radius hdim e pos hp i
  have hl := two_sqrt_two_le_bigLambda hdim (jamesConst_ge_sqrt_two hdim)
  have hper := perimeter_le_lambda_ratio hdim e
  have hs : (7 / 5 : ℝ) ≤ √2 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have h := mul_nonneg (show 0 ≤ 4 * √2 - 5 by linarith) (sub_nonneg.mpr hl)
  exact ⟨T, hm, by nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]⟩

end FreezeTag.Disk
