import FreezeTag.DiskHalf
import FreezeTag.DiskPerimeter

open Real Set

noncomputable section

namespace FreezeTag.Disk

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem ordered_chords {n : ℕ} [NeZero n] [FiniteDimensional ℝ V] (hn : 2 ≤ n)
    (e : V ≃ₗ[ℝ] ℂ) (pos : Fin n → V) :
    ∃ (τ : Equiv.Perm (Fin n)) (u : Fin n → V), (∀ i, ‖u i‖ = 1) ∧
      (∀ i, pos (τ i) = ‖pos (τ i)‖ • u i) ∧
      ∑ i, ‖u (i + 1) - u i‖ ≤ perimeter e := by
  obtain ⟨θ, τ, mono, period, polar⟩ := angular_order e pos
  let p := fun i : Fin n => pos (τ i)
  let u := fun i : Fin n => circlePt e (θ i.val)
  let d := fun i : Fin n => ‖u (i + 1) - u i‖
  have hu (i : Fin n) : ‖u i‖ = 1 := norm_circlePt ..
  have rep (i : Fin n) : p i = ‖p i‖ • u i := by
    have hi : Fin.ofNat n i.val = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
    simpa only [hi, p, u] using polar i.val
  have next (i : Fin n) : u (i + 1) = circlePt e (θ (i.val + 1)) := by
    have one : (1 : Fin n).val = 1 := by
      change 1 % n = 1; exact Nat.mod_eq_of_lt hn
    have hv : (i + 1).val = (i.val + 1) % n := by rw [Fin.val_add, one]
    dsimp only [u]; rw [hv]
    by_cases h : i.val + 1 < n
    · rw [Nat.mod_eq_of_lt h]
    · have heq : i.val + 1 = n := by omega
      rw [heq, Nat.mod_self, show θ n = θ 0 + 2 * π by simpa using period 0, circlePt_add_two_pi]
  let gap (i : ℕ) := arcLen e (θ i) (θ (i + 1))
  have hdg (i : Fin n) : d i ≤ gap i.val := by
    dsimp only [d]; rw [next]
    exact dist_le_arcLen e (mono (Nat.le_succ _))
  have telescope (n : ℕ) : ∑ i ∈ Finset.range n, gap i = arcLen e (θ 0) (θ n) := by
    induction n with
    | zero => simp [arcLen_self]
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      exact arcLen_add e (mono (Nat.zero_le n)) (mono (Nat.le_succ n))
  have total : ∑ i, d i ≤ perimeter e := by
    calc
      _ ≤ ∑ i : Fin n, gap i.val := Finset.sum_le_sum (fun i _ => hdg i)
      _ = ∑ i ∈ Finset.range n, gap i := Fin.sum_univ_eq_sum_range gap n
      _ = _ := by rw [telescope, show θ n = θ 0 + 2 * π by simpa using period 0, arcLen_full]
  exact ⟨τ, u, hu, rep, total⟩

theorem ordered_hop_from_origin {p q u v : V} (hu : p = ‖p‖ • u) (hv : q = ‖q‖ • v)
    (hunit : ‖v‖ = 1) (hr : ‖p‖ ≤ ‖q‖) (h1 : ‖q‖ ≤ 1) : ‖p‖ + ‖q - p‖ ≤ 1 + ‖v - u‖ := by
  have hh := radial_hop (u := u) hunit (norm_nonneg _) hr
  rw [← hu, ← hv] at hh
  nlinarith [mul_nonneg (sub_nonneg.mpr (hr.trans h1)) (norm_nonneg (v - u))]

theorem short_pair {n : ℕ} [NeZero n] [FiniteDimensional ℝ V] (hn : 2 ≤ n)
    (e : V ≃ₗ[ℝ] ℂ) (pos : Fin n → V) (hp : ∀ i, ‖pos i‖ ≤ 1) :
    ∃ a b : Fin n, a ≠ b ∧ ‖pos a‖ + ‖pos b - pos a‖ ≤ 1 + perimeter e / n := by
  obtain ⟨τ, u, hu, rep, hsum⟩ := ordered_chords hn e pos
  obtain ⟨i, hi⟩ : ∃ i : Fin n, ‖u (i + 1) - u i‖ ≤ perimeter e / n := by
    by_contra! h
    have hh := Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty (α := Fin n)) (fun i _ => h i)
    have hpos : (n : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne n)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_div_cancel₀ _ hpos] at hh
    linarith
  have hne : τ i ≠ τ (i + 1) := by
    intro h
    have he := τ.injective h
    have hz : (0 : Fin n) = 1 := add_left_cancel (a := i) (by rwa [add_zero])
    have hv := congrArg Fin.val hz
    change 0 = 1 % n at hv
    rw [Nat.mod_eq_of_lt (by omega)] at hv; omega
  rcases le_total ‖pos (τ i)‖ ‖pos (τ (i + 1))‖ with hr | hr
  · exact ⟨_, _, hne, by linarith [ordered_hop_from_origin (rep i) (rep (i + 1)) (hu _) hr (hp _)]⟩
  · rw [norm_sub_rev] at hi
    exact ⟨_, _, hne.symm, by
      linarith [ordered_hop_from_origin (rep (i + 1)) (rep i) (hu _) hr (hp _)]⟩

theorem radial_three_walk {u v w : V} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    {r s t : ℝ} (hr : r ∈ Icc 0 1) (hs : s ∈ Icc 0 1) (ht : t ∈ Icc 0 1) (hrt : r ≤ t) :
    r + ‖s • v - r • u‖ + ‖t • w - s • v‖ ≤ max 3 (1 + ‖v - u‖ + ‖w - v‖) := by
  let D := ‖v - u‖ + ‖w - v‖
  let B := max 3 (1 + D)
  have low : 3 ≤ B := le_max_left ..
  have high : 1 + D ≤ B := le_max_right ..
  rw [add_assoc 1]
  change _ ≤ B
  by_cases hsr : s ≤ r
  · have h1 := radial_hop (u := v) hu hs.1 hsr
    have h2 := radial_hop (u := v) hw hs.1 (hsr.trans hrt)
    rw [norm_sub_rev (r • u), norm_sub_rev u v] at h1
    have cap : 3 + s * (D - 2) ≤ B := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hs.2) (sub_nonneg.mpr low),
        mul_nonneg hs.1 (sub_nonneg.mpr high)]
    dsimp only [D] at cap
    linarith [hr.2, ht.2]
  · have hrs := le_of_lt (lt_of_not_ge hsr)
    have h1 := radial_hop (u := u) hv hr.1 hrs
    rcases le_total s t with hst | hts
    · have h2 := radial_hop (u := v) hw hs.1 hst
      dsimp only [D] at high
      nlinarith [mul_nonneg (sub_nonneg.mpr hr.2) (norm_nonneg (v - u)),
        mul_nonneg (sub_nonneg.mpr hs.2) (norm_nonneg (w - v)), ht.2]
    · have h2 := radial_hop (u := w) hv ht.1 hts
      rw [norm_sub_rev (s • v) (t • w), norm_sub_rev v w] at h2
      have cap : 2 + t * (D - 1) ≤ B := by
        nlinarith [mul_nonneg (sub_nonneg.mpr ht.2) (show 0 ≤ B - 2 by linarith),
          mul_nonneg ht.1 (sub_nonneg.mpr high)]
      dsimp only [D] at cap
      nlinarith [mul_nonneg (sub_nonneg.mpr hrt) (norm_nonneg (v - u)), hs.2]

theorem short_direction_triple {k : ℕ} [FiniteDimensional ℝ V]
    (e : V ≃ₗ[ℝ] ℂ) (pos : Fin (k + 3) → V) :
    ∃ (τ : Equiv.Perm (Fin (k + 3))) (u : Fin (k + 3) → V), (∀ j, ‖u j‖ = 1) ∧
      (∀ j, pos (τ j) = ‖pos (τ j)‖ • u j) ∧
      ‖u 1 - u 0‖ + ‖u 2 - u 1‖ ≤ 2 * perimeter e / (k + 3 : ℕ) := by
  obtain ⟨τ, u, hu, rep, total⟩ := ordered_chords (by omega : 2 ≤ k + 3) e pos
  let d (i : Fin (k + 3)) := ‖u (i + 1) - u i‖
  have shift : ∑ i, d (i + 1) = ∑ i, d i := Equiv.sum_comp (Equiv.addRight 1) d
  have hn : (0 : ℝ) < (k + 3 : ℕ) := by positivity
  have sums : ∑ i, (d i + d (i + 1)) ≤ ∑ _ : Fin (k + 3), 2 * perimeter e / (k + 3 : ℕ) := by
    rw [Finset.sum_add_distrib, shift]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_div_cancel₀ _ hn.ne']
    change ∑ i, d i ≤ perimeter e at total
    field_simp
    linarith
  obtain ⟨i, _, hi⟩ := Finset.exists_le_of_sum_le (Finset.univ_nonempty (α := Fin (k + 3))) sums
  have add2 : i + 1 + 1 = i + 2 := by
    rw [add_assoc]
    congr 1
  change d i + d (i + 1) ≤ _ at hi
  simp only [d, add2] at hi
  refine ⟨(Equiv.addLeft i).trans τ, fun j => u (i + j), fun j => hu _, fun j => rep _, ?_⟩
  simpa only [add_zero] using hi

theorem short_three {k : ℕ} [FiniteDimensional ℝ V]
    (e : V ≃ₗ[ℝ] ℂ) (pos : Fin (k + 3) → V) (hp : ∀ i, ‖pos i‖ ≤ 1) :
    ∃ σ : Equiv.Perm (Fin (k + 3)), ‖pos (σ 0)‖ + ‖pos (σ 1) - pos (σ 0)‖ +
      ‖pos (σ 2) - pos (σ 1)‖ ≤ max 3 (1 + 2 * perimeter e / (k + 3 : ℕ)) := by
  obtain ⟨τ, u, hu, rep, hi⟩ := short_direction_triple e pos
  let p := pos ∘ τ
  have rad (j : Fin (k + 3)) : ‖p j‖ ∈ Icc 0 1 := ⟨norm_nonneg _, hp _⟩
  have eq (j : Fin (k + 3)) : ‖p j‖ • u j = p j := (rep j).symm
  rcases le_total ‖p 0‖ ‖p 2‖ with hr | hr
  · have hh := radial_three_walk (hu 0) (hu 1) (hu 2) (rad 0) (rad 1) (rad 2) hr
    simp only [eq] at hh
    exact ⟨τ, hh.trans (max_le_max_left _ (by linarith))⟩
  · let σ := Equiv.swap (0 : Fin (k + 3)) 2
    have hh := radial_three_walk (hu 2) (hu 1) (hu 0) (rad 2) (rad 1) (rad 0) hr
    rw [eq, eq, eq, norm_sub_rev (u 1) (u 2), norm_sub_rev (u 0) (u 1)] at hh
    refine ⟨σ.trans τ, ?_⟩
    change ‖p (σ 0)‖ + ‖p (σ 1) - p (σ 0)‖ + ‖p (σ 2) - p (σ 1)‖ ≤ _
    have one : σ 1 = 1 := Equiv.swap_apply_of_ne_of_ne
      (fun he => (by decide : (1 : ℕ) ≠ 0) (congrArg Fin.val he))
      (fun he => (by decide : (1 : ℕ) ≠ 2) (congrArg Fin.val he))
    simp only [one, σ, Equiv.swap_apply_left, Equiv.swap_apply_right]
    exact hh.trans (max_le_max_left _ (by linarith))

private theorem seven_perimeter_compare [FiniteDimensional ℝ V] (hdim : Module.finrank ℝ V = 2)
    (e : V ≃ₗ[ℝ] ℂ) : max 3 (1 + 2 * perimeter e / 7) ≤ 2 + perimeter e / 5 := by
  have hl := perimeter_ge_six hdim e
  have hu := perimeter_le_eight hdim (fact1_of_finrank hdim) e
  exact max_le (by linarith) (by linarith)

theorem short_three_of_seven [FiniteDimensional ℝ V] (hdim : Module.finrank ℝ V = 2)
    (e : V ≃ₗ[ℝ] ℂ) (pos : Fin 7 → V) (hp : ∀ i, ‖pos i‖ ≤ 1) :
    ∃ σ : Equiv.Perm (Fin 7), ‖pos (σ 0)‖ + ‖pos (σ 1) - pos (σ 0)‖ +
      ‖pos (σ 2) - pos (σ 1)‖ ≤ 2 + perimeter e / 5 := by
  obtain ⟨σ, ht⟩ := short_three (k := 4) e pos hp
  exact ⟨σ, ht.trans (seven_perimeter_compare hdim e)⟩

theorem two_for_seven_from_chords [FiniteDimensional ℝ V]
    (e : V ≃ₗ[ℝ] ℂ) (pos : Fin 7 → V) (hp : ∀ i, ‖pos i‖ ≤ 1) :
    ∃ L R : WTree V, (L.points : Multiset V) + (R.points : Multiset V) =
      Finset.univ.val.map pos ∧ max (L.span 0) (R.span 0) ≤ max 3 (1 + 2 * perimeter e / 7) := by
  obtain ⟨σ, hh⟩ := short_three (k := 4) e pos hp
  let q := pos ∘ σ
  have hq (j : Fin 7) : ‖q j‖ ≤ 1 := hp (σ j)
  have he (i j : Fin 7) : ‖q i - q j‖ ≤ 2 := by linarith [norm_sub_le (q i) (q j), hq i, hq j]
  let leaf := fun z : V => WTree.node z .nil .nil
  let L := WTree.node (q 0) (.node (q 1) (leaf (q 2)) .nil) (leaf (q 3))
  let R := WTree.node (q 4) (leaf (q 5)) (leaf (q 6))
  refine ⟨L, R, ?_, ?_⟩
  · have eqv : Finset.univ.val.map q = Finset.univ.val.map pos := by
      dsimp only [q]
      rw [← Multiset.map_map, Multiset.map_univ_val_equiv]
    rw [← eqv, Fin.univ_val_map]
    rfl
  · have bound : (3:ℝ) ≤ max 3 (1 + 2 * perimeter e / 7) := le_max_left ..
    norm_num only [Nat.cast_add, Nat.cast_ofNat] at hh
    change ‖q 0‖ + ‖q 1 - q 0‖ + ‖q 2 - q 1‖ ≤ _ at hh
    simp only [L, R, leaf, WTree.span, sub_zero, max_self, add_zero,
      max_eq_left (norm_nonneg _), max_le_iff]
    exact ⟨add_le_of_le_sub_left (max_le (by linarith) (by linarith [he 3 0, hq 0])),
      add_le_of_le_sub_left (max_le (by linarith [he 5 4, hq 4]) (by linarith [he 6 4, hq 4]))⟩

theorem two_for_seven [FiniteDimensional ℝ V] (hdim : Module.finrank ℝ V = 2)
    (e : V ≃ₗ[ℝ] ℂ) (pos : Fin 7 → V) (hp : ∀ i, ‖pos i‖ ≤ 1) :
    ∃ L R : WTree V, (L.points : Multiset V) + (R.points : Multiset V) =
      Finset.univ.val.map pos ∧ max (L.span 0) (R.span 0) ≤ 2 + perimeter e / 5 := by
  obtain ⟨L, R, hm, ht⟩ := two_for_seven_from_chords e pos hp
  exact ⟨L, R, hm, ht.trans (seven_perimeter_compare hdim e)⟩

theorem first_then_two {n : ℕ} (B : ℝ)
    (forest : ∀ q : Fin n → V, (∀ j, ‖q j‖ ≤ 1) → ∃ L R : WTree V,
      (L.points : Multiset V) + (R.points : Multiset V) = Finset.univ.val.map q ∧
      max (L.span 0) (R.span 0) ≤ B)
    (pos : Fin (n + 1) → V) (hp : ∀ j, ‖pos j‖ ≤ 1) (i : Fin (n + 1)) :
    ∃ T : WTree V, (T.points : Multiset V) = Finset.univ.val.map pos ∧
      T.span 0 ≤ 2 * ‖pos i‖ + B := by
  let τ := Equiv.swap (0 : Fin (n + 1)) i
  let f := pos ∘ τ
  let root := pos i
  have hroot : f 0 = root := by simp [f, root, τ]
  obtain ⟨L, R, hnodes, htime⟩ := forest (fun j => f j.succ)
    (fun j => hp (τ j.succ))
  refine ⟨.node root L R, ?_, ?_⟩
  · have eqv : Finset.univ.val.map f = Finset.univ.val.map pos := by
      dsimp only [f]
      rw [← Multiset.map_map, Multiset.map_univ_val_equiv]
    change Multiset.cons root ((L.points : Multiset V) + (R.points : Multiset V)) = _
    rw [hnodes, ← eqv, Fin.univ_val_map, Fin.univ_val_map, List.ofFn_succ (f := f), hroot]
    rfl
  · have ml := move_start L root 0
    have mr := move_start R root 0
    simp only [zero_sub, norm_neg] at ml mr
    have hmax : max (L.span root) (R.span root) ≤ ‖root‖ + B := by
      apply max_le <;>
        linarith [le_max_left (L.span 0) (R.span 0), le_max_right (L.span 0) (R.span 0)]
    simp only [WTree.span, sub_zero]
    change ‖root‖ + _ ≤ 2 * ‖root‖ + B
    linarith

theorem eight_by_short_walk [FiniteDimensional ℝ V]
    (e : V ≃ₗ[ℝ] ℂ) (pos : Fin 8 → V) (hp : ∀ i, ‖pos i‖ ≤ 1) (i : Fin 8) :
    ∃ T : WTree V, (T.points : Multiset V) = Finset.univ.val.map pos ∧
      T.span 0 ≤ 2 * ‖pos i‖ + max 3 (1 + 2 * perimeter e / 7) := by
  exact first_then_two _ (two_for_seven_from_chords e) pos hp i

theorem eight_by_first_radius [FiniteDimensional ℝ V] (hdim : Module.finrank ℝ V = 2)
    (e : V ≃ₗ[ℝ] ℂ) (pos : Fin 8 → V) (hp : ∀ i, ‖pos i‖ ≤ 1) (i : Fin 8) :
    ∃ T : WTree V, (T.points : Multiset V) = Finset.univ.val.map pos ∧
      T.span 0 ≤ 2 * ‖pos i‖ + 2 + perimeter e / 5 := by
  obtain ⟨T, hm, ht⟩ := eight_by_short_walk e pos hp i
  exact ⟨T, hm, by linarith [seven_perimeter_compare hdim e]⟩

theorem eight_inner_sqrt [FiniteDimensional ℝ V] (hdim : Module.finrank ℝ V = 2)
    (pos : Fin 8 → V) (hp : ∀ i, ‖pos i‖ ≤ 1) (hi : ∃ i, ‖pos i‖ ≤ √2 - 1) :
    ∃ T : WTree V, (T.points : Multiset V) = Finset.univ.val.map pos ∧
      T.span 0 ≤ 1 + bigLambda V := by
  let e : V ≃ₗ[ℝ] ℂ := LinearEquiv.ofFinrankEq V ℂ (by rw [hdim, Complex.finrank_real_complex])
  obtain ⟨i, hr⟩ := hi
  obtain ⟨T, hm, ht⟩ := eight_by_short_walk e pos hp i
  have hl := two_sqrt_two_le_bigLambda hdim (jamesConst_ge_sqrt_two hdim)
  have hs : (7 / 5 : ℝ) ≤ √2 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hP := perimeter_le_lambda_ratio hdim e
  have hratio : perimeter e ≤ 12 / 5 * bigLambda V := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hs) (show 0 ≤ bigLambda V by linarith)]
  refine ⟨T, hm, ht.trans ?_⟩
  rw [add_max]
  apply max_le
  · linarith
  · nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

theorem eight_inner_quarter [FiniteDimensional ℝ V] (hdim : Module.finrank ℝ V = 2)
    (pos : Fin 8 → V) (hp : ∀ j, ‖pos j‖ ≤ 1) (hi : ∃ i, ‖pos i‖ ≤ 1 / 4) :
    ∃ T : WTree V, (T.points : Multiset V) = Finset.univ.val.map pos ∧
      T.span 0 ≤ 1 + bigLambda V := by
  let e : V ≃ₗ[ℝ] ℂ := LinearEquiv.ofFinrankEq V ℂ (by rw [hdim, Complex.finrank_real_complex])
  obtain ⟨i, hsmall⟩ := hi
  obtain ⟨T, hm, ht⟩ := eight_by_first_radius hdim e pos hp i
  exact ⟨T, hm, by linarith [perimeter_fifth_gap hdim e]⟩

theorem eight_with_inner_site [FiniteDimensional ℝ V] (hdim : Module.finrank ℝ V = 2)
    (pos : Fin 8 → V) (hp : ∀ j, ‖pos j‖ ≤ 1) (hi : ∃ i, ‖pos i‖ ≤ 1 / 5) :
    ∃ T : WTree V, (T.points : Multiset V) = Finset.univ.val.map pos ∧
      T.span 0 ≤ 1 + bigLambda V := by
  exact eight_inner_quarter hdim pos hp (hi.imp (fun _ h => by linarith))

end FreezeTag.Disk
