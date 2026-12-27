import FreezeTag.DiskNine

open Real Set

noncomputable section

namespace FreezeTag.Disk

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

private theorem radial_dist (u : V) (hu : ‖u‖ = 1) {s t : ℝ} (hst : s ≤ t) :
    ‖t • u - s • u‖ = t - s := by
  rw [← sub_smul, norm_smul, hu, mul_one, Real.norm_of_nonneg (sub_nonneg.mpr hst)]

theorem ray_dispatch_to {ι : Type*} (pos : ι → V) (u : V) (hu : ‖u‖ = 1)
    (S : Finset ι) (s R D : ℝ) (hs : s ≤ R) (hD : 0 ≤ D)
    (onRay : ∀ i ∈ S, ‖pos i‖ ∈ Icc s R ∧ pos i = ‖pos i‖ • u)
    (F : List (WTree V)) (size : F.length ≤ S.card + 1) (jobs : ∀ U ∈ F, U.span (R • u) ≤ D) :
    ∃ T : WTree V, (T.points : Multiset V) = S.val.map pos + (F.flatMap WTree.points : Multiset V) ∧
      T.span (s • u) ≤ R - s + D := by
  classical
  induction S using Finset.strongInduction generalizing s F with
  | H S ih =>
    have travel {r : ℝ} (hr : r ≤ R) : ‖R • u - r • u‖ = R - r := radial_dist u hu hr
    rcases S.eq_empty_or_nonempty with rfl | hn
    · cases F with
      | nil => exact ⟨.nil, by simp [WTree.points], by simp only [WTree.span]; linarith⟩
      | cons U G =>
        have hg : G = [] := by apply List.length_eq_zero_iff.mp; simpa using size
        subst G
        refine ⟨U, by simp, ?_⟩
        have h := move_start U (s • u) (R • u)
        rw [travel hs] at h
        linarith [jobs U (by simp)]
    obtain ⟨q, hq, hmin⟩ := Finset.exists_min_image S (fun i => ‖pos i‖) hn
    obtain ⟨⟨hsq, hq1⟩, eq⟩ := onRay q hq
    have count : (S.erase q).card + 1 = S.card := Finset.card_erase_add_one hq
    obtain ⟨J, G, split, gsize, hJ, hG⟩ : ∃ (J : WTree V) (G : List (WTree V)),
        (J.points : Multiset V) + (G.flatMap WTree.points : Multiset V) = F.flatMap WTree.points ∧
        G.length ≤ (S.erase q).card + 1 ∧ J.span (R • u) ≤ D ∧ (∀ U ∈ G, U.span (R • u) ≤ D) := by
      cases F with
      | nil => exact ⟨.nil, [], by simp [WTree.points], by simp, hD, by simp⟩
      | cons J G =>
        exact ⟨J, G, rfl, by simp only [List.length_cons] at size; omega,
          jobs J (by simp), fun U h => jobs U (List.mem_cons_of_mem _ h)⟩
    obtain ⟨tail, hR, ht⟩ := ih (S.erase q) (Finset.erase_ssubset hq) ‖pos q‖ hq1 (by
      intro i hi
      have hh := Finset.mem_of_mem_erase hi
      exact ⟨⟨hmin _ hh, (onRay _ hh).1.2⟩, (onRay _ hh).2⟩) G gsize hG
    refine ⟨.node (pos q) J tail, ?_, ?_⟩
    · change Multiset.cons (pos q) ((J.points : Multiset V) + (tail.points : Multiset V)) = _
      rw [hR, ← split]
      have move : (J.points : Multiset V) + ((S.erase q).val.map pos + (G.flatMap WTree.points : Multiset V)) =
          (S.erase q).val.map pos + ((J.points : Multiset V) + (G.flatMap WTree.points : Multiset V)) := by ac_rfl
      have recover : Multiset.cons q (S.erase q).val = S.val := Multiset.cons_erase hq
      rw [move, ← Multiset.cons_add, ← Multiset.map_cons, recover]
    · have hJ' := move_start J (‖pos q‖ • u) (R • u)
      rw [travel hq1] at hJ'
      have edge : ‖pos q - s • u‖ = ‖pos q‖ - s := by
        calc
          _ = ‖‖pos q‖ • u - s • u‖ := congrArg (fun z => ‖z - s • u‖) eq
          _ = _ := radial_dist u hu hsq
      rw [← eq] at ht hJ'
      rw [WTree.span, edge]
      exact add_le_of_le_sub_left (max_le (by linarith) (by linarith))

theorem ray_dispatch {ι : Type*} (pos : ι → V) (u : V) (hu : ‖u‖ = 1)
    (S : Finset ι) (s D : ℝ) (hs : s ≤ 1) (hD : 0 ≤ D)
    (onRay : ∀ i ∈ S, ‖pos i‖ ∈ Icc s 1 ∧ pos i = ‖pos i‖ • u)
    (F : List (WTree V)) (size : F.length ≤ S.card + 1) (jobs : ∀ U ∈ F, U.span u ≤ D) :
    ∃ T : WTree V, (T.points : Multiset V) = S.val.map pos + (F.flatMap WTree.points : Multiset V) ∧
      T.span (s • u) ≤ 1 - s + D := by
  simpa only [one_smul] using ray_dispatch_to pos u hu S s 1 D hs hD onRay F size (by simpa only [one_smul] using jobs)

theorem ray_sweep {ι : Type*} (pos : ι → V) (P : Finset ι) (u : V) (hu : ‖u‖ = 1)
    {r : ℝ} (hr : r ≤ 1) (sites : ∀ i ∈ P, ‖pos i‖ ∈ Icc r 1 ∧ pos i = ‖pos i‖ • u) :
    ∃ T : WTree V, (T.points : Multiset V) = P.val.map pos ∧ T.span (r • u) ≤ 1 - r := by
  obtain ⟨T, hm, ht⟩ := ray_dispatch pos u hu P r 0 hr le_rfl sites [] (by simp) (by simp)
  exact ⟨T, by simpa using hm, by simpa using ht⟩

theorem ray_team {ι : Type*} {k : ℕ} (u : Fin k → V) (unit : ∀ j, ‖u j‖ = 1)
    (pos : ι → V) (P : Finset ι) (g : ι → Fin k) (hp : ∀ i ∈ P, ‖pos i‖ ≤ 1)
    (onRay : ∀ i ∈ P, pos i = ‖pos i‖ • u (g i)) (j : Fin k)
    (many : k ≤ (P.filter (fun i => g i = j)).card + 2) :
    ∃ T : WTree V, (T.points : Multiset V) = P.val.map pos ∧ T.span 0 ≤ 3 := by
  classical
  let S (l : Fin k) := P.filter (fun i => g i = l)
  have sites (l : Fin k) (i : ι) (hi : i ∈ S l) :
      ‖pos i‖ ∈ Icc 0 1 ∧ pos i = ‖pos i‖ • u l := by
    obtain ⟨hi', he⟩ := Finset.mem_filter.mp hi
    exact ⟨⟨norm_nonneg _, hp _ hi'⟩, he ▸ onRay i hi'⟩
  have work (l : Fin k) : ∃ U : WTree V, (U.points : Multiset V) = (S l).val.map pos ∧ U.span (u j) ≤ 2 := by
    obtain ⟨U, hm, ht⟩ := ray_sweep pos (S l) (u l) (unit l) (by norm_num : (0 : ℝ) ≤ 1) (sites l)
    simp only [zero_smul, sub_zero] at ht
    have hh := move_start U (u j) 0
    simp only [zero_sub, norm_neg, unit] at hh
    exact ⟨U, hm, by linarith⟩
  choose T hT ht using work
  let J := (Finset.univ : Finset (Fin k)).erase j
  let F := J.toList.map T
  change k ≤ (S j).card + 2 at many
  have count : J.card + 1 = k := by simpa [J] using Finset.card_erase_add_one (Finset.mem_univ j)
  obtain ⟨R, hR, htime⟩ := ray_dispatch pos (u j) (unit j) (S j) 0 2 (by norm_num)
    (by norm_num) (sites j) F (by simp only [F, List.length_map, Finset.length_toList]; omega)
    (by intro U hU; obtain ⟨l, _, rfl⟩ := List.mem_map.mp hU; exact ht l)
  have total := sum_fiber_nodes Finset.univ pos P g (fun _ _ => Finset.mem_univ _) T (fun l _ => hT l)
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)] at total
  dsimp only [F] at hR
  rw [nodes_flatMap, Finset.sum_map_toList, ← hT j] at hR
  exact ⟨R, hR.trans total, by norm_num at htime; exact htime⟩

theorem ray_team_of_card {ι : Type*} {k : ℕ} (hk : 0 < k)
    (u : Fin k → V) (unit : ∀ j, ‖u j‖ = 1) (pos : ι → V) (P : Finset ι)
    (g : ι → Fin k) (hp : ∀ i ∈ P, ‖pos i‖ ≤ 1) (onRay : ∀ i ∈ P, pos i = ‖pos i‖ • u (g i))
    (many : k * (k - 3) < P.card) :
    ∃ T : WTree V, (T.points : Multiset V) = P.val.map pos ∧ T.span 0 ≤ 3 := by
  classical
  obtain ⟨j, _, hj⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (fun i (_ : i ∈ P) => Finset.mem_univ (g i))
    (by simpa using many : (Finset.univ : Finset (Fin k)).card * (k - 3) < P.card)
  exact ray_team u unit pos P g hp onRay j (by omega)

theorem four_rays [FiniteDimensional ℝ V] (hdim : Module.finrank ℝ V = 2) {n : ℕ}
    (u : Fin 4 → V) (unit : ∀ j, ‖u j‖ = 1) (pos : Fin n → V) (g : Fin n → Fin 4)
    (hp : ∀ i, ‖pos i‖ ≤ 1) (onRay : ∀ i, pos i = ‖pos i‖ • u (g i)) :
    ∃ T : WTree V, (T.points : Multiset V) = Finset.univ.val.map pos ∧ T.span 0 ≤ 1 + bigLambda V := by
  by_cases small : n ≤ 7
  · exact disk_le_seven hdim small pos hp
  obtain ⟨T, hm, ht⟩ := ray_team_of_card (by decide) u unit pos Finset.univ g
    (fun i _ => hp i) (fun i _ => onRay i) (by simpa using (by omega : 4 < n))
  exact ⟨T, hm, by linarith [two_le_bigLambda hdim]⟩

private theorem half_classes [FiniteDimensional ℝ V] (hdim : Module.finrank ℝ V = 2)
    (A : V) (hA : ‖A‖ = 1) : ∃ side : V → Prop,
      ∀ p q : V, ‖p‖ ≤ 1 → ‖q‖ ≤ 1 → (side p ↔ side q) →
        min ‖p - A‖ ‖q - A‖ + ‖q - p‖ ≤ bigLambda V := by
  let e : V ≃ₗ[ℝ] ℂ := LinearEquiv.ofFinrankEq V ℂ (by rw [hdim, Complex.finrank_real_complex])
  obtain ⟨a, ha, he⟩ := exists_angle e A hA
  choose t ht hrep using exists_polar e
  let g (p : V) := if t p < a then t p + 2 * π else t p
  have within (p : V) : g p ∈ Icc a (a + 2 * π) := by
    have hh := ht p
    dsimp only [g]; split <;> constructor <;> linarith [hh.1, hh.2, ha.1, ha.2]
  have rep (p : V) : p = ‖p‖ • circlePt e (g p) := by
    dsimp only [g]; split
    · rw [circlePt_add_two_pi]; exact hrep p
    · exact hrep p
  have halves (f : V ≃ₗ[ℝ] ℂ) (z b c : ℝ) (hb : b ∈ Icc z (z + π)) (hc : c ∈ Icc z (z + π))
      (r s : ℝ) (hr : r ∈ Icc 0 1) (hs : s ∈ Icc 0 1) :
      min ‖r • circlePt f b - circlePt f z‖ ‖s • circlePt f c - circlePt f z‖ +
        ‖s • circlePt f c - r • circlePt f b‖ ≤ bigLambda V := by
    rcases le_total b c with h | h
    · exact half_pair f hb.1 h hc.2 hr hs
    · rw [min_comm, norm_sub_rev (s • circlePt f c) (r • circlePt f b)]
      exact half_pair f hc.1 h hb.2 hs hr
  refine ⟨fun p => g p ≤ a + π, ?_⟩
  intro p q hp hq same
  change (g p ≤ a + π ↔ g q ≤ a + π) at same
  by_cases onSide : g p ≤ a + π
  · have hh := halves e a (g p) (g q) ⟨(within p).1, onSide⟩ ⟨(within q).1, same.mp onSide⟩
      ‖p‖ ‖q‖ ⟨norm_nonneg _, hp⟩ ⟨norm_nonneg _, hq⟩
    rwa [← rep p, ← rep q, he] at hh
  · have hq' := mt same.mpr onSide
    let a' := a + 2 * π
    have hh := halves (e.trans conjL) (-a') (-(g p)) (-(g q))
      ⟨neg_le_neg (within p).2, by dsimp [a']; linarith⟩
      ⟨neg_le_neg (within q).2, by dsimp [a']; linarith⟩ ‖p‖ ‖q‖
      ⟨norm_nonneg _, hp⟩ ⟨norm_nonneg _, hq⟩
    simpa only [circlePt_conj, neg_neg, ← rep p, ← rep q, a', circlePt_add_two_pi, he] using hh

omit [NormedSpace ℝ V] in
theorem batches_of_three (A : V) (B : ℝ) (hB : 0 ≤ B) (xs : List V)
    (one : ∀ p ∈ xs, ‖p - A‖ ≤ B)
    (two : ∀ p ∈ xs, ∀ q ∈ xs, min ‖p - A‖ ‖q - A‖ + ‖q - p‖ ≤ B)
    (m : ℕ) (size : xs.length ≤ 3 * m) :
    ∃ F : List (WTree V), F.length = m ∧ (F.flatMap WTree.points : Multiset V) = xs ∧
      ∀ T ∈ F, T.span A ≤ B := by
  induction m generalizing xs with
  | zero =>
    have he : xs = [] := by apply List.length_eq_zero_iff.mp; simpa using size
    exact ⟨[], rfl, by simp [he], by simp⟩
  | succ m ih =>
    have sub (z : V) (hz : z ∈ xs.take 3 ∨ z ∈ xs.drop 3) : z ∈ xs := by
      rw [← List.mem_append] at hz
      rwa [List.take_append_drop] at hz
    obtain ⟨T, hm, ht⟩ := tree_for_three (xs.take 3) A hB (by simp)
      (fun p hp => one p (sub _ (.inl hp)))
      (fun p hp q hq => two _ (sub _ (.inl hp)) _ (sub _ (.inl hq)))
    obtain ⟨F, hf, hn, hF⟩ := ih (xs.drop 3) (fun p hp => one p (sub _ (.inr hp)))
      (fun p hp q hq => two _ (sub _ (.inr hp)) _ (sub _ (.inr hq))) (by
        rw [List.length_drop]; omega)
    refine ⟨T :: F, by simp [hf], ?_, by simpa using And.intro ht hF⟩
    rw [List.flatMap_cons, ← Multiset.coe_add, hm, hn, Multiset.coe_add, List.take_append_drop]

omit [NormedSpace ℝ V] in
private theorem half_teams_of_classes {ι : Type*} (A : V) (B : ℝ) (hB : 0 ≤ B)
    (pos : ι → V) (P : Finset ι) (side : V → Prop)
    (one : ∀ i ∈ P, ‖pos i - A‖ ≤ B)
    (pair : ∀ i ∈ P, ∀ j ∈ P, (side (pos i) ↔ side (pos j)) →
      min ‖pos i - A‖ ‖pos j - A‖ + ‖pos j - pos i‖ ≤ B)
    (m : ℕ) (size : P.card + 2 ≤ 3 * m) :
    ∃ F : List (WTree V), F.length ≤ m ∧ (F.flatMap WTree.points : Multiset V) = P.val.map pos ∧
      ∀ T ∈ F, T.span A ≤ B := by
  classical
  let X := P.filter (fun i => side (pos i))
  let Y := P.filter (fun i => ¬side (pos i))
  have make (S : Finset ι) (sub : S ⊆ P)
      (all : ∀ i ∈ S, ∀ j ∈ S, side (pos i) ↔ side (pos j)) :
      ∃ F : List (WTree V), F.length = (S.card + 2) / 3 ∧
        (F.flatMap WTree.points : Multiset V) = S.val.map pos ∧ ∀ T ∈ F, T.span A ≤ B := by
    let xs := S.toList.map pos
    have mem {p : V} (h : p ∈ xs) : ∃ i ∈ S, pos i = p := by simpa [xs] using h
    obtain ⟨F, hf, hn, ht⟩ := batches_of_three A B hB xs (by
      intro p h; obtain ⟨i, hi, rfl⟩ := mem h
      exact one i (sub hi)) (by
      intro p h q hq; obtain ⟨i, hi, rfl⟩ := mem h; obtain ⟨j, hj, rfl⟩ := mem hq
      exact pair i (sub hi) j (sub hj) (all i hi j hj))
      ((S.card + 2) / 3) (by simp only [xs, List.length_map, Finset.length_toList]; omega)
    exact ⟨F, hf, by simpa only [xs, ← Multiset.map_coe, Finset.coe_toList] using hn, ht⟩
  obtain ⟨F, hf, fnodes, ftime⟩ := make X (Finset.filter_subset ..)
    (fun _ hi _ hj => iff_of_true (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2)
  obtain ⟨G, hg, gnodes, gtime⟩ := make Y (Finset.filter_subset ..)
    (fun _ hi _ hj => iff_of_false (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2)
  have cut : X.val + Y.val = P.val := Multiset.filter_add_not _ _
  have ct : X.card + Y.card = P.card := by simpa using congrArg Multiset.card cut
  refine ⟨F ++ G, by rw [List.length_append, hf, hg]; omega, ?_, ?_⟩
  · rw [List.flatMap_append, ← Multiset.coe_add, fnodes, gnodes, ← Multiset.map_add, cut]
  · intro U hu
    exact (List.mem_append.mp hu).elim (ftime U) (gtime U)

theorem radial_half_classes [FiniteDimensional ℝ V] (hdim : Module.finrank ℝ V = 2)
    (u : V) (hu : ‖u‖ = 1) : ∃ side : V → Prop, ∀ r ∈ Icc (0:ℝ) 1,
      ∀ p q : V, ‖p‖ ≤ 1 → ‖q‖ ≤ 1 → (side p ↔ side q) →
        min ‖p-r • u‖ ‖q-r • u‖ + ‖q-p‖ ≤ (1-r)*(1+‖q-p‖)+r*bigLambda V := by
  obtain ⟨side, pair⟩ := half_classes hdim u hu
  refine ⟨side, ?_⟩
  intro r hr p q hp hq same
  have chord (z : V) (hz : ‖z‖ ≤ 1) : ‖z-r • u‖ ≤ 1-r+r*‖z-u‖ := by
    have eq : z-r • u = (1-r) • z + r • (z-u) := by module
    have tri := norm_add_le ((1-r) • z) (r • (z-u))
    rw [← eq, norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hr.2),
      Real.norm_of_nonneg hr.1] at tri
    linarith [mul_le_mul_of_nonneg_left hz (sub_nonneg.mpr hr.2)]
  have minimum : min ‖p-r • u‖ ‖q-r • u‖ ≤ 1-r+r*min ‖p-u‖ ‖q-u‖ := by
    rcases le_total ‖p-u‖ ‖q-u‖ with h | h
    · rw [min_eq_left h]; exact (min_le_left ..).trans (chord p hp)
    · rw [min_eq_right h]; exact (min_le_right ..).trans (chord q hq)
  nlinarith only [minimum, mul_le_mul_of_nonneg_left (pair p q hp hq same) hr.1]

theorem radial_half_teams {ι : Type*} [FiniteDimensional ℝ V] (hdim : Module.finrank ℝ V = 2)
    (u : V) (hu : ‖u‖ = 1) {r d : ℝ} (hr : r ∈ Icc 0 1) (hd : 0 ≤ d)
    (pos : ι → V) (P : Finset ι) (hp : ∀ i ∈ P, ‖pos i‖ ≤ 1)
    (diam : ∀ i ∈ P, ∀ j ∈ P, ‖pos j-pos i‖ ≤ d)
    (m : ℕ) (size : P.card+2 ≤ 3*m) :
    ∃ F : List (WTree V), F.length ≤ m ∧ (F.flatMap WTree.points : Multiset V) = P.val.map pos ∧
      ∀ T ∈ F, T.span (r • u) ≤ (1-r)*(1+d)+r*bigLambda V := by
  obtain ⟨side, pair⟩ := radial_half_classes hdim u hu
  have radius : ‖r • u‖ = r := by rw [norm_smul, Real.norm_of_nonneg hr.1, hu, mul_one]
  have budget : 1+r ≤ (1-r)*(1+d)+r*bigLambda V := by
    nlinarith only [mul_le_mul_of_nonneg_left (two_le_bigLambda hdim) hr.1,
      mul_nonneg (sub_nonneg.mpr hr.2) hd]
  apply half_teams_of_classes (r • u) _ (by linarith [hr.1]) pos P side _ _ m size
  · intro i hi; linarith [norm_sub_le (pos i) (r • u), hp i hi]
  · intro i hi j hj same
    have h := pair r hr _ _ (hp i hi) (hp j hj) same
    nlinarith only [h, mul_le_mul_of_nonneg_left (diam i hi j hj) (sub_nonneg.mpr hr.2)]

theorem half_teams {ι : Type*} [FiniteDimensional ℝ V] (hdim : Module.finrank ℝ V = 2)
    (A : V) (hA : ‖A‖ = 1) (pos : ι → V) (P : Finset ι) (hp : ∀ i ∈ P, ‖pos i‖ ≤ 1)
    (m : ℕ) (size : P.card + 2 ≤ 3 * m) :
    ∃ F : List (WTree V), F.length ≤ m ∧ (F.flatMap WTree.points : Multiset V) = P.val.map pos ∧
      ∀ T ∈ F, T.span A ≤ bigLambda V := by
  simpa only [one_smul,sub_self,zero_mul,one_mul,zero_add] using
    radial_half_teams hdim A hA (r := 1) (d := 2) ⟨by norm_num,le_rfl⟩ (by norm_num) pos P hp
      (fun i hi j hj => by linarith [norm_sub_le (pos j) (pos i),hp i hi,hp j hj]) m size

theorem ray_recruitment {ι : Type*} [FiniteDimensional ℝ V] (hdim : Module.finrank ℝ V = 2)
    (pos : ι → V) (P S : Finset ι) (sub : S ⊆ P) (u : V) (unit : ‖u‖ = 1)
    (hp : ∀ i ∈ P, ‖pos i‖ ≤ 1) (hs : ∀ i ∈ S, pos i = ‖pos i‖ • u)
    (size : P.card ≤ 4 * S.card + 1) :
    ∃ T : WTree V, (T.points : Multiset V) = P.val.map pos ∧ T.span 0 ≤ 1 + bigLambda V := by
  classical
  let R := P \ S
  have ct : S.card + R.card = P.card := by
    have := Finset.card_le_card sub
    simp only [R, Finset.card_sdiff_of_subset sub]; omega
  obtain ⟨F, hf, hm, hF⟩ := half_teams hdim u unit pos R
    (fun i hi => hp _ (Finset.mem_sdiff.mp hi).1) (S.card + 1) (by omega)
  obtain ⟨T, hn, ht⟩ := ray_dispatch pos u unit S 0 (bigLambda V) (by norm_num)
    (by linarith [two_le_bigLambda hdim])
    (fun i hi => ⟨⟨norm_nonneg _, hp _ (sub hi)⟩, hs i hi⟩) F hf hF
  have eq : S.val + R.val = P.val := add_tsub_cancel_of_le (Finset.val_le_iff.mpr sub)
  exact ⟨T, by rw [hn, hm, ← Multiset.map_add, eq], by simpa using ht⟩

end FreezeTag.Disk
