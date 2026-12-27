import FreezeTag.MainFull

open Set

noncomputable section

namespace FreezeTag.Disk

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

private theorem line_functional (L : Submodule ℝ V) (h : Module.finrank ℝ L = 1) :
    ∃ f : V →L[ℝ] ℝ, ‖f‖ ≤ 1 ∧ ∀ u ∈ L, ‖f u‖ = ‖u‖ := by
  obtain ⟨v, hv, hspan⟩ := finrank_eq_one_iff'.mp h
  have hn : (v : V) ≠ 0 := by intro h0; apply hv; ext; exact h0
  obtain ⟨f, hf, he⟩ := exists_dual_vector ℝ (v : V) (norm_ne_zero_iff.mpr hn)
  refine ⟨f, hf.le, ?_⟩
  intro u hu
  obtain ⟨t, htu⟩ := hspan ⟨u, hu⟩
  have htu' : t • (v : V) = u := congrArg Subtype.val htu
  rw [← htu', map_smul, norm_smul, norm_smul]
  change ‖t‖ * ‖f (v : V)‖ = _
  have he' : f (v : V) = ‖(v : V)‖ := he
  rw [he', norm_norm]

private theorem functional_bound (f : V →L[ℝ] ℝ) (hf : ‖f‖ ≤ 1) (u : V) :
    ‖f u‖ ≤ ‖u‖ := by
  exact (f.le_opNorm u).trans (by simpa using mul_le_mul_of_nonneg_right hf (norm_nonneg u))

private theorem outward_direction (l : V →ₗ[ℝ] ℝ) (hl : l ≠ 0)
    (hline : Module.finrank ℝ (LinearMap.ker l) = 1) (f : V →L[ℝ] ℝ)
    (his : ∀ u ∈ LinearMap.ker l, ‖f u‖ = ‖u‖) :
    ∃ e : V, l e = 1 ∧ f e = 0 := by
  obtain ⟨v, hv, _⟩ := finrank_eq_one_iff'.mp hline
  have hfv : f (v : V) ≠ 0 := by
    intro hy
    have hh := his v v.property
    rw [hy, norm_zero] at hh
    exact hv (Subtype.ext (norm_eq_zero.mp hh.symm))
  obtain ⟨z, hz⟩ := LinearMap.surjective hl 1
  refine ⟨z - (f z / f v) • (v : V), ?_, ?_⟩
  · rw [map_sub, map_smul, show l (v : V) = 0 from v.property, smul_zero, sub_zero, hz]
  · rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hfv, sub_self]

private theorem ray_sphere (p e : V) (hp : ‖p‖ ≤ 1) (he : e ≠ 0) :
    ∃ t : ℝ, 0 ≤ t ∧ ‖p + t • e‖ = 1 := by
  let R := (1 + ‖p‖) / ‖e‖
  have hn := norm_pos_iff.mpr he
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have htop : 1 ≤ ‖p + R • e‖ := by
    have h := norm_sub_le (p + R • e) p
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hR,
      show R * ‖e‖ = 1 + ‖p‖ from div_mul_cancel₀ _ hn.ne'] at h
    linarith
  have cont : Continuous (fun t : ℝ => ‖p + t • e‖) := by fun_prop
  obtain ⟨t, ht, hv⟩ := intermediate_value_Icc hR cont.continuousOn
    (show 1 ∈ Icc ‖p + (0 : ℝ) • e‖ ‖p + R • e‖ from ⟨by simpa using hp, htop⟩)
  exact ⟨t, ht.1, hv⟩

private theorem outward_sign (l : V →ₗ[ℝ] ℝ) (f g : V →L[ℝ] ℝ) (u e : V)
    (hf : ‖f‖ ≤ 1) (hg : ‖g‖ ≤ 1) (his : ∀ z ∈ LinearMap.ker l, ‖f z‖ = ‖z‖)
    (hu : 0 ≤ l u) (he : l e = 1) (hfe : f e = 0) (hgu : g u = ‖u‖)
    (htan : l u = 0 → g e = 0) : 0 ≤ g e := by
  rcases hu.eq_or_lt with h | h
  · rw [htan h.symm]
  let w := u - l u • e
  have hw : w ∈ LinearMap.ker l := by
    change l (u - l u • e) = 0
    simp [he]
  have hwf : f w = f u := by simp [w, hfe]
  have hwle : ‖w‖ ≤ ‖u‖ := by rw [← his w hw, hwf]; exact functional_bound f hf u
  have hwg : g w ≤ ‖w‖ := (le_abs_self _).trans (functional_bound g hg w)
  change g (u - l u • e) ≤ ‖w‖ at hwg
  rw [map_sub, map_smul, smul_eq_mul, hgu] at hwg
  exact nonneg_of_mul_nonneg_right (by linarith : 0 ≤ l u * g e) h

def Supported (P : Finset V) : Prop :=
  ∀ p ∈ P, ∃ l : V →ₗ[ℝ] ℝ, l ≠ 0 ∧ ∀ q ∈ P, l q ≤ l p

theorem expand_to_sphere [FiniteDimensional ℝ V] (hdim : Module.finrank ℝ V = 2)
    (P : Finset V) (hp : ∀ p ∈ P, ‖p‖ ≤ 1) (hs : Supported P) :
    ∃ ψ : P → V, (∀ p, ‖ψ p‖ = 1) ∧ ∀ p q : P, ‖(p : V) - q‖ ≤ ‖ψ p - ψ q‖ := by
  classical
  have family (L : Submodule ℝ V) : ∃ f : V →L[ℝ] ℝ, ‖f‖ ≤ 1 ∧
      (Module.finrank ℝ L = 1 → ∀ u ∈ L, ‖f u‖ = ‖u‖) := by
    by_cases h : Module.finrank ℝ L = 1
    · obtain ⟨f, hf, he⟩ := line_functional L h
      exact ⟨f, hf, fun _ => he⟩
    · exact ⟨0, by simp, fun ht => (h ht).elim⟩
  choose F hF his using family
  choose l hl hsupport using fun p : P => hs p p.property
  have rank (p : P) : Module.finrank ℝ (LinearMap.ker (l p)) = 1 := by
    have := Module.Dual.finrank_ker_add_one_of_ne_zero (hl p)
    omega
  choose e he hef using fun p => outward_direction (l p) (hl p) (rank p)
    (F (LinearMap.ker (l p))) (his _ (rank p))
  have hne (p : P) : e p ≠ 0 := by
    intro hz; have := he p; simp [hz] at this
  choose t ht hunit using fun p : P => ray_sphere (p : V) (e p) (hp p p.property) (hne p)
  refine ⟨fun p => (p : V) + t p • e p, hunit, ?_⟩
  intro p q
  by_cases hpq : p = q
  · simp [hpq]
  let u := (p : V) - q
  have hu : u ≠ 0 := fun h => hpq (Subtype.ext (sub_eq_zero.mp h))
  let D := Submodule.span ℝ ({u} : Set V)
  have hr : Module.finrank ℝ D = 1 := finrank_span_singleton hu
  have hmem : u ∈ D := Submodule.subset_span (mem_singleton _)
  have hn := his D hr u hmem
  obtain ⟨g, hg, hgu, hz⟩ : ∃ g : V →L[ℝ] ℝ, ‖g‖ ≤ 1 ∧ g u = ‖u‖ ∧
      ∀ z, F D z = 0 → g z = 0 := by
    rcases le_or_gt 0 (F D u) with h | h
    · exact ⟨F D, hF D, by rwa [Real.norm_of_nonneg h] at hn, fun _ h => h⟩
    · exact ⟨-F D, by simpa using hF D, by simpa [Real.norm_of_nonpos h.le] using hn,
        fun z hh => by simp [hh]⟩
  have tangent (j : P) (h : l j u = 0) : g (e j) = 0 := by
    have hsub : D ≤ LinearMap.ker (l j) := by
      apply Submodule.span_le.mpr
      exact singleton_subset_iff.mpr (show u ∈ LinearMap.ker (l j) from h)
    have heq : D = LinearMap.ker (l j) :=
      Submodule.eq_of_le_of_finrank_eq hsub (hr.trans (rank j).symm)
    exact hz _ (heq ▸ hef j)
  have hp0 : 0 ≤ l p u := by
    dsimp [u]; rw [map_sub]; exact sub_nonneg.mpr (hsupport p q q.property)
  have hq0 : 0 ≤ l q (-u) := by
    dsimp [u]; rw [neg_sub, map_sub]; exact sub_nonneg.mpr (hsupport q p p.property)
  have hp' := outward_sign _ _ g u (e p) (hF _) hg (his _ (rank p))
    hp0 (he p) (hef p) hgu (tangent p)
  have hq' := outward_sign _ _ (-g) (-u) (e q) (hF _) (by simpa using hg) (his _ (rank q))
    hq0 (he q) (hef q) (by simp [hgu]) (by intro h; simpa using tangent q (by simpa using h))
  have hq'' : g (e q) ≤ 0 := by simpa using hq'
  have heq : (p : V) + t p • e p - (q + t q • e q) = u + t p • e p - t q • e q := by
    dsimp [u]; abel
  rw [heq]
  have hb : g (u + t p • e p - t q • e q) ≤ ‖u + t p • e p - t q • e q‖ :=
    (le_abs_self _).trans (functional_bound g hg _)
  rw [map_sub, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hgu] at hb
  change ‖u‖ ≤ _
  linarith [mul_nonneg (ht p) hp', mul_nonpos_of_nonneg_of_nonpos (ht q) hq'']

theorem support_at_frontier [FiniteDimensional ℝ V] (P : Finset V) {p : V} (hp : p ∈ P)
    (hP : p ∈ frontier (convexHull ℝ (P : Set V))) :
    ∃ l : V →ₗ[ℝ] ℝ, l ≠ 0 ∧ ∀ q ∈ P, l q ≤ l p := by
  let H := convexHull ℝ (P : Set V)
  have hc : Convex ℝ H := convex_convexHull ..
  have hmem {z : V} (hz : z ∈ P) : z ∈ H := subset_convexHull ℝ _ hz
  by_cases hi : (interior H).Nonempty
  · obtain ⟨f, hf, he⟩ := geometric_hahn_banach_of_nonempty_interior_point hc hP.2 hi
    refine ⟨f.toLinearMap, ?_, fun q hq => he q (hmem hq)⟩
    intro hz; apply hf; ext v; exact LinearMap.congr_fun hz v
  · let S := affineSpan ℝ H
    have hne : S ≠ ⊤ := fun hh => hi (hc.interior_nonempty_iff_affineSpan_eq_top.mpr hh)
    have hsub {z : V} (hz : z ∈ P) : z ∈ S := subset_affineSpan ℝ H (hmem hz)
    have hs : S.direction ≠ ⊤ := fun hh => hne
      ((AffineSubspace.direction_eq_top_iff_of_nonempty ⟨p, hsub hp⟩).mp hh)
    obtain ⟨f, hf, hker⟩ := S.direction.exists_le_ker_of_lt_top (lt_top_iff_ne_top.mpr hs)
    refine ⟨f, hf, fun q hq => ?_⟩
    have hzero : f (q - p) = 0 := hker (S.vsub_mem_direction (hsub hq) (hsub hp))
    rw [map_sub] at hzero
    linarith

omit [NormedSpace ℝ V] in
private theorem contract_tree (Q : Finset V) (f : V → V)
    (hc : ∀ p ∈ Q, ∀ q ∈ Q, ‖f p - f q‖ ≤ ‖p - q‖) (T : WTree V)
    (x y : V) (hn : ∀ p ∈ T.points, p ∈ Q)
    (hr : ∀ p ∈ T.points, ‖f p - y‖ ≤ ‖p - x‖) :
    (T.relabel f).span y ≤ T.span x := by
  induction T generalizing x y with
  | nil => rfl
  | node p L R ihL ihR =>
    have hp := hn p (by simp [WTree.points])
    have hL : ∀ q ∈ L.points, q ∈ Q := fun q hq => hn q (by simp [WTree.points, hq])
    have hR : ∀ q ∈ R.points, q ∈ Q := fun q hq => hn q (by simp [WTree.points, hq])
    exact add_le_add (hr p (by simp [WTree.points])) (max_le_max
      (ihL p (f p) hL (fun q hq => hc q (hL q hq) p hp))
      (ihR p (f p) hR (fun q hq => hc q (hR q hq) p hp)))

omit [NormedSpace ℝ V] in
private theorem inj_of_expand (P : Finset V) (ψ : P → V)
    (hdist : ∀ p q : P, ‖(p : V) - q‖ ≤ ‖ψ p - ψ q‖) : Function.Injective ψ := by
  intro p q hh
  have h := hdist p q
  rw [hh, sub_self, norm_zero, norm_le_zero_iff, sub_eq_zero] at h
  exact Subtype.ext h

theorem pullback_schedule [FiniteDimensional ℝ V] [DecidableEq V] (P : Finset V) (ψ : P → V)
    (hr : ∀ p : P, ‖(p : V)‖ ≤ ‖ψ p‖)
    (hdist : ∀ p q : P, ‖(p : V) - q‖ ≤ ‖ψ p - ψ q‖) {B : ℝ}
    (schedule : ∃ T : WTree V, (∀ q, q ∈ T.points ↔ q ∈ Finset.univ.image ψ) ∧
      T.points.Nodup ∧ T.span 0 ≤ B) :
    ∃ T : WTree V, (∀ p, p ∈ T.points ↔ p ∈ P) ∧ T.points.Nodup ∧ T.span 0 ≤ B := by
  classical
  have inj := inj_of_expand P ψ hdist
  let Q := Finset.univ.image ψ
  have rep {z : V} (hz : z ∈ Q) : ∃ p, ψ p = z := by simpa [Q] using hz
  let f (z : V) : V := if h : ∃ p, ψ p = z then (h.choose : V) else 0
  have inv (p : P) : f (ψ p) = (p : V) := by
    have h : ∃ q, ψ q = ψ p := ⟨p, rfl⟩
    simp only [f, dite_eq_left h]
    exact congrArg Subtype.val (inj h.choose_spec)
  obtain ⟨T, hn, hnd, ht⟩ := schedule
  have inside {p : V} (h : p ∈ T.points) : p ∈ Q := (hn p).mp h
  refine ⟨T.relabel f, ?_, ?_, le_trans (contract_tree Q f ?_ T 0 0 (fun _ => inside) ?_) ht⟩
  · intro p
    rw [WTree.points_relabel, List.mem_map]
    constructor
    · rintro ⟨q, hq, rfl⟩
      obtain ⟨i, rfl⟩ := rep (inside hq)
      rw [inv]; exact i.property
    · intro h
      let i : P := ⟨p, h⟩
      exact ⟨ψ i, (hn _).mpr (Finset.mem_image_of_mem ψ (Finset.mem_univ _)), inv i⟩
  · rw [WTree.points_relabel]
    apply List.Nodup.map_on _ hnd
    intro p hp' q hq he
    obtain ⟨i, rfl⟩ := rep (inside hp')
    obtain ⟨j, rfl⟩ := rep (inside hq)
    rw [inv, inv] at he
    exact congrArg ψ (Subtype.ext he)
  · intro p h q h'
    obtain ⟨i, rfl⟩ := rep h
    obtain ⟨j, rfl⟩ := rep h'
    simpa only [inv] using hdist i j
  · intro p h
    obtain ⟨i, rfl⟩ := rep (inside h)
    simpa only [inv, sub_zero] using hr i

theorem convex_of_boundary [FiniteDimensional ℝ V] (hdim : Module.finrank ℝ V = 2)
    (P : Finset V) (hp : ∀ p ∈ P, ‖p‖ ≤ 1)
    (hfront : ∀ p ∈ P, p ∈ frontier (convexHull ℝ (P : Set V))) {B : ℝ}
    (boundary : ∀ Q : Finset V, (∀ q ∈ Q, ‖q‖ = 1) → Q.card = P.card →
      ∃ T : WTree V, (∀ q, q ∈ T.points ↔ q ∈ Q) ∧ T.points.Nodup ∧ T.span 0 ≤ B) :
    ∃ T : WTree V, (∀ p, p ∈ T.points ↔ p ∈ P) ∧ T.points.Nodup ∧ T.span 0 ≤ B := by
  classical
  obtain ⟨ψ, hu, hd⟩ := expand_to_sphere hdim P hp (fun p h => support_at_frontier P h (hfront p h))
  apply pullback_schedule P ψ (fun p => (hp p p.property).trans_eq (hu p).symm) hd
  apply boundary
  · intro q hq; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hq; exact hu i
  · simp [Finset.card_image_of_injective _ (inj_of_expand P ψ hd)]

theorem convex_disk_le_nine [FiniteDimensional ℝ V] (hdim : Module.finrank ℝ V = 2)
    (P : Finset V) (hp : ∀ p ∈ P, ‖p‖ ≤ 1)
    (hfront : ∀ p ∈ P, p ∈ frontier (convexHull ℝ (P : Set V))) (hn : P.card ≤ 9) :
    ∃ T : WTree V, (∀ p, p ∈ T.points ↔ p ∈ P) ∧ T.points.Nodup ∧ T.span 0 ≤ 1 + bigLambda V :=
  convex_of_boundary hdim P hp hfront (fun Q hu hc => boundary_form_le_nine hdim Q hu (hc ▸ hn))

theorem push_one [FiniteDimensional ℝ V] (hdim : Module.finrank ℝ V = 2)
    (Q : Finset V) {p : V} (hp : p ∈ Q) (hu : ‖p‖ ≤ 1)
    (hfront : p ∈ frontier (convexHull ℝ (Q : Set V))) :
    ∃ z : V, ‖z‖ = 1 ∧ ∀ q ∈ Q, ‖p - q‖ ≤ ‖z - q‖ := by
  obtain ⟨l, hl, hs⟩ := support_at_frontier Q hp hfront
  have rank : Module.finrank ℝ (LinearMap.ker l) = 1 := by
    have := Module.Dual.finrank_ker_add_one_of_ne_zero hl
    omega
  obtain ⟨f, hf, his⟩ := line_functional (LinearMap.ker l) rank
  obtain ⟨e, he, hfe⟩ := outward_direction l hl rank f his
  have hne : e ≠ 0 := by intro h; simp [h] at he
  obtain ⟨t, ht, h1⟩ := ray_sphere p e hu hne
  refine ⟨_, h1, ?_⟩
  intro q hq
  let u := p - q
  have h0 : 0 ≤ l u := by dsimp [u]; rw [map_sub]; exact sub_nonneg.mpr (hs q hq)
  rw [show p + t • e - q = u + t • e by dsimp [u]; abel]
  rcases h0.eq_or_lt with h | h
  · have hh := his u (show u ∈ LinearMap.ker l from h.symm)
    have hfu : f (u + t • e) = f u := by simp [hfe]
    exact hh ▸ (hfu ▸ functional_bound f hf (u + t • e))
  · obtain ⟨g, hg, hgu⟩ := exists_dual_vector'' ℝ u
    have hn' : 0 ≤ g e := outward_sign l f g u e hf hg his h0 he hfe hgu
      (fun hh => (h.ne' hh).elim)
    have hb : g (u + t • e) ≤ ‖u + t • e‖ :=
      (le_abs_self _).trans (functional_bound g hg _)
    rw [map_add, map_smul, smul_eq_mul, hgu] at hb
    change ‖u‖ + t * g e ≤ ‖u + t • e‖ at hb
    change ‖u‖ ≤ _
    linarith [mul_nonneg ht hn']

def HullOnSphere (P : Finset V) : Prop :=
  ∀ p ∈ P, p ∈ frontier (convexHull ℝ (P : Set V)) → ‖p‖ = 1

theorem normalize_hull [FiniteDimensional ℝ V] [DecidableEq V]
    (hdim : Module.finrank ℝ V = 2) (P : Finset V) (hp : ∀ p ∈ P, ‖p‖ ≤ 1) :
    ∃ g : P → V, (∀ i : P, ‖(i : V)‖ ≤ ‖g i‖ ∧ ‖g i‖ ≤ 1) ∧
      (∀ i j : P, ‖(i : V) - j‖ ≤ ‖g i - g j‖) ∧ HullOnSphere (Finset.univ.image g) := by
  classical
  let good (g : P → V) := (∀ i : P, ‖(i : V)‖ ≤ ‖g i‖ ∧ ‖g i‖ ≤ 1) ∧
      (∀ i j : P, ‖(i : V) - j‖ ≤ ‖g i - g j‖)
  let onSphere (g : P → V) := Finset.univ.filter (fun i => ‖g i‖ = 1)
  let K := (Finset.range (P.card + 1)).filter (fun k => ∃ g, good g ∧ (onSphere g).card = k)
  have eligible (g : P → V) (hg : good g) : (onSphere g).card ∈ K := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, g, hg, rfl⟩
    have hs : (onSphere g).card ≤ (Finset.univ : Finset P).card := Finset.card_filter_le ..
    simpa using Nat.lt_succ_of_le hs
  have hK : K.Nonempty := ⟨_, eligible Subtype.val
    ⟨fun i => ⟨le_rfl, hp i i.property⟩, fun _ _ => le_rfl⟩⟩
  obtain ⟨g, hg, hmax⟩ := (Finset.mem_filter.mp (K.max'_mem hK)).2
  obtain ⟨hn, hd⟩ := hg
  refine ⟨g, hn, hd, ?_⟩
  let Q := Finset.univ.image g
  intro z hz hfront
  by_contra hbad
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
  obtain ⟨v, hv, hdist⟩ := push_one hdim Q hz (hn i).2 hfront
  let f := Function.update g i v
  have inQ (a : P) : g a ∈ Q := Finset.mem_image_of_mem g (Finset.mem_univ _)
  have hfg : good f := by
    constructor
    · intro a; by_cases ha : a = i
      · subst a; simpa [f, hv] using hp i i.property
      · simpa [f, ha] using hn a
    · intro a b
      by_cases ha : a = i <;> by_cases hb : b = i
      · subst a; subst b; simp
      · subst a
        simpa [f, hb] using (hd i b).trans (hdist (g b) (inQ b))
      · subst b
        rw [norm_sub_rev (a : V) _, norm_sub_rev (f a) _]
        simpa [f, ha] using (hd i a).trans (hdist (g a) (inQ a))
      · simpa [f, ha, hb] using hd a b
  have sub : onSphere g ⊆ onSphere f := by
    intro j hj
    have hgj := (Finset.mem_filter.mp hj).2
    have hji : j ≠ i := fun h => hbad (h ▸ hgj)
    simpa [onSphere, f, hji] using hgj
  have hnew : i ∈ onSphere f := by simp [onSphere, f, hv]
  have hlt : onSphere g ⊂ onSphere f := Finset.ssubset_iff_subset_ne.mpr
    ⟨sub, fun he => hbad (Finset.mem_filter.mp (he ▸ hnew : i ∈ onSphere g)).2⟩
  have hle := K.le_max' (onSphere f).card (eligible f hfg)
  have := Finset.card_lt_card hlt
  omega

omit [NormedAddCommGroup V] [NormedSpace ℝ V] in

theorem site_nodes (P : Finset V) (T : WTree V) :
    (T.points : Multiset V) = P.val ↔ (∀ p, p ∈ T.points ↔ p ∈ P) ∧ T.points.Nodup := by
  classical
  constructor
  · intro h
    refine ⟨fun p => ?_, ?_⟩
    · change p ∈ (T.points : Multiset V) ↔ _; rw [h]; rfl
    · change (T.points : Multiset V).Nodup; rw [h]; exact P.nodup
  · rintro ⟨hm, hd⟩
    have he : T.points.toFinset = P := by ext p; simpa using hm p
    rw [← he]
    exact (Multiset.dedup_eq_self.mpr (show (T.points : Multiset V).Nodup from hd)).symm

theorem disk_of_hull_on_sphere [FiniteDimensional ℝ V] (hdim : Module.finrank ℝ V = 2)
    (P : Finset V) (hp : ∀ p ∈ P, ‖p‖ ≤ 1) {B : ℝ}
    (normalized : ∀ Q : Finset V, (∀ q ∈ Q, ‖q‖ ≤ 1) → Q.card = P.card → HullOnSphere Q →
      ∃ T : WTree V, (T.points : Multiset V) = Q.val ∧ T.span 0 ≤ B) :
    ∃ T : WTree V, (T.points : Multiset V) = P.val ∧ T.span 0 ≤ B := by
  classical
  obtain ⟨g, hr, hd, hgeom⟩ := normalize_hull hdim P hp
  let Q := Finset.univ.image g
  have hQ (z : V) (hz : z ∈ Q) : ‖z‖ ≤ 1 := by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz; exact (hr i).2
  have hcard : Q.card = P.card := by
    simp [Q, Finset.card_image_of_injective _ (inj_of_expand P g hd)]
  obtain ⟨U, hU, htime⟩ := normalized Q hQ hcard hgeom
  obtain ⟨hm, hnd⟩ := (site_nodes Q U).mp hU
  obtain ⟨T, hm', hnd', ht⟩ := pullback_schedule P g (fun i => (hr i).1) hd ⟨U, hm, hnd, htime⟩
  exact ⟨T, (site_nodes P T).mpr ⟨hm', hnd'⟩, ht⟩

end FreezeTag.Disk
