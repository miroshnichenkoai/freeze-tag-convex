import FreezeTag.DiskConvex
import FreezeTag.DiskEight

open Real Set

noncomputable section

namespace FreezeTag.Disk

variable {V : Type*} [NormedAddCommGroup V]

private theorem walk_back (a b : V) (xs : List V) :
    walkLen b (xs.reverse ++ [a]) = walkLen a (xs ++ [b]) := by
  induction xs generalizing a with
  | nil => simp [walkLen, norm_sub_rev a b]
  | cons q qs ih =>
    rw [List.reverse_cons, walkLen_append b (qs.reverse ++ [q]) [a], ih q]
    simp [walkLen, norm_sub_rev a q, add_comm]

theorem split_walk (a b : V) (xs : List V) (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hlen : walkLen a (xs ++ [b]) ≤ s + t) :
    ∃ ys zs : List V, xs = ys ++ zs ∧ walkLen a ys ≤ s ∧ walkLen b zs.reverse ≤ t := by
  induction xs generalizing a s with
  | nil => exact ⟨[], [], rfl, hs, ht⟩
  | cons q qs ih =>
    change ‖q - a‖ + walkLen q (qs ++ [b]) ≤ s + t at hlen
    by_cases h : ‖q - a‖ ≤ s
    · obtain ⟨ys, zs, he, h1, h2⟩ := ih q (s - ‖q - a‖) (by linarith) (by linarith)
      exact ⟨q::ys, zs, by simp [he], by simp only [walkLen]; linarith, h2⟩
    · exact ⟨[], q::qs, rfl, hs, by rw [List.reverse_cons, walk_back]; linarith⟩

private theorem walk_range (f : ℕ → V) (a m : ℕ) :
    walkLen (f a) ((List.range' (a + 1) m).map f) =
      ∑ j ∈ Finset.range m, ‖f (a + j + 1) - f (a + j)‖ := by
  induction m generalizing a with
  | zero => simp [walkLen]
  | succ m ih =>
    rw [List.range'_succ, List.map_cons, walkLen, ih, Finset.sum_range_succ']
    simp only [Nat.add_zero]
    rw [add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [show a + 1 + i = a + (i + 1) by omega]

def tourLength {k : ℕ} (p : Fin (k + 2) → V) : ℝ := ∑ i, ‖p (i + 1) - p i‖

variable [NormedSpace ℝ V] [FiniteDimensional ℝ V]

omit [NormedSpace ℝ V] [FiniteDimensional ℝ V] in

private theorem sweep_with_helpers (a b : V) (ps xs rest : List V) (s t : ℝ)
    (hlen : ps.length = xs.length) (hp : ∀ p ∈ ps, ‖p‖ ≤ 1) (hx : ∀ x ∈ xs, ‖x‖ ≤ 1)
    (hshort : walkLen a ps ≤ s - 2) (ht : 0 ≤ t)
    (hfull : walkLen a ((ps ++ rest) ++ [b]) ≤ s + t) :
    ∃ L R : WTree V, (L.points : Multiset V) + (R.points : Multiset V) =
      ((ps : Multiset V) + (rest : Multiset V)) + (xs : Multiset V) ∧
      L.span a ≤ s ∧ R.span b ≤ t := by
  induction ps generalizing a s xs with
  | nil =>
    have he : xs = [] := by simpa using hlen.symm
    subst xs
    obtain ⟨ys, zs, rfl, h1, h2⟩ := split_walk a b rest s t
      (by simp only [walkLen] at hshort; linarith) ht (by simpa using hfull)
    have hrev : (zs.reverse : Multiset V) = zs := Multiset.coe_eq_coe.mpr (List.reverse_perm zs)
    exact ⟨chain ys, chain zs.reverse, by simp [points_chain, hrev, ← Multiset.coe_add],
      by simpa [span_chain] using h1, by simpa [span_chain] using h2⟩
  | cons q qs ih =>
    cases xs with
    | nil => simp at hlen
    | cons x xs =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      change ‖q - a‖ + walkLen q qs ≤ s - 2 at hshort
      change ‖q - a‖ + walkLen q ((qs ++ rest) ++ [b]) ≤ s + t at hfull
      obtain ⟨L, R, hm, h1, h2⟩ := ih q xs (s - ‖q - a‖) hlen (fun p h => hp p (by simp [h]))
        (fun p h => hx p (by simp [h])) (by linarith) (by linarith)
      have hd : ‖x - q‖ ≤ s - ‖q - a‖ := by
        linarith [norm_sub_le x q, hp q (by simp), hx x (by simp), walkLen_nonneg q qs]
      refine ⟨.node q L (.node x .nil .nil), R, ?_, ?_, h2⟩
      · change Multiset.cons q ((L.points : Multiset V) + {x}) + (R.points : Multiset V) =
          (Multiset.cons q (qs : Multiset V) + (rest : Multiset V)) +
          Multiset.cons x (xs : Multiset V)
        simp only [← Multiset.singleton_add]
        rw [show {q} + ((L.points : Multiset V) + {x}) + (R.points : Multiset V) =
          {q} + {x} + ((L.points : Multiset V) + (R.points : Multiset V)) by ac_rfl, hm]
        ac_rfl
      · simp only [WTree.span, max_self, add_zero]
        exact add_le_of_le_sub_left (max_le h1 hd)

def tourBlock {k : ℕ} (p : Fin (k + 2) → V) (i : Fin (k + 2)) (m : ℕ) : ℝ :=
  ∑ j ∈ Finset.range m, ‖p ((i + Fin.ofNat (k + 2) j) + 1) - p (i + Fin.ofNat (k + 2) j)‖

def cyclicAt {k : ℕ} (p : Fin (k+2) → V) (i : Fin (k+2)) (j : ℕ) : V :=
  p (i + Fin.ofNat (k+2) j)

omit [NormedSpace ℝ V] [FiniteDimensional ℝ V] in
theorem rotated_tour {k : ℕ} (p : Fin (k+2) → V) (i : Fin (k+2)) :
    let f := cyclicAt p i
    f (k+2) = f 0 ∧ (((List.range' 0 (k+2)).map f : List V) : Multiset V) =
      Finset.univ.val.map p ∧ walkLen (f 0) ((List.range' 1 (k+2)).map f) = tourLength p ∧
      ∀ j : ℕ, ‖f (j+1) - f j‖ =
        ‖p ((i + Fin.ofNat (k+2) j)+1) - p (i + Fin.ofNat (k+2) j)‖ := by
  let d := fun j : Fin (k+2) => ‖p (j+1)-p j‖
  let τ := Equiv.addLeft i
  let g := p ∘ τ
  let f := fun j : ℕ => g (Fin.ofNat (k + 2) j)
  have h0 : f (k + 2) = f 0 := by simp [f, Fin.ofNat]
  have hidx (j : Fin (k + 2)) : Fin.ofNat (k + 2) j.val = j := Fin.ext (Nat.mod_eq_of_lt j.isLt)
  have edge (j : ℕ) : ‖f (j + 1) - f j‖ = d (i + Fin.ofNat (k + 2) j) := by
    have hj : Fin.ofNat (k + 2) (j + 1) = Fin.ofNat (k + 2) j + 1 :=
      (Fin.ofNat_add j (1 : Fin (k + 2))).symm
    change ‖p (i + Fin.ofNat (k + 2) (j + 1)) - p (i + Fin.ofNat (k + 2) j)‖ = _
    rw [hj, ← add_assoc]
  have closed : walkLen (f 0) ((List.range' 1 (k + 2)).map f) = tourLength p := by
    rw [walk_range]; simp only [Nat.zero_add, edge]
    rw [← Fin.sum_univ_eq_sum_range]
    simp only [hidx]
    exact Equiv.sum_comp (Equiv.addLeft i) d
  refine ⟨h0,?_,closed,edge⟩
  have he : (List.range' 0 (k+2)).map f = List.ofFn g := by
    apply List.ext_getElem
    · simp
    · intro j hj hj'
      have h : j < k + 2 := by simpa using hj
      simp only [List.getElem_map, List.getElem_range', List.getElem_ofFn, zero_add, one_mul]
      exact congrArg g (Fin.ext (Nat.mod_eq_of_lt h))
  change ((List.range' 0 (k+2)).map f : Multiset V) = _
  rw [he,← Fin.univ_val_map,← Multiset.map_map,Multiset.map_univ_val_equiv]

omit [FiniteDimensional ℝ V] in

theorem tour_from_block {k : ℕ} (p : Fin (k + 2) → V) (hp : ∀ i, ‖p i‖ ≤ 1)
    (xs : List V) (hx : ∀ x ∈ xs, ‖x‖ ≤ 1) (hcount : xs.length < k + 2)
    (ht : tourLength p ≤ 2 * bigLambda V) (i : Fin (k + 2))
    (hi : tourBlock p i xs.length ≤ bigLambda V - 2) :
    ∃ T : WTree V, (T.points : Multiset V) = Finset.univ.val.map p + (xs : Multiset V) ∧
      T.span 0 ≤ 1 + bigLambda V := by
  let d := fun i : Fin (k + 2) => ‖p (i + 1) - p i‖
  have hD : 0 ≤ bigLambda V := by
    have := Finset.sum_nonneg (s := Finset.univ) (f := d) (fun _ _ => norm_nonneg _)
    change 0 ≤ tourLength p at this
    linarith
  let f := cyclicAt p i
  obtain ⟨h0,hnodes,closed,edge⟩ := rotated_tour p i
  change walkLen (f 0) _ = _ at closed
  change ∀ j : ℕ, ‖f (j+1)-f j‖ = d (i+Fin.ofNat (k+2) j) at edge
  change f (k+2) = f 0 at h0
  let early := (List.range' 1 xs.length).map f
  let rest := (List.range' (1 + xs.length) (k + 1 - xs.length)).map f
  have full : early ++ rest = (List.range' 1 (k + 1)).map f := by
    dsimp [early, rest]
    rw [← List.map_append, List.range'_append_1,
      show xs.length + (k + 1 - xs.length) = k + 1 by omega]
  have labels : ((f 0 :: (early ++ rest) : List V) : Multiset V) = Finset.univ.val.map p := by
    rw [full]; exact hnodes
  have list1 : (List.range' 1 (k + 2)).map f = (early ++ rest) ++ [f 0] := by
    rw [full, List.range'_1_concat, List.map_append]
    simp [show 1 + (k + 1) = k + 2 by omega, h0]
  have short : walkLen (f 0) early ≤ bigLambda V - 2 := by
    dsimp only [early]; rw [walk_range]; simpa only [Nat.zero_add, edge, tourBlock, d] using hi
  obtain ⟨L, R, hm, h1, h2⟩ := sweep_with_helpers (f 0) (f 0) early xs rest
    (bigLambda V) (bigLambda V) (by simp [early])
    (by intro a ha; obtain ⟨j, _, rfl⟩ := List.mem_map.mp ha; exact hp _) hx short (by linarith)
    (by rw [← list1, closed]; linarith)
  refine ⟨.node (f 0) L R, ?_, ?_⟩
  · change Multiset.cons (f 0) ((L.points : Multiset V) + (R.points : Multiset V)) = _
    rw [hm,Multiset.coe_add,← Multiset.cons_add,Multiset.cons_coe,labels]
  · simp only [WTree.span, sub_zero]
    linarith [max_le h1 h2, show ‖f 0‖ ≤ 1 from hp _]

theorem short_tour_with_extras (hdim : Module.finrank ℝ V = 2) {k : ℕ}
    (p : Fin (k + 2) → V) (hp : ∀ i, ‖p i‖ ≤ 1) (xs : List V) (hx : ∀ x ∈ xs, ‖x‖ ≤ 1)
    (hcount : 7 * xs.length ≤ k + 2) (ht : tourLength p ≤ 2 * bigLambda V) :
    ∃ T : WTree V, (T.points : Multiset V) = Finset.univ.val.map p + (xs : Multiset V) ∧
      T.span 0 ≤ 1 + bigLambda V := by
  let d := fun i : Fin (k + 2) => ‖p (i + 1) - p i‖
  let block (i : Fin (k + 2)) := ∑ j ∈ Finset.range xs.length, d (i + Fin.ofNat (k + 2) j)
  have total : ∑ i, block i = xs.length * tourLength p := by
    dsimp only [block]; rw [Finset.sum_comm]
    have shift (j : ℕ) : ∑ i, d (i + Fin.ofNat (k + 2) j) = tourLength p :=
      Equiv.sum_comp (Equiv.addRight (Fin.ofNat (k + 2) j)) d
    simp only [shift, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hD := two_sqrt_two_le_bigLambda hdim (jamesConst_ge_sqrt_two hdim)
  have hs : (14 / 10 : ℝ) ≤ √2 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hc : 7 * (xs.length : ℝ) ≤ (k + 2 : ℕ) := by exact_mod_cast hcount
  have hsum : ∑ i, block i ≤ ∑ _ : Fin (k + 2), (bigLambda V - 2) := by
    rw [total]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    calc
      _ ≤ (xs.length : ℝ) * (2 * bigLambda V) := mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg _)
      _ ≤ (xs.length : ℝ) * (7 * (bigLambda V - 2)) :=
        mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
      _ = (7 * xs.length : ℝ) * (bigLambda V - 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hc (by linarith)
  obtain ⟨i, _, hi⟩ := Finset.exists_le_of_sum_le (Finset.univ_nonempty (α := Fin (k + 2))) hsum
  exact tour_from_block p hp xs hx (by omega) ht i hi

omit [NormedSpace ℝ V] [FiniteDimensional ℝ V] in

private theorem sample_closed {k : ℕ} (f : ℝ → V) {L : ℝ} (hclose : f L = f 0)
    (hlip : ∀ s t, ‖f t - f s‖ ≤ |t - s|) (pos : Fin (k + 2) → V)
    (hon : ∀ i, ∃ t ∈ Icc 0 L, f t = pos i) :
    ∃ τ : Equiv.Perm (Fin (k + 2)), tourLength (pos ∘ τ) ≤ L := by
  choose s hs he using hon
  let τ := Tuple.sort s
  let t := s ∘ τ
  let g := pos ∘ τ
  have monot : Monotone t := Tuple.monotone_sort s
  have hrep (i : Fin (k + 2)) : f (t i) = g i := he _
  have in_time (i : Fin (k + 2)) : t i ∈ Icc 0 L := hs (τ i)
  let last := Fin.last (k + 1)
  have hedge (i : Fin (k + 2)) :
      ‖g (i + 1) - g i‖ ≤ (t (i + 1) - t i) + (if i=last then L else 0) := by
    by_cases h : i=last
    · subst i
      have hh := norm_sub_le_norm_sub_add_norm_sub (g (last + 1)) (f 0) (g last)
      have h1 := hlip 0 (t (last + 1))
      have h2 := hlip (t last) L
      rw [hrep, sub_zero, abs_of_nonneg (in_time _).1] at h1
      rw [hclose, hrep, abs_of_nonneg (sub_nonneg.mpr (in_time _).2)] at h2
      rw [ite_eq_left rfl]; linarith
    · have hlt : i < last := lt_of_le_of_ne (Fin.le_last i) h
      have hi : i ≤ i + 1 := by
        change i.val ≤ (i + 1).val
        rw [Fin.val_add_one_of_lt hlt]
        omega
      have hh := hlip (t i) (t (i + 1))
      simpa only [hrep, ite_eq_right h, add_zero, abs_of_nonneg (sub_nonneg.mpr (monot hi))]
        using hh
  refine ⟨τ, ?_⟩
  have hh := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hedge i)
  have rot : ∑ i, t (i + 1) = ∑ i, t i := Equiv.sum_comp (Equiv.addRight 1) t
  change (∑ i, ‖g (i + 1) - g i‖) ≤ _
  simpa [Finset.sum_add_distrib, Finset.sum_sub_distrib, rot] using hh

theorem short_closed_curve_with_extras (hdim : Module.finrank ℝ V = 2) {k : ℕ}
    (p : Fin (k + 2) → V) (hp : ∀ i, ‖p i‖ ≤ 1) (xs : List V) (hx : ∀ x ∈ xs, ‖x‖ ≤ 1)
    (hcount : 7 * xs.length ≤ k + 2) (f : ℝ → V) {L : ℝ} (hclose : f L = f 0)
    (hlip : ∀ s t, ‖f t - f s‖ ≤ |t - s|) (hL : L ≤ 2 * bigLambda V)
    (hon : ∀ i, ∃ t ∈ Icc 0 L, f t = p i) :
    ∃ T : WTree V, (T.points : Multiset V) = Finset.univ.val.map p + (xs : Multiset V) ∧
      T.span 0 ≤ 1 + bigLambda V := by
  obtain ⟨τ, ht⟩ := sample_closed f hclose hlip p hon
  obtain ⟨T, hm, htime⟩ := short_tour_with_extras hdim (p ∘ τ) (fun i => hp _) xs hx hcount
    (ht.trans hL)
  exact ⟨T, by rwa [← Multiset.map_map, Multiset.map_univ_val_equiv] at hm, htime⟩

theorem sphere_with_extras (hdim : Module.finrank ℝ V = 2) {k : ℕ} (e : V ≃ₗ[ℝ] ℂ)
    (hper : perimeter e ≤ 2 * bigLambda V) (p : Fin (k + 2) → V) (hp : ∀ i, ‖p i‖ = 1)
    (xs : List V) (hx : ∀ x ∈ xs, ‖x‖ ≤ 1) (hcount : 7 * xs.length ≤ k + 2) :
    ∃ T : WTree V, (T.points : Multiset V) = Finset.univ.val.map p + (xs : Multiset V) ∧
      T.span 0 ≤ 1 + bigLambda V := by
  obtain ⟨τ, u, _, rep, total⟩ := ordered_chords (by omega : 2 ≤ k + 2) e p
  have he (i : Fin (k + 2)) : p (τ i) = u i := by simpa only [hp, one_smul] using rep i
  have ht : tourLength (p ∘ τ) ≤ 2 * bigLambda V := by
    simpa only [tourLength, Function.comp_apply, he] using total.trans hper
  obtain ⟨T, hm, htime⟩ := short_tour_with_extras hdim (p ∘ τ) (fun i => (hp _).le) xs hx hcount ht
  exact ⟨T, by rwa [← Multiset.map_map, Multiset.map_univ_val_equiv] at hm, htime⟩

theorem convex_of_short_perimeter (hdim : Module.finrank ℝ V = 2) (e : V ≃ₗ[ℝ] ℂ)
    (hper : perimeter e ≤ 2 * bigLambda V) (P : Finset V) (hp : ∀ p ∈ P, ‖p‖ ≤ 1)
    (hfront : ∀ p ∈ P, p ∈ frontier (convexHull ℝ (P : Set V))) :
    ∃ T : WTree V, (T.points : Multiset V) = P.val ∧ T.span 0 ≤ 1 + bigLambda V := by
  obtain ⟨T, hm, hd, ht⟩ := convex_of_boundary hdim P hp hfront (B := 1 + bigLambda V) (by
    intro Q hu _
    by_cases small : Q.card ≤ 9
    · exact boundary_form_le_nine hdim Q hu small
    have hc : Q.card = (Q.card - 2) + 2 := by omega
    let τ := (Q.equivFinOfCardEq hc).symm
    let p := Subtype.val ∘ τ
    obtain ⟨T, hmm, ht⟩ := sphere_with_extras hdim e hper p (fun i => hu _ (τ i).property)
      [] (by simp) (by simp)
    have hQ : Finset.univ.val.map p = Q.val := by
      dsimp only [p]; rw [← Multiset.map_map, Multiset.map_univ_val_equiv, Finset.univ_eq_attach]
      exact Multiset.attach_map_val _
    have hnodes : (T.points : Multiset V) = Q.val := by simpa [hQ] using hmm
    obtain ⟨h1, h2⟩ := (site_nodes Q T).mp hnodes
    exact ⟨T, h1, h2, ht⟩)
  exact ⟨T, (site_nodes P T).mpr ⟨hm, hd⟩, ht⟩

theorem triangle_perimeter (a b c : V) (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (hc : ‖c‖ ≤ 1) :
    ‖b - a‖ + ‖c - b‖ + ‖a - c‖ ≤ 2 * bigLambda V := by
  have tri (p q r : V) : ‖p - q‖ ≤ ‖p + r‖ + ‖q + r‖ := by
    simpa only [add_sub_add_right_eq_sub] using norm_sub_le (p + r) (q + r)
  have h1 := tri b a c
  have h2 := tri c b a
  have h3 := tri a c b
  rw [add_comm a c] at h1
  rw [add_comm c a, add_comm b a] at h2
  rw [add_comm c b] at h3
  linarith [le_bigLambda hb ha, le_bigLambda hc hb, le_bigLambda ha hc,
    show ‖b + a‖ = ‖a + b‖ by rw [add_comm], show ‖c + b‖ = ‖b + c‖ by rw [add_comm],
    show ‖c + a‖ = ‖a + c‖ by rw [add_comm]]

private def HasWalk (a b : V) (D : ℝ) (S : Set V) : Prop :=
  ∃ f : ℝ → V, f 0 = a ∧ f D = b ∧ (∀ s t, ‖f t - f s‖ ≤ |t - s|) ∧
    ∀ x ∈ S, ∃ t ∈ Icc 0 D, f t = x

omit [FiniteDimensional ℝ V] in
private theorem segment_walk (a b : V) : HasWalk a b ‖b - a‖ (segment ℝ a b) := by
  let d := ‖b - a‖
  let u := d⁻¹ • (b - a)
  have he : d • u = b - a := by
    by_cases h : d = 0
    · have hba : b - a = 0 := norm_eq_zero.mp h
      rw [h, zero_smul, hba]
    · simp [u, smul_smul, h]
  have hu : ‖u‖ ≤ 1 := by
    by_cases h : d = 0
    · simp [u, h]
    · dsimp [u]; rw [norm_smul, Real.norm_of_nonneg (by dsimp [d]; positivity)]
      exact (inv_mul_cancel₀ h).le
  refine ⟨fun t => a + t • u, by simp, by change a + d • u = b; rw [he]; abel, ?_, ?_⟩
  · intro s t
    rw [add_sub_add_left_eq_sub, ← sub_smul, norm_smul, Real.norm_eq_abs]
    simpa using mul_le_mul_of_nonneg_left hu (abs_nonneg (t - s))
  · intro x hx
    rw [segment_eq_image'] at hx
    obtain ⟨s, hs, rfl⟩ := hx
    refine ⟨s * d, ⟨mul_nonneg hs.1 (norm_nonneg _), ?_⟩, ?_⟩
    · simpa using mul_le_mul_of_nonneg_right hs.2 (norm_nonneg (b - a))
    · change a + (s * d) • u = a + s • (b - a)
      rw [← smul_smul, he]

omit [NormedSpace ℝ V] [FiniteDimensional ℝ V] in
private theorem join_walk {a b c : V} {D E : ℝ} (hd : 0 ≤ D) (he : 0 ≤ E)
    {S U : Set V} (hs : HasWalk a b D S) (hu : HasWalk b c E U) :
    HasWalk a c (D + E) (S ∪ U) := by
  obtain ⟨f, h0, h1, hf, hS⟩ := hs
  obtain ⟨g, g0, g1, hg, hU⟩ := hu
  let path := fun t => if t ≤ D then f t else g (t - D)
  have left {t : ℝ} (h : t ≤ D) : path t = f t := ite_eq_left h
  have right {t : ℝ} (h : D ≤ t) : path t = g (t - D) := by
    rcases h.eq_or_lt with rfl | h
    · simp [path, h1, g0]
    · exact ite_eq_right (not_le.mpr h)
  have directed (s t : ℝ) (hst : s ≤ t) : ‖path t - path s‖ ≤ t - s := by
    by_cases ht : t ≤ D
    · rw [left ht, left (hst.trans ht)]
      simpa [abs_of_nonneg (sub_nonneg.mpr hst)] using hf s t
    by_cases hd' : D ≤ s
    · rw [right (hd'.trans hst), right hd']
      simpa [sub_sub_sub_cancel_right, abs_of_nonneg (sub_nonneg.mpr hst)] using hg (s - D) (t - D)
    · rw [right (le_of_not_ge ht), left (le_of_not_ge hd')]
      have hl := hf s D
      have hr := hg 0 (t - D)
      rw [h1, abs_of_nonneg (by linarith)] at hl
      rw [g0, sub_zero, abs_of_nonneg (by linarith)] at hr
      linarith [norm_sub_le_norm_sub_add_norm_sub (g (t - D)) b (f s)]
  refine ⟨path, (left hd).trans h0, ?_, ?_, ?_⟩
  · rw [right (by linarith), add_sub_cancel_left, g1]
  · intro s t
    rcases le_total s t with h | h
    · exact (directed s t h).trans (le_abs_self _)
    · rw [norm_sub_rev, abs_sub_comm]; exact (directed t s h).trans (le_abs_self _)
  · intro x hx
    rcases hx with hx | hx
    · obtain ⟨t, ht, htx⟩ := hS x hx
      exact ⟨t, ⟨ht.1, by linarith [ht.2]⟩, (left ht.2).trans htx⟩
    · obtain ⟨t, ht, htx⟩ := hU x hx
      refine ⟨D + t, ⟨by linarith [ht.1], by linarith [ht.2]⟩, ?_⟩
      rw [right (by linarith [ht.1]), add_sub_cancel_left, htx]

theorem triangle_sides_with_extras (hdim : Module.finrank ℝ V = 2) {k : ℕ}
    (a b c : V) (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (hc : ‖c‖ ≤ 1)
    (p : Fin (k + 2) → V) (hp : ∀ i, ‖p i‖ ≤ 1)
    (hside : ∀ i, p i ∈ segment ℝ a b ∪ segment ℝ b c ∪ segment ℝ c a)
    (xs : List V) (hx : ∀ x ∈ xs, ‖x‖ ≤ 1) (hcount : 7 * xs.length ≤ k + 2) :
    ∃ T : WTree V, (T.points : Multiset V) = Finset.univ.val.map p + (xs : Multiset V) ∧
      T.span 0 ≤ 1 + bigLambda V := by
  have w := join_walk (add_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)
    (join_walk (norm_nonneg _) (norm_nonneg _) (segment_walk a b) (segment_walk b c))
    (segment_walk c a)
  obtain ⟨f, h0, h1, hf, wall⟩ := w
  exact short_closed_curve_with_extras hdim p hp xs hx hcount f (h1.trans h0.symm) hf
    (triangle_perimeter a b c ha hb hc) (fun i => wall (p i) (hside i))

theorem four_boundary_perimeter (e : V ≃ₗ[ℝ] ℂ) {a b c d : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    (hcd : c ≤ d) (hda : d ≤ a + 2 * π) :
    ‖circlePt e b - circlePt e a‖ + ‖circlePt e c - circlePt e b‖ +
      ‖circlePt e d - circlePt e c‖ + ‖circlePt e a - circlePt e d‖ ≤ 2 * bigLambda V := by
  let A := circlePt e a
  let B := circlePt e b
  let C := circlePt e c
  let D := circlePt e d
  change ‖B - A‖ + ‖C - B‖ + ‖D - C‖ + ‖A - D‖ ≤ _
  have half (s : ℝ) : circlePt e (s - π) = -circlePt e s := by
    have := circlePt_add_pi e (s - π)
    rw [sub_add_cancel] at this
    rw [this, neg_neg]
  have first : ‖D - A‖ + ‖C - B‖ ≤ ‖B + A‖ + ‖D + C‖ ∨
      ‖A - B‖ + ‖D - C‖ ≤ ‖C + B‖ + ‖A + D‖ := by
    have negsub (u v : V) : ‖-u - v‖ = ‖u + v‖ := by
      rw [show -u - v = -(u + v) by abel, norm_neg]
    rcases le_total c (a + π) with hc | hc <;> rcases le_total d (b + π) with hd | hd
    · left
      have hh := (quadrilateral e (hab.trans (hbc.trans hcd)) hd
        (show b + π ≤ c + π by linarith) (by linarith : c + π ≤ a + 2 * π)).1
      rw [circlePt_add_pi, circlePt_add_pi] at hh
      change ‖D - A‖ + ‖-C - -B‖ ≤ ‖-B - A‖ + ‖-C - D‖ at hh
      simpa only [neg_sub_neg, norm_sub_rev B C, negsub, add_comm C D] using hh
    · right
      have hh := (quadrilateral e (a := b) (show b ≤ d - π by linarith)
        (show d - π ≤ c + π by linarith) (show c + π ≤ a + 2 * π by linarith) (by linarith)).2
      rw [half, circlePt_add_pi, circlePt_add_two_pi] at hh
      change ‖-C - -D‖ + ‖A - B‖ ≤ ‖-C - B‖ + ‖A - -D‖ at hh
      simpa only [neg_sub_neg, negsub, sub_neg_eq_add, show -C + D = D - C by abel,
        add_comm ‖D - C‖ ‖A - B‖] using hh
    · right
      have hh := (quadrilateral e (a := b) (show b ≤ a + 2 * π by linarith)
        (show a + 2 * π ≤ c + π by linarith) (show c + π ≤ d + π by linarith) (by linarith)).1
      rw [circlePt_add_two_pi, circlePt_add_pi, circlePt_add_pi] at hh
      change ‖A - B‖ + ‖-D - -C‖ ≤ ‖-C - B‖ + ‖-D - A‖ at hh
      simpa only [neg_sub_neg, norm_sub_rev C D, negsub, add_comm D A] using hh
    · left
      have hh := (quadrilateral e (show a ≤ c - π by linarith) (show c - π ≤ b + π by linarith)
        hd hda).2
      rw [half, circlePt_add_pi] at hh
      change ‖-B - -C‖ + ‖D - A‖ ≤ ‖-B - A‖ + ‖D - -C‖ at hh
      simpa only [neg_sub_neg, negsub, sub_neg_eq_add, show -B + C = C - B by abel,
        add_comm ‖C - B‖ ‖D - A‖] using hh
  have side (s t : ℝ) := le_bigLambda (norm_circlePt e s).le (norm_circlePt e t).le
  rcases first with hh | hh
  · have h1 : ‖B + A‖ + ‖B - A‖ ≤ bigLambda V := side b a
    have h2 : ‖D + C‖ + ‖D - C‖ ≤ bigLambda V := side d c
    linarith [norm_sub_rev A D]
  · have h1 : ‖C + B‖ + ‖C - B‖ ≤ bigLambda V := side c b
    have h2 : ‖A + D‖ + ‖A - D‖ ≤ bigLambda V := side a d
    linarith [norm_sub_rev A B]

theorem quadrilateral_sides_with_extras (hdim : Module.finrank ℝ V = 2) {k : ℕ}
    (e : V ≃ₗ[ℝ] ℂ) {a b c d : ℝ} (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) (hda : d ≤ a + 2 * π)
    (p : Fin (k + 2) → V) (hp : ∀ i, ‖p i‖ ≤ 1) (xs : List V) (hx : ∀ x ∈ xs, ‖x‖ ≤ 1)
    (hcount : 7 * xs.length ≤ k + 2)
    (hside : ∀ i, p i ∈ segment ℝ (circlePt e a) (circlePt e b) ∪
      segment ℝ (circlePt e b) (circlePt e c) ∪ segment ℝ (circlePt e c) (circlePt e d) ∪
      segment ℝ (circlePt e d) (circlePt e a)) :
    ∃ T : WTree V, (T.points : Multiset V) = Finset.univ.val.map p + (xs : Multiset V) ∧
      T.span 0 ≤ 1 + bigLambda V := by
  let A := circlePt e a
  let B := circlePt e b
  let C := circlePt e c
  let D := circlePt e d
  have w := join_walk (add_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _))
    (norm_nonneg _) (join_walk (add_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)
      (join_walk (norm_nonneg _) (norm_nonneg _) (segment_walk A B) (segment_walk B C))
      (segment_walk C D)) (segment_walk D A)
  obtain ⟨f, h0, h1, hf, wall⟩ := w
  exact short_closed_curve_with_extras hdim p hp xs hx hcount f (h1.trans h0.symm) hf
    (four_boundary_perimeter e hab hbc hcd hda) (fun i => wall (p i) (hside i))

end FreezeTag.Disk
