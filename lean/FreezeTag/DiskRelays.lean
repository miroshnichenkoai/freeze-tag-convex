import FreezeTag.DiskTour
import FreezeTag.DiskPerimeter

open Real Set

noncomputable section

namespace FreezeTag.Disk

variable {V : Type*} [NormedAddCommGroup V]

private theorem prefix_cut (a : V) (xs : List V) {s t : ℝ} (hs : 0 ≤ s)
    (ht : walkLen a xs ≤ s + t) :
    ∃ ys zs : List V, xs = ys ++ zs ∧ walkLen a ys ≤ s ∧
      ∀ q rest, zs = q :: rest → walkLen q rest ≤ t := by
  induction xs generalizing a s with
  | nil => exact ⟨[], [], rfl, hs, by simp⟩
  | cons q qs ih =>
    change ‖q - a‖ + walkLen q qs ≤ s + t at ht
    by_cases h : ‖q - a‖ ≤ s
    · obtain ⟨ys, zs, he, h1, h2⟩ := ih q (s := s - ‖q - a‖) (by linarith) (by linarith)
      exact ⟨q::ys, zs, by simp [he], by simp [walkLen]; linarith, h2⟩
    · exact ⟨[], q::qs, rfl, hs, fun z rest he => by cases he; linarith⟩

private theorem divide_walk {k : ℕ} (workers : Fin k → V) (budgets : Fin k → ℝ)
    (a : V) (xs : List V) (s δ : ℝ) (hs : 0 ≤ s) (hw : ∀ i, 0 ≤ budgets i)
    (jump : ∀ i, ∀ x ∈ xs, ‖x - workers i‖ ≤ δ)
    (ht : walkLen a xs ≤ s + ∑ i, max 0 (budgets i - δ)) :
    ∃ (R : WTree V) (T : Fin k → WTree V),
      (R.points : Multiset V) + ∑ i, ((T i).points : Multiset V) = xs ∧
      R.span a ≤ s ∧ ∀ i, (T i).span (workers i) ≤ budgets i := by
  classical
  induction k generalizing a xs s with
  | zero =>
    exact ⟨chain xs, Fin.elim0, by simp [points_chain], by simpa [span_chain] using ht, fun i => Fin.elim0 i⟩
  | succ k ih =>
    have cap := Finset.sum_nonneg (s := Finset.univ)
      (fun i (_ : i ∈ (Finset.univ : Finset (Fin k))) => le_max_left 0 (budgets i.succ - δ))
    rw [Fin.sum_univ_succ] at ht
    by_cases small : budgets 0 ≤ δ
    · rw [max_eq_left (by linarith : budgets 0 - δ ≤ 0), zero_add] at ht
      obtain ⟨R, T, hm, hR, hT⟩ := ih (fun i => workers i.succ) (fun i => budgets i.succ)
        a xs s hs (fun i => hw _) (fun i => jump _) ht
      refine ⟨R, Fin.cons .nil T, ?_, hR, Fin.cases ?_ (fun i => ?_)⟩
      · simpa only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, WTree.points,
          Multiset.coe_nil, zero_add] using hm
      · simpa [WTree.span] using (hw 0)
      · simpa using hT i
    · rw [max_eq_right (by linarith : 0 ≤ budgets 0 - δ)] at ht
      obtain ⟨ys, zs, he, hmain, hrest⟩ := prefix_cut a xs hs ht
      have hnext : walkLen (workers 0) zs ≤ budgets 0 + ∑ i : Fin k, max 0 (budgets i.succ - δ) := by
        cases zs with
        | nil => simp only [walkLen]; linarith [(hw 0)]
        | cons z zs =>
          have hz := jump 0 z (by simp [he])
          simp only [walkLen]
          linarith [hz, hrest z zs rfl]
      obtain ⟨U, T, hm, hU, hT⟩ := ih (fun i => workers i.succ) (fun i => budgets i.succ)
        (workers 0) zs (budgets 0) (hw 0) (fun i => hw _) (fun i x hx => jump i.succ x (by simp [he, hx])) hnext
      refine ⟨chain ys, Fin.cons U T, ?_, by simpa [span_chain] using hmain, Fin.cases ?_ (fun i => ?_)⟩
      · simp only [points_chain, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, hm, he, Multiset.coe_add]
      · simpa using hU
      · simpa using hT i

theorem team_on_tour_at {k m : ℕ} (p : Fin (k+2) → V) (anchor : Fin (k+2)) (z : V)
    {R s : ℝ} (hs : 0 ≤ s) (d : Fin m → ℝ) (hd : ∀ i, 0 ≤ d i)
    (hp : ∀ i, ‖p i‖ ≤ R) (len : tourLength p ≤ 2*s+∑ i, d i) :
    ∃ (A : WTree V) (T : Fin m → WTree V),
      (A.points : Multiset V) + ∑ i, ((T i).points : Multiset V) = Finset.univ.val.map p ∧
      A.span z ≤ ‖p anchor-z‖+s ∧ ∀ i, (T i).span 0 ≤ R+d i := by
  let f := cyclicAt p anchor
  let xs := (List.range' 1 (k+1)).map f
  obtain ⟨loop, labels, closed, _⟩ := rotated_tour p anchor
  change f (k+2) = f 0 at loop
  change ((f 0 :: xs : List V) : Multiset V) = _ at labels
  change walkLen (f 0) ((List.range' 1 (k+2)).map f) = tourLength p at closed
  have ends : (List.range' 1 (k+2)).map f = xs ++ [f 0] := by
    rw [List.range'_1_concat, List.map_append]
    simp [xs, show 1+(k+1) = k+2 by omega, loop]
  rw [ends] at closed
  have R0 : 0 ≤ R := (norm_nonneg _).trans (hp 0)
  have sum0 : 0 ≤ ∑ i, d i := Finset.sum_nonneg (fun i _ => hd i)
  obtain ⟨ys,zs,cut,forward,back⟩ := split_walk (f 0) (f 0) xs s (s+∑ i, d i) hs
    (by linarith) (by linarith only [len,closed])
  have entry (i : Fin m) (x : V) (hx : x ∈ zs.reverse) : ‖x - (0 : V)‖ ≤ R := by
    have mem : x ∈ ((f 0 :: xs : List V) : Multiset V) := by
      change x ∈ f 0 :: xs
      exact List.mem_cons_of_mem _ (cut ▸ List.mem_append_right _ (List.mem_reverse.mp hx))
    rw [labels] at mem
    obtain ⟨j,_,rfl⟩ := Multiset.mem_map.mp mem
    simpa using hp j
  obtain ⟨B,T,nodes,bs,ts⟩ := divide_walk (fun _ : Fin m => (0 : V)) (fun i => R+d i)
    (f 0) zs.reverse s R hs (fun i => add_nonneg R0 (hd i)) entry (by
      simpa only [add_sub_cancel_left, max_eq_right (hd _)] using back)
  refine ⟨.node (f 0) (chain ys) B,T,?_,?_,ts⟩
  · have rev : (zs.reverse : Multiset V) = zs := Multiset.coe_eq_coe.mpr (List.reverse_perm _)
    change Multiset.cons (f 0) (((chain ys).points : Multiset V) + B.points) + _ = _
    rw [Multiset.cons_add, add_assoc, nodes, rev, points_chain, Multiset.coe_add, ← cut]
    exact labels
  · simp only [WTree.span,span_chain]
    have start : f 0 = p anchor := by simp [f,cyclicAt,Fin.ofNat]
    exact add_le_add (by rw [start]) (max_le forward bs)

theorem team_on_tour {k : ℕ} (p : Fin (k+2) → V) (m : ℕ) {R D : ℝ} (hD : 0 ≤ D)
    (hp : ∀ i, ‖p i‖ ≤ R) (len : tourLength p ≤ (m+2 : ℝ)*D) :
    ∃ (A : WTree V) (T : Fin m → WTree V),
      (A.points : Multiset V) + ∑ i, ((T i).points : Multiset V) = Finset.univ.val.map p ∧
      A.span 0 ≤ R+D ∧ ∀ i, (T i).span 0 ≤ R+D := by
  obtain ⟨A,T,nodes,start,rest⟩ := team_on_tour_at p 0 0 hD (fun _ : Fin m => D)
    (fun _ => hD) hp (by simpa [add_mul,two_mul,add_comm] using len)
  simp only [sub_zero] at start
  exact ⟨A,T,nodes,by linarith [hp 0],rest⟩

private theorem relay_five (a b p c d : V) (rest : List V) (radius δ B : ℝ)
    (root : ‖p‖ ≤ radius)
    (jump : ∀ w ∈ [b, a, c, d], ∀ z ∈ rest, ‖z - w‖ ≤ δ)
    (hl : ‖b - p‖ + ‖a - b‖ ≤ B) (hr : ‖c - p‖ + ‖d - c‖ ≤ B)
    (budget : walkLen d (rest ++ [a]) ≤
      (B - ‖c - p‖ - ‖d - c‖) + (B - ‖b - p‖ - ‖a - b‖) +
      (B - ‖b - p‖ - δ) + (B - ‖b - p‖ - ‖a - b‖ - δ) + (B - ‖c - p‖ - δ) + (B - ‖c - p‖ - ‖d - c‖ - δ)) :
    ∃ T : WTree V, (T.points : Multiset V) = ([a, b, p, c, d] ++ rest : List V) ∧
      T.span 0 ≤ radius + B := by
  let l1 := ‖b - p‖
  let l2 := l1 + ‖a - b‖
  let r1 := ‖c - p‖
  let r2 := r1 + ‖d - c‖
  let workers : Fin 4 → V := ![b, a, c, d]
  let times : Fin 4 → ℝ := ![B - l1, B - l2, B - r1, B - r2]
  have hw (i : Fin 4) : 0 ≤ times i := by
    fin_cases i
    · change 0 ≤ B - ‖b - p‖; linarith [norm_nonneg (a - b)]
    · exact sub_nonneg.mpr hl
    · change 0 ≤ B - ‖c - p‖; linarith [norm_nonneg (d - c)]
    · exact sub_nonneg.mpr hr
  have source (i : Fin 4) : workers i ∈ [b, a, c, d] := by fin_cases i <;> simp [workers]
  have hcaps : (∑ i, (times i - δ)) ≤ ∑ i, max 0 (times i - δ) :=
    Finset.sum_le_sum (fun i _ => le_max_right ..)
  have hc : 0 ≤ ∑ i, max 0 (times i - δ) := Finset.sum_nonneg (fun _ _ => le_max_left ..)
  have total : walkLen d (rest ++ [a]) ≤ (B - r2) + (B - l2 + ∑ i, max 0 (times i - δ)) := by
    rw [Fin.sum_univ_four] at hcaps
    change B - l1 - δ + (B - l2 - δ) + (B - r1 - δ) + (B - r2 - δ) ≤ _ at hcaps
    dsimp [l1, l2, r1, r2] at *; linarith
  obtain ⟨ys, zs, he, hys, hzs⟩ := split_walk d a rest (B - r2) (B - l2 + ∑ i, max 0 (times i - δ))
    (sub_nonneg.mpr hr) (by linarith [show l2 ≤ B from hl]) total
  obtain ⟨R, T, hm, hR, hT⟩ := divide_walk workers times a zs.reverse (B - l2) δ (sub_nonneg.mpr hl)
    hw (fun i z hz => jump _ (source i) z (by rw [he]; exact List.mem_append_right _ (List.mem_reverse.mp hz))) hzs
  let L' := WTree.node a R (T 1)
  let R' := WTree.node d (chain ys) (T 3)
  let U := WTree.node p (.node b L' (T 0)) (.node c R' (T 2))
  refine ⟨U, ?_, ?_⟩
  · have node (p : V) (L R : WTree V) : ((WTree.node p L R).points : Multiset V) =
        {p} + (L.points : Multiset V) + (R.points : Multiset V) := by
      change Multiset.cons p ((L.points : Multiset V) + (R.points : Multiset V)) = _
      rw [← Multiset.singleton_add, add_assoc]
    have hrev : (zs.reverse : Multiset V) = zs := Multiset.coe_eq_coe.mpr (List.reverse_perm zs)
    rw [hrev, Fin.sum_univ_four] at hm
    simp only [U, L', R', node, points_chain, he, ← Multiset.coe_add]
    rw [← hm]
    simp only [← Multiset.cons_coe, ← Multiset.singleton_add, Multiset.coe_nil, add_zero]
    ac_rfl
  · have hL : L'.span b ≤ B - l1 := by
      change ‖a - b‖ + max (R.span a) ((T 1).span a) ≤ _
      have h := hT 1
      change _ ≤ B - l2 at h
      linarith [max_le hR (show (T 1).span a ≤ B - l2 from h)]
    have hRight : R'.span c ≤ B - r1 := by
      change ‖d - c‖ + max ((chain ys).span d) ((T 3).span d) ≤ _
      rw [span_chain]
      have h := hT 3
      change _ ≤ B - r2 at h
      linarith [max_le hys (show (T 3).span d ≤ B - r2 from h)]
    have left := max_le hL (show (T 0).span b ≤ B - l1 from hT 0)
    have right := max_le hRight (show (T 2).span c ≤ B - r1 from hT 2)
    change ‖p - 0‖ + max (‖b - p‖ + _) (‖c - p‖ + _) ≤ _
    rw [sub_zero]
    linarith [root, max_le (by linarith : ‖b - p‖ + max (L'.span b) ((T 0).span b) ≤ B)
      (by linarith : ‖c - p‖ + max (R'.span c) ((T 2).span c) ≤ B)]

def relayStart {n : ℕ} [NeZero n] (p : Fin n → V) (i : Fin n) : ℝ :=
  let d (j : Fin n) := ‖p (j + 1) - p j‖
  d i + 2 * d (i + 1) + 2 * d (i + 2) + d (i + 3)

theorem metric_relay_block {k : ℕ} (p : Fin (k + 5) → V) (radius δ B : ℝ)
    (hp : ∀ i, ‖p i‖ ≤ radius) (diam : ∀ i j, ‖p i - p j‖ ≤ δ) (i : Fin (k + 5))
    (startBudget : relayStart p i ≤ B)
    (totalBudget : tourLength p + relayStart p i ≤ 6 * B - 4 * δ) :
    ∃ T : WTree V, (T.points : Multiset V) = Finset.univ.val.map p ∧ T.span 0 ≤ radius + B := by
  let L := tourLength p
  let d := fun j : Fin (k + 5) => ‖p (j + 1) - p j‖
  let f := cyclicAt p i
  obtain ⟨h0, hnodes, hclosed, hedge⟩ := rotated_tour p i
  change f (k + 5) = f 0 at h0
  change walkLen (f 0) _ = L at hclosed
  change ∀ j : ℕ, ‖f (j + 1) - f j‖ = d (i + Fin.ofNat (k + 5) j) at hedge
  have hcost : ‖f 0 - f 1‖ + 2 * ‖f 1 - f 2‖ + 2 * ‖f 3 - f 2‖ + ‖f 4 - f 3‖ = relayStart p i := by
    rw [norm_sub_rev (f 0) (f 1), norm_sub_rev (f 1) (f 2), hedge 0, hedge 1, hedge 2, hedge 3,
      show Fin.ofNat (k + 5) 0 = 0 by rfl, add_zero]
    rfl
  let rest := (List.range' 5 k).map f
  have hrest : (List.range' 1 (k + 5)).map f = f 1 :: f 2 :: f 3 :: f 4 :: (rest ++ [f 0]) := by
    change f 1 :: f 2 :: f 3 :: f 4 :: ((List.range' 5 (k + 1)).map f) = _
    rw [List.range'_1_concat, List.map_append]
    simp [rest, show 5 + k = k + 5 by omega, h0]
  rw [hrest] at hclosed
  change ‖f 1 - f 0‖ + (‖f 2 - f 1‖ + (‖f 3 - f 2‖ + (‖f 4 - f 3‖ +
      walkLen (f 4) (rest ++ [f 0])))) = L at hclosed
  change (([f 0, f 1, f 2, f 3, f 4] ++ rest : List V) : Multiset V) = _ at hnodes
  have label (z : V) (hz : z ∈ [f 0, f 1, f 2, f 3, f 4] ++ rest) : ∃ j, p j = z := by
    change z ∈ (([f 0, f 1, f 2, f 3, f 4] ++ rest : List V) : Multiset V) at hz
    rw [hnodes] at hz
    obtain ⟨j, _, eq⟩ := Multiset.mem_map.mp hz
    exact ⟨j, eq⟩
  have left : ‖f 1 - f 2‖ + ‖f 0 - f 1‖ ≤ B := by
    linarith [norm_nonneg (f 1 - f 2), norm_nonneg (f 3 - f 2), norm_nonneg (f 4 - f 3)]
  have right : ‖f 3 - f 2‖ + ‖f 4 - f 3‖ ≤ B := by
    linarith [norm_nonneg (f 1 - f 2), norm_nonneg (f 3 - f 2), norm_nonneg (f 0 - f 1)]
  rw [norm_sub_rev (f 1) (f 0), norm_sub_rev (f 2) (f 1)] at hclosed
  obtain ⟨T, nodes, ht⟩ := relay_five (f 0) (f 1) (f 2) (f 3) (f 4) rest radius δ B (hp _)
    (by
      intro w hw z hz
      have hw' : w ∈ [f 0, f 1, f 2, f 3, f 4] ++ rest := by simp at hw ⊢; tauto
      obtain ⟨i, rfl⟩ := label w hw'
      obtain ⟨j, rfl⟩ := label z (List.mem_append_right _ hz)
      exact diam j i) left right (by linarith only [hclosed, totalBudget, hcost])
  exact ⟨T, nodes.trans hnodes, ht⟩

theorem metric_relay_tour {k : ℕ} (p : Fin (k + 5) → V) (radius δ B : ℝ)
    (hp : ∀ i, ‖p i‖ ≤ radius) (diam : ∀ i j, ‖p i - p j‖ ≤ δ)
    (startBudget : 6 * tourLength p / (k + 5 : ℕ) ≤ B)
    (totalBudget : tourLength p + 6 * tourLength p / (k + 5 : ℕ) ≤ 6 * B - 4 * δ) :
    ∃ T : WTree V, (T.points : Multiset V) = Finset.univ.val.map p ∧ T.span 0 ≤ radius + B := by
  let L := tourLength p
  let d := fun j : Fin (k + 5) => ‖p (j + 1) - p j‖
  let cost := fun j : Fin (k + 5) => d j + 2 * d (j + 1) + 2 * d (j + 2) + d (j + 3)
  have shift (j : Fin (k + 5)) : ∑ i, d (i + j) = L := Equiv.sum_comp (Equiv.addRight j) d
  have total : ∑ j, cost j = 6 * L := by
    simp only [cost, Finset.sum_add_distrib, ← Finset.mul_sum, shift]
    change L + 2 * L + 2 * L + L = _; ring
  have hn : (0 : ℝ) < (k + 5 : ℕ) := by positivity
  have hsum : ∑ i, cost i ≤ ∑ _ : Fin (k + 5), 6 * L / (k + 5 : ℕ) := by
    rw [total]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_div_cancel₀ _ (ne_of_gt hn), le_refl]
  obtain ⟨i, _, hi⟩ := Finset.exists_le_of_sum_le (Finset.univ_nonempty (α := Fin (k + 5))) hsum
  exact metric_relay_block p radius δ B hp diam i (hi.trans startBudget)
    ((add_le_add_right hi _).trans totalBudget)

theorem metric_relay_bound {k : ℕ} (p : Fin (k + 5) → V) (radius δ : ℝ)
    (hp : ∀ i, ‖p i‖ ≤ radius) (diam : ∀ i j, ‖p i - p j‖ ≤ δ) :
    let L := tourLength p
    let a := 6 * L / (k + 5 : ℕ)
    ∃ T : WTree V, (T.points : Multiset V) = Finset.univ.val.map p ∧
      T.span 0 ≤ radius + max a ((L + a + 4 * δ) / 6) := by
  dsimp only
  apply metric_relay_tour p radius δ _ hp diam (le_max_left ..)
  linarith [le_max_right (6 * tourLength p / (k + 5 : ℕ))
    ((tourLength p + 6 * tourLength p / (k + 5 : ℕ) + 4 * δ) / 6)]

variable [NormedSpace ℝ V] [FiniteDimensional ℝ V]

theorem relays_on_tour (hdim : Module.finrank ℝ V = 2) {k : ℕ} (hk : 17 ≤ k + 5)
    (e : V ≃ₗ[ℝ] ℂ) (p : Fin (k + 5) → V) (hp : ∀ i, ‖p i‖ ≤ 1) (htour : tourLength p ≤ perimeter e) :
    ∃ T : WTree V, (T.points : Multiset V) = Finset.univ.val.map p ∧ T.span 0 ≤ 1 + bigLambda V := by
  let L := tourLength p
  let B := bigLambda V
  have hn : (17 : ℝ) ≤ (k + 5 : ℕ) := by exact_mod_cast hk
  have hL : 0 ≤ L := Finset.sum_nonneg (s := Finset.univ) (fun i _ => norm_nonneg _)
  have hΛ := two_sqrt_two_le_bigLambda hdim (jamesConst_ge_sqrt_two hdim)
  have hs : (7071 / 5000 : ℝ) ≤ √2 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hper := perimeter_le_lambda_ratio hdim e
  have h8 := perimeter_le_eight hdim (fact1_of_finrank hdim) e
  have hratio : L ≤ 2929 / 1250 * B := by
    change L ≤ perimeter e at htour
    change _ ≤ (8 - 4 * √2) * B at hper
    nlinarith [mul_nonneg (show 0 ≤ B by dsimp [B]; linarith) (sub_nonneg.mpr hs)]
  have avg : 6 * L / (k + 5 : ℕ) ≤ 6 * L / 17 :=
    div_le_div_of_nonneg_left (by positivity) (by norm_num) hn
  apply metric_relay_tour p 1 2 B hp (fun i j => by linarith [norm_sub_le (p i) (p j), hp i, hp j])
  · change 6 * L / (k + 5 : ℕ) ≤ B
    change L ≤ perimeter e at htour
    linarith [avg]
  · change L + 6 * L / (k + 5 : ℕ) ≤ 6 * B - 4 * 2
    dsimp [B] at *
    linarith

theorem sphere_ge_seventeen (hdim : Module.finrank ℝ V = 2) {n : ℕ} (hn : 17 ≤ n)
    (p : Fin n → V) (hp : ∀ i, ‖p i‖ = 1) :
    ∃ T : WTree V, (T.points : Multiset V) = Finset.univ.val.map p ∧ T.span 0 ≤ 1 + bigLambda V := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 5 := ⟨n - 5, by omega⟩
  let e : V ≃ₗ[ℝ] ℂ := LinearEquiv.ofFinrankEq V ℂ (by rw [hdim, Complex.finrank_real_complex])
  obtain ⟨τ, u, _, rep, total⟩ := ordered_chords (by omega : 2 ≤ k + 5) e p
  have he (i : Fin (k + 5)) : p (τ i) = u i := by simpa [hp] using rep i
  have hlen : tourLength (p ∘ τ) ≤ perimeter e := by
    simp only [tourLength, Function.comp_apply, he]; exact total
  obtain ⟨T, hm, ht⟩ := relays_on_tour hdim hn e (p ∘ τ) (fun i => (hp _).le) hlen
  exact ⟨T, by rwa [← Multiset.map_map, Multiset.map_univ_val_equiv] at hm, ht⟩

theorem convex_ge_seventeen (hdim : Module.finrank ℝ V = 2) (P : Finset V) (hn : 17 ≤ P.card)
    (hp : ∀ p ∈ P, ‖p‖ ≤ 1) (hfront : ∀ p ∈ P, p ∈ frontier (convexHull ℝ (P : Set V))) :
    ∃ T : WTree V, (T.points : Multiset V) = P.val ∧ T.span 0 ≤ 1 + bigLambda V := by
  obtain ⟨T, hm, hd, ht⟩ := convex_of_boundary hdim P hp hfront (B := 1 + bigLambda V) (by
    intro Q hu hc
    let τ := Q.equivFin.symm
    obtain ⟨T, hnodes, ht⟩ := sphere_ge_seventeen hdim (hc ▸ hn) (Subtype.val ∘ τ)
      (fun i => hu _ (τ i).property)
    rw [← Multiset.map_map, Multiset.map_univ_val_equiv, Finset.univ_eq_attach, Finset.attach_val,
      Multiset.attach_map_val] at hnodes
    obtain ⟨h1, h2⟩ := (site_nodes Q T).mp hnodes
    exact ⟨T, h1, h2, ht⟩)
  exact ⟨T, (site_nodes P T).mpr ⟨hm, hd⟩, ht⟩

end FreezeTag.Disk
