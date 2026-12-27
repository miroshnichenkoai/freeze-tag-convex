import FreezeTag.ArcGeom
import FreezeTag.DiskSectors
import FreezeTag.DiskPair

open Real Set

noncomputable section

namespace FreezeTag.Disk

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

private def pick {X : Type*} (keep : Bool) (x : X) : List X :=
  if keep then [x] else []

omit [NormedSpace ℝ V] in

theorem tree_for_three (xs : List V) (A : V) {M : ℝ} (hM : 0 ≤ M) (hlen : xs.length ≤ 3)
    (one : ∀ p ∈ xs, ‖p - A‖ ≤ M)
    (two : ∀ p ∈ xs, ∀ q ∈ xs, min ‖p - A‖ ‖q - A‖ + ‖q - p‖ ≤ M) :
    ∃ T : WTree V, (T.points : Multiset V) = xs ∧ T.span A ≤ M := by
  classical
  by_cases hn : xs.toFinset.Nonempty
  · obtain ⟨p, hp, hmin⟩ := Finset.exists_min_image _ (fun z => ‖z - A‖) hn
    have hm : p ∈ xs := List.mem_toFinset.mp hp
    have hperm := List.perm_cons_erase hm
    have he : ∀ q ∈ xs.erase p, ‖p - A‖ + ‖q - p‖ ≤ M := by
      intro q hq
      have hh := List.mem_of_mem_erase hq
      simpa only [min_eq_left (hmin q (List.mem_toFinset.mpr hh))] using two p hm q hh
    have hlen' : (xs.erase p).length ≤ 2 := by rw [List.length_erase_of_mem hm]; omega
    have hsingle := one p hm
    generalize h : xs.erase p = ys at he hperm hlen'
    cases ys with
    | nil =>
      exact ⟨.node p .nil .nil, Multiset.coe_eq_coe.mpr hperm.symm,
        by simpa [WTree.span] using hsingle⟩
    | cons q qs =>
      have hq := he q (by simp)
      cases qs with
      | nil =>
        exact ⟨.node p (.node q .nil .nil) .nil, Multiset.coe_eq_coe.mpr hperm.symm,
          by simpa [WTree.span, max_eq_left (norm_nonneg _)] using hq⟩
      | cons z zs =>
        have hz := he z (by simp)
        have hnil : zs = [] := by simpa using hlen'
        subst zs
        refine ⟨.node p (.node q .nil .nil) (.node z .nil .nil),
          Multiset.coe_eq_coe.mpr hperm.symm, ?_⟩
        simp only [WTree.span, max_self, add_zero]
        exact add_le_of_le_sub_left (max_le (by linarith) (by linarith))
  · have hh : xs = [] := by simpa using hn
    exact ⟨.nil, by simp [hh, WTree.points], hM⟩

private theorem half_selected [FiniteDimensional ℝ V] (e : V ≃ₗ[ℝ] ℂ)
    {a b c d r s t : ℝ} (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) (hd : d ≤ a + π)
    (hr : r ∈ Icc 0 1) (hs : s ∈ Icc 0 1) (ht : t ∈ Icc 0 1) (i j k : Bool) :
    ∃ T : WTree V, (T.points : Multiset V) =
      (pick i (r • circlePt e b) ++ pick j (s • circlePt e c) ++
        pick k (t • circlePt e d) : List V) ∧ T.span (circlePt e a) ≤ bigLambda V := by
  let A := circlePt e a
  let U := r • circlePt e b
  let Q := s • circlePt e c
  let R := t • circlePt e d
  let xs := pick i U ++ pick j Q ++ pick k R
  have hA := norm_circlePt e a
  have h2 : (2 : ℝ) ≤ bigLambda V := by
    have h := le_bigLambda hA.le hA.le
    rw [← two_smul ℝ _, norm_smul, hA] at h; norm_num at h; exact h
  have sites (z : V) (hz : z ∈ xs) : z = U ∨ z = Q ∨ z = R := by
    cases i <;> cases j <;> cases k <;> simp_all [xs, pick] <;> tauto
  have single (x h : ℝ) (hh : h ∈ Icc 0 1) : ‖h • circlePt e x - A‖ ≤ bigLambda V := by
    have he := norm_sub_le (h • circlePt e x) A
    rw [norm_smul, Real.norm_of_nonneg hh.1, norm_circlePt, mul_one, show ‖A‖ = 1 from hA] at he
    linarith [hh.2]
  have one (z : V) (hz : z ∈ xs) : ‖z - A‖ ≤ bigLambda V := by
    rcases sites z hz with rfl | rfl | rfl
    · exact single b r hr
    · exact single c s hs
    · exact single d t ht
  have hUQ : min ‖U - A‖ ‖Q - A‖ + ‖Q - U‖ ≤ bigLambda V :=
    half_pair e hab hbc (hcd.trans hd) hr hs
  have hUR : min ‖U - A‖ ‖R - A‖ + ‖R - U‖ ≤ bigLambda V :=
    half_pair e hab (hbc.trans hcd) hd hr ht
  have hQR : min ‖Q - A‖ ‖R - A‖ + ‖R - Q‖ ≤ bigLambda V :=
    half_pair e (hab.trans hbc) hcd hd hs ht
  apply tree_for_three xs A (by linarith)
    (by cases i <;> cases j <;> cases k <;> simp [xs, pick]) one
  intro x hx y hy
  have hsingle := one x hx
  rcases sites x hx with rfl | rfl | rfl <;> rcases sites y hy with rfl | rfl | rfl <;>
    first | assumption | simpa only [sub_self, norm_zero, add_zero, min_self] using hsingle |
      simpa only [min_comm ‖Q - A‖ ‖U - A‖, norm_sub_rev U Q] using hUQ |
      simpa only [min_comm ‖R - A‖ ‖U - A‖, norm_sub_rev U R] using hUR |
      simpa only [min_comm ‖R - A‖ ‖Q - A‖, norm_sub_rev Q R] using hQR

private theorem balanced_seven (θ : ℕ → ℝ) (hmono : Monotone θ)
    (hper : ∀ i, θ (i + 7) = θ i + 2 * π) :
    ∃ i, θ (i + 3) ≤ θ i + π ∧ θ i + π ≤ θ (i + 4) := by
  by_contra! h
  let S := fun j => θ (j + 3) ≤ θ j + π
  have flip (j : ℕ) : S (j + 4) ↔ ¬S j := by
    change θ (j + 4 + 3) ≤ θ (j + 4) + π ↔ ¬θ (j + 3) ≤ θ j + π
    rw [show j + 4 + 3 = j + 7 by omega, hper]
    constructor
    · intro hj hs
      linarith [h j hs]
    · intro hj
      linarith [hmono (show j + 3 ≤ j + 4 by omega)]
  have period (j : ℕ) : S (j + 7) ↔ S j := by
    dsimp [S]
    rw [show j + 7 + 3 = j + 3 + 7 by omega, hper, hper]
    constructor <;> intro hj <;> linarith
  have h28 : S 28 ↔ S 0 := (period 21).trans ((period 14).trans ((period 7).trans (period 0)))
  have f0 := flip 0
  have f1 := flip 4
  have f2 := flip 8
  have f3 := flip 12
  have f4 := flip 16
  have f5 := flip 20
  have f6 := flip 24
  norm_num only at f0 f1 f2 f3 f4 f5 f6
  tauto

theorem angular_order {n : ℕ} [NeZero n] [FiniteDimensional ℝ V] (e : V ≃ₗ[ℝ] ℂ) (pos : Fin n → V) :
    ∃ (θ : ℕ → ℝ) (σ : Equiv.Perm (Fin n)), Monotone θ ∧
      (∀ j, θ (j + n) = θ j + 2 * π) ∧
      ∀ j : ℕ, pos (σ (Fin.ofNat n j)) = ‖pos (σ (Fin.ofNat n j))‖ • circlePt e (θ j) := by
  have hn := NeZero.pos n
  choose t ht he using fun j => exists_polar e (pos j)
  let σ := Tuple.sort t
  let θ := fun j : ℕ => t (σ (Fin.ofNat n j)) + (j / n : ℕ) * (2 * π)
  have periodic (j : ℕ) : θ (j + n) = θ j + 2 * π := by
    have hi : Fin.ofNat n (j + n) = Fin.ofNat n j := by apply Fin.ext; simp [Fin.ofNat]
    dsimp only [θ]
    rw [hi]
    simp [Nat.add_div_right, hn, add_mul, add_assoc]
  refine ⟨θ, σ, monotone_nat_of_le_succ (fun j => ?_), periodic, ?_⟩
  · have hcast (m : ℕ) : ((Fin.ofNat n m) : ℕ) = m % n := rfl
    have hrem := Nat.mod_lt j hn
    by_cases h : j % n + 1 < n
    · have hm : (j + 1) % n = j % n + 1 := by rw [← Nat.mod_add_mod j n 1, Nat.mod_eq_of_lt h]
      have hnz : ¬ n ∣ j + 1 := fun hd => by have := Nat.mod_eq_zero_of_dvd hd; omega
      have hle : (Fin.ofNat n j) ≤ (Fin.ofNat n (j + 1)) := by
        change ((Fin.ofNat n j) : ℕ) ≤ ((Fin.ofNat n (j + 1)) : ℕ)
        rw [hcast, hcast]; omega
      have hh := Tuple.monotone_sort t hle
      change t (σ (Fin.ofNat n j)) ≤ t (σ (Fin.ofNat n (j + 1))) at hh
      simp only [θ, Nat.succ_div_of_not_dvd hnz]
      linarith
    · have heq : j % n + 1 = n := by omega
      have hm : (j + 1) % n = 0 := by rw [← Nat.mod_add_mod j n 1, heq, Nat.mod_self]
      have hu := (ht (σ (Fin.ofNat n j))).2
      have hl := (ht (σ (Fin.ofNat n (j + 1)))).1
      simp only [θ, Nat.succ_div_of_mod_eq_zero hm, Nat.cast_add, Nat.cast_one, add_mul]
      linarith
  · intro j
    have rep (k : ℕ) (u : ℝ) : circlePt e (u + k * (2 * π)) = circlePt e u := by
      induction k with
      | zero => simp
      | succ k ih => simpa [Nat.cast_succ, add_mul, ← add_assoc, circlePt_add_two_pi] using ih
    simpa [θ, rep] using he (σ (Fin.ofNat n j))

omit [NormedSpace ℝ V] in

theorem move_start (T : WTree V) (x y : V) :
    T.span x ≤ ‖y - x‖ + T.span y := by
  cases T with
  | nil => simp [WTree.span]
  | node z L R =>
    simp only [WTree.span]
    linarith [norm_sub_le_norm_sub_add_norm_sub z y x]

private theorem seven_select [FiniteDimensional ℝ V] (hdim : Module.finrank ℝ V = 2)
    (pos : Fin 7 → V) (hpos : ∀ j, ‖pos j‖ ≤ 1) :
    ∃ root : Fin 7, ∀ S : Finset (Fin 7), root ∈ S →
      ∃ T : WTree V, (T.points : Multiset V) = S.val.map pos ∧
        T.span 0 ≤ 1 + bigLambda V := by
  classical
  let e : V ≃ₗ[ℝ] ℂ := LinearEquiv.ofFinrankEq V ℂ (by rw [hdim, Complex.finrank_real_complex])
  obtain ⟨θ, σ, hm, hp, he⟩ := angular_order e pos
  obtain ⟨i, hleft, hright⟩ := balanced_seven θ hm hp
  let idx := fun k : ℕ => σ (Fin.ofNat 7 (i + k))
  let p := fun k => pos (idx k)
  refine ⟨idx 0, ?_⟩
  intro S hroot
  let keep := fun k => decide (idx k ∈ S)
  let t := fun k : ℕ => θ (i + k)
  have mono : Monotone t := fun _ _ h => hm (Nat.add_le_add_left h i)
  have hrep (k : ℕ) : p k = ‖p k‖ • circlePt e (t k) := he _
  have hr (k : ℕ) : ‖p k‖ ∈ Icc 0 1 := ⟨norm_nonneg _, hpos _⟩
  have hpi : t 7 = t 0 + 2 * π := by simpa [t] using hp i
  have hl : t 3 ≤ t 0 + π := hleft
  have hh : t 7 - π ≤ t 4 := by dsimp [t] at *; linarith
  obtain ⟨L, hL, htL⟩ := half_selected e (mono (show 0 ≤ 1 by decide))
    (mono (show 1 ≤ 2 by decide)) (mono (show 2 ≤ 3 by decide)) hl
    (hr 1) (hr 2) (hr 3) (keep 1) (keep 2) (keep 3)
  rw [← hrep 1, ← hrep 2, ← hrep 3] at hL
  obtain ⟨R, hR, htR⟩ := half_selected (e.trans conjL) (neg_le_neg (mono (show 6 ≤ 7 by decide)))
    (neg_le_neg (mono (show 5 ≤ 6 by decide))) (neg_le_neg (mono (show 4 ≤ 5 by decide)))
    (by linarith) (hr 6) (hr 5) (hr 4) (keep 6) (keep 5) (keep 4)
  simp only [circlePt_conj, neg_neg] at hR htR
  rw [← hrep 6, ← hrep 5, ← hrep 4] at hR
  rw [hpi, circlePt_add_two_pi] at htR
  let A := circlePt e (t 0)
  have hrad : ‖A - p 0‖ = 1 - ‖p 0‖ := by
    have sub : A - p 0 = (1 - ‖p 0‖) • A := by rw [sub_smul, one_smul, ← hrep 0]
    rw [sub, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr (hr 0).2), norm_circlePt, mul_one]
  refine ⟨.node (p 0) L R, ?_, ?_⟩
  · have all (j : Fin 7) : (([j, j+1, j+2, j+3, j+6, j+5, j+4] : List (Fin 7)) :
        Multiset (Fin 7)) = Finset.univ.val := by decide +revert +kernel
    have hi (k : ℕ) : Fin.ofNat 7 (i + k) = Fin.ofNat 7 i + Fin.ofNat 7 k := by
      apply Fin.ext
      exact Nat.add_mod i k 7
    have hall : (([idx 0, idx 1, idx 2, idx 3, idx 6, idx 5, idx 4] : List (Fin 7)) :
        Multiset (Fin 7)) = Finset.univ.val := by
      dsimp only [idx]
      simp only [hi, add_zero]
      exact (congrArg (Multiset.map σ) (all (Fin.ofNat 7 i))).trans
        (Multiset.map_univ_val_equiv σ)
    let labels := [idx 0, idx 1, idx 2, idx 3, idx 6, idx 5, idx 4]
    have hfilter : Finset.univ.filter (· ∈ S) = S := by ext; simp
    have hsel : (((labels.filter (· ∈ S)).map pos : List V) : Multiset V) = S.val.map pos := by
      change ((Multiset.filter (· ∈ S) (labels : Multiset (Fin 7))).map pos) = _
      rw [hall]
      exact congrArg (fun X : Finset (Fin 7) => X.val.map pos) hfilter
    have gather (xs : List (Fin 7)) : (xs.filter (· ∈ S)).map pos =
        xs.flatMap (fun j => pick (decide (j ∈ S)) (pos j)) := by
      induction xs with
      | nil => rfl
      | cons j js ih => by_cases hj : j ∈ S <;> simp [hj, pick, ih]
    change Multiset.cons (p 0) ((L.points : Multiset V) + (R.points : Multiset V)) = _
    rw [hL, hR, Multiset.coe_add, Multiset.cons_coe, ← hsel, gather]
    have first : pick (decide (idx 0 ∈ S)) (pos (idx 0)) = [p 0] := by simp [pick, hroot, p]
    simp only [labels, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      first, List.cons_append, List.nil_append, List.append_assoc, p, keep]
  · simp only [WTree.span, sub_zero]
    apply add_le_of_le_sub_left
    apply max_le
    · linarith [move_start L (p 0) A]
    · linarith [move_start R (p 0) A]

theorem disk_le_seven [FiniteDimensional ℝ V] (hdim : Module.finrank ℝ V = 2)
    {n : ℕ} (hn : n ≤ 7) (pos : Fin n → V) (hpos : ∀ i, ‖pos i‖ ≤ 1) :
    ∃ T : WTree V, (T.points : Multiset V) = Finset.univ.val.map pos ∧
      T.span 0 ≤ 1 + bigLambda V := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn0
  · exact ⟨.nil, by simp [WTree.points], by
      simp only [WTree.span]; linarith [two_le_bigLambda hdim]⟩
  let f (j : Fin 7) : Fin n := ⟨j.val % n, Nat.mod_lt _ hn0⟩
  obtain ⟨r, hr⟩ := seven_select hdim (pos ∘ f) (fun j => hpos (f j))
  let g (j : Fin n) : Fin 7 := if j = f r then r else ⟨j.val, lt_of_lt_of_le j.isLt hn⟩
  have inv (j : Fin n) : f (g j) = j := by
    by_cases hj : j = f r
    · simp [g, hj]
    · apply Fin.ext
      simp [g, hj, f, Nat.mod_eq_of_lt j.isLt]
  let emb : Fin n ↪ Fin 7 := ⟨g, Function.LeftInverse.injective inv⟩
  let S := Finset.univ.map emb
  have hroot : r ∈ S := Finset.mem_map.mpr ⟨f r, Finset.mem_univ _, by simp [emb, g]⟩
  obtain ⟨T, hT, ht⟩ := hr S hroot
  exact ⟨T, by
    rw [hT, Finset.map_val, Multiset.map_map]
    congr 1
    funext j
    exact congrArg pos (inv j), ht⟩

theorem all_iff_remaining [FiniteDimensional ℝ V] (hdim : Module.finrank ℝ V = 2) :
    (∀ n, DiskBound V n) ↔ ∀ n, 8 ≤ n → n ≤ 700 → DiskBound V n := by
  constructor
  · exact fun h n _ _ => h n
  · intro h
    apply (all_iff_through_700 hdim).mpr
    intro n hn
    by_cases h7 : n ≤ 7
    · exact fun pos hpos => disk_le_seven hdim h7 pos hpos
    exact h n (by omega) hn

end FreezeTag.Disk
