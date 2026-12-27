import FreezeTag.DiskRelays
import FreezeTag.DiskSharp

open Real Set

noncomputable section

namespace FreezeTag.Disk

private def circ (L a b : ℝ) : ℝ := min |a - b| (L-|a - b|)
private def forward (L a b : ℝ) : ℝ := if b < a then L + b - a else b - a

private theorem circ_comm (L a b : ℝ) : circ L a b = circ L b a := by
  simp only [circ, abs_sub_comm a b]

private theorem at_root (L a b : ℝ) (ha : a ∈ Icc 0 L) (hb : b ∈ Icc 0 L) :
    forward L a b ∈ Icc 0 L ∧ circ L a b = min (forward L a b) (L - forward L a b) := by
  dsimp only [forward, circ]
  split
  · rename_i h
    rw [abs_of_nonneg (by linarith), show L - (L + b - a) = a - b by ring, min_comm (L + b - a)]
    refine ⟨⟨by linarith [hb.1, ha.2], by linarith⟩, ?_⟩
    rw [show L - (a - b) = L + b - a by ring]
  · rename_i h
    rw [abs_of_nonpos (by linarith), neg_sub]
    exact ⟨⟨by linarith, by linarith [ha.1, hb.2]⟩, rfl⟩

private theorem difference_bounds (L a b c : ℝ) (hb : b ∈ Icc 0 L) (hc : c ∈ Icc 0 L) :
    circ L b c ≤ |forward L a b - forward L a c| := by
  dsimp only [forward, circ]
  split <;> split
  · rw [show L + b - a - (L + c - a) = b - c by ring]; exact min_le_left ..
  · rw [abs_of_nonpos (by linarith : b - c ≤ 0), abs_of_nonneg (by linarith [hb.1, hc.2] :
      0 ≤ L + b - a - (c - a))]
    exact (min_le_right ..).trans_eq (by ring)
  · rw [abs_of_nonneg (by linarith : 0 ≤ b - c), abs_of_nonpos (by linarith [hb.2, hc.1] :
      b - a - (L + c - a) ≤ 0)]
    exact (min_le_right ..).trans_eq (by ring)
  · rw [show b - a - (c - a) = b - c by ring]; exact min_le_left ..

private theorem neighbors_or_equal_far {ι : Type*} [DecidableEq ι] (P : Finset ι)
    (N F : ι → Finset ι) (hN : ∀ i, N i ⊆ P) (hF : ∀ i, F i ⊆ P)
    (self : ∀ i ∈ P, i ∈ N i) (symm : ∀ i ∈ P, ∀ j ∈ F i, i ∈ F j)
    (clique : ∀ i ∈ P, ∀ j ∈ F i, F i ⊆ N j)
    (pair : ∃ i ∈ P, 2 ≤ (N i).card) :
    (∃ i ∈ P, (F i).card < (N i).card) ∨
    ∃ i ∈ P, ∃ j ∈ N i, j ≠ i ∧ F i = F j := by
  classical
  by_cases solved : ∃ i ∈ P, (F i).card < (N i).card
  · exact Or.inl solved
  push Not at solved
  obtain ⟨k, hk, hk2⟩ := pair
  obtain ⟨p, hp, hmax⟩ := Finset.exists_max_image P (fun z => (N z).card) ⟨k, hk⟩
  let m := (N p).card
  have hm : 2 ≤ m := hk2.trans (hmax _ hk)
  have same (i : ι) (hi : i ∈ P) (hc : m ≤ (N i).card) (j : ι) (hj : j ∈ F i) :
      F i = N j ∧ (N j).card = m := by
    have hsub := clique i hi j hj
    have hjp := hF i hj
    have lower := hc.trans (solved i hi)
    have upper := hmax j hjp
    have hle := Finset.card_le_card hsub
    exact ⟨Finset.eq_of_subset_of_card_le hsub (upper.trans lower), le_antisymm upper (lower.trans hle)⟩
  have hfp : (F p).Nonempty := Finset.card_pos.mp (by have := solved p hp; change 2 ≤ (N p).card at hm; omega)
  obtain ⟨v, hv⟩ := hfp
  have hvp := hF p hv
  obtain ⟨hV, hVm⟩ := same p hp le_rfl v hv
  obtain ⟨hU, _⟩ := same v hvp hVm.ge p (symm p hp v hv)
  have hother : ((N p).erase p).Nonempty := by
    apply Finset.card_pos.mp
    rw [Finset.card_erase_of_mem (self p hp)]
    change 2 ≤ (N p).card at hm; omega
  obtain ⟨q, hq⟩ := hother
  obtain ⟨hne, hqp⟩ := Finset.mem_erase.mp hq
  have hqv : q ∈ F v := hU ▸ hqp
  obtain ⟨_, hqm⟩ := same v hvp hVm.ge q hqv
  obtain ⟨hEq, _⟩ := same q (hN p hqp) hqm.ge v (symm v hvp q hqv)
  exact Or.inr ⟨p, hp, q, hqp, hne, hV.trans hEq.symm⟩

variable {V : Type*} [NormedAddCommGroup V]

theorem ordered_relay_chain {ι : Type*} (pos : ι → V) (clock : ι → ℝ)
    (job : ι → WTree V) (P : Finset ι) (z : V) (start deadline : ℝ) (ht : start ≤ deadline)
    (hz : ∀ i ∈ P, ‖pos i - z‖ ≤ clock i - start)
    (hedge : ∀ i ∈ P, ∀ j ∈ P, clock i ≤ clock j → ‖pos j - pos i‖ ≤ clock j - clock i)
    (budget : ∀ i ∈ P, clock i + (job i).span (pos i) ≤ deadline) :
    ∃ T : WTree V, (T.points : Multiset V) =
      (P.val.map pos) + ∑ i ∈ P, ((job i).points : Multiset V) ∧ T.span z ≤ deadline - start := by
  classical
  induction P using Finset.strongInduction generalizing z start with
  | H P ih =>
    rcases P.eq_empty_or_nonempty with rfl | h
    · exact ⟨.nil, by simp [WTree.points], sub_nonneg.mpr ht⟩
    obtain ⟨q, hq, hmin⟩ := Finset.exists_min_image P clock h
    have sub : P.erase q ⊂ P := Finset.erase_ssubset hq
    have hb := budget q hq
    have hqD : clock q ≤ deadline := by linarith [tree_span_nonnegative (job q) (pos q)]
    obtain ⟨R, hR, hrt⟩ := ih (P.erase q) sub (pos q) (clock q) hqD
      (fun j hj => hedge q hq _ (sub.subset hj) (hmin _ (sub.subset hj)))
      (fun _ hi _ hj => hedge _ (sub.subset hi) _ (sub.subset hj))
      (fun _ hi => budget _ (sub.subset hi))
    refine ⟨.node (pos q) R (job q), ?_, ?_⟩
    · change Multiset.cons (pos q) ((R.points : Multiset V) + ((job q).points : Multiset V)) = _
      rw [hR, ← Finset.add_sum_erase P (fun i => ((job i).points : Multiset V)) hq]
      have he : Multiset.cons (pos q) ((P.erase q).val.map pos) = P.val.map pos :=
        (Multiset.map_cons ..).symm.trans (congrArg (Multiset.map pos) (Multiset.cons_erase hq))
      rw [← he, ← Multiset.singleton_add, ← Multiset.singleton_add]; ac_rfl
    · simp only [WTree.span]; linarith [hz q hq, max_le hrt (by linarith : (job q).span (pos q) ≤ deadline - clock q)]

variable [NormedSpace ℝ V]

private theorem window_schedule {ι : Type*} (P : Finset ι)
    (pos : ι → V) (R δ : ℝ) (hδ : 0 ≤ δ) (hp : ∀ j ∈ P, ‖pos j‖ ≤ R)
    (diam : ∀ i ∈ P, ∀ j ∈ P, ‖pos j - pos i‖ ≤ δ) (p : ι) (hpm : p ∈ P)
    (s : ι → ℝ) (L D : ℝ) (hD : 0 ≤ D) (hs : ∀ j ∈ P, s j ∈ Icc 0 L) (hroot : s p = 0)
    (metric : ∀ i ∈ P, ∀ j ∈ P, ‖pos j - pos i‖ ≤ |s j - s i|)
    (startDist : ∀ j ∈ P, ‖pos j - pos p‖ ≤ min (s j) (L - s j))
    (F : Finset ι) (hfar : ∀ j, j ∈ F ↔ j ∈ P ∧ D < min (s j) (L - s j))
    (g : ι → ι) (helper : ∀ j ∈ F, g j ∈ P ∧ g j ≠ p ∧ min (s (g j)) (L - s (g j)) ≤ D - δ)
    (cover : ∀ i ∈ F, ∀ j ∈ F, g i = g j →
      |s j - s i| ≤ D - δ - min (s (g i)) (L - s (g i))) :
    ∃ T : WTree V, (T.points : Multiset V) = P.val.map pos ∧ T.span 0 ≤ R + D := by
  classical
  let W := (P.erase p) \ F
  let d := fun j => min (s j) (L - s j)
  let cell := fun j => F.filter (fun i => g i = j)
  have sub : W ⊆ P := fun i hi => Finset.mem_of_mem_erase (Finset.mem_sdiff.mp hi).1
  have hW (j : ι) (hj : j ∈ W) : d j ≤ D := by
    by_contra! h
    exact (Finset.mem_sdiff.mp hj).2 ((hfar _).mpr ⟨sub hj, h⟩)
  have trace (j : ι) : ∃ T : WTree V, (T.points : Multiset V) = (cell j).val.map pos ∧
      (j ∈ W → T.span (pos j) ≤ D - d j) := by
    rcases (cell j).eq_empty_or_nonempty with h | h
    · exact ⟨.nil, by simp [h, WTree.points], fun hj => sub_nonneg.mpr (hW _ hj)⟩
    obtain ⟨q, hq, hmin⟩ := Finset.exists_min_image _ s h
    have hmem {i} (hi : i ∈ cell j) : i ∈ F := (Finset.mem_filter.mp hi).1
    have he {i} (hi : i ∈ cell j) : g i = j := (Finset.mem_filter.mp hi).2
    have hP' {i} (hi : i ∈ cell j) : i ∈ P := ((hfar i).mp (hmem hi)).1
    have hdu : d j ≤ D - δ := he hq ▸ (helper q (hmem hq)).2.2
    have width (i : ι) (hi : i ∈ cell j) : s i ≤ s q + (D - δ - d j) := by
      have hh := cover q (hmem hq) i (hmem hi) ((he hq).trans (he hi).symm)
      rw [he hq, abs_of_nonneg (sub_nonneg.mpr (hmin _ hi))] at hh
      dsimp [d]; linarith
    obtain ⟨T, hm, ht⟩ := ordered_relay_chain pos s (fun _ => .nil) ((cell j).erase q) (pos q)
      (s q) (s q + (D - δ - d j)) (by linarith)
      (fun i hi => by
        have hci := Finset.mem_of_mem_erase hi
        simpa only [abs_of_nonneg (sub_nonneg.mpr (hmin _ hci))] using metric q (hP' hq) i (hP' hci))
      (fun i hi k hk hle => by
        simpa only [abs_of_nonneg (sub_nonneg.mpr hle)] using metric i (hP' (Finset.mem_of_mem_erase hi)) k (hP' (Finset.mem_of_mem_erase hk)))
      (fun i hi => by simpa [WTree.span] using width i (Finset.mem_of_mem_erase hi))
    refine ⟨.node (pos q) T .nil, ?_, fun hj => ?_⟩
    · simp only [WTree.points, List.append_nil] at *
      change Multiset.cons (pos q) (T.points : Multiset V) = _
      simp at hm
      rw [hm, ← Multiset.map_cons]
      exact congrArg (Multiset.map pos) (Multiset.cons_erase hq)
    · have hhop := diam j (sub hj) q (hP' hq)
      simp only [WTree.span, max_eq_left (tree_span_nonnegative T (pos q))]
      linarith [hp q (hP' hq), hp j (sub hj)]
  choose T hnodes htime using trace
  let A := W.filter (fun j => s j ≤ L / 2)
  let B := W.filter (fun j => ¬s j ≤ L / 2)
  have side (S : Finset ι) (hsub : S ⊆ W) (t : ι → ℝ) (he : ∀ j ∈ S, t j = d j)
      (hdist : ∀ i ∈ S, ∀ j ∈ S, t i ≤ t j → ‖pos j - pos i‖ ≤ t j - t i) :
      ∃ U : WTree V, (U.points : Multiset V) =
        S.val.map pos + ∑ j ∈ S, ((T j).points : Multiset V) ∧ U.span (pos p) ≤ D := by
    simpa only [sub_zero] using ordered_relay_chain pos t T S (pos p) 0 D hD
      (fun i hi => by rw [he i hi, sub_zero]; exact startDist i (sub (hsub hi)))
      hdist (fun i hi => by linarith [he i hi, htime i (hsub hi)])
  obtain ⟨U, hU, hu⟩ := side A (Finset.filter_subset ..) s (by
    intro i hi; exact (min_eq_left (by linarith [(Finset.mem_filter.mp hi).2] : s i ≤ L - s i)).symm)
    (fun i hi j hj hle => by
      simpa only [abs_of_nonneg (sub_nonneg.mpr hle)] using metric i (sub (Finset.mem_filter.mp hi).1) j (sub (Finset.mem_filter.mp hj).1))
  obtain ⟨Z, hZ, hz⟩ := side B (Finset.filter_subset ..) (fun j => L - s j) (by
    intro i hi; exact (min_eq_right (by have := (Finset.mem_filter.mp hi).2; change ¬s i ≤ L / 2 at this; linarith : L - s i ≤ s i)).symm)
    (fun i hi j hj hle => by
      have hh := metric i (sub (Finset.mem_filter.mp hi).1) j (sub (Finset.mem_filter.mp hj).1)
      rw [abs_of_nonpos (by linarith)] at hh
      linarith)
  have maps (i : ι) (hi : i ∈ F) : g i ∈ W := by
    obtain ⟨h1, h2, h3⟩ := helper i hi
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨h2, h1⟩, fun hf => by
      have := ((hfar _).mp hf).2; linarith⟩
  have hsum := sum_fiber_nodes W pos F g maps T (fun j _ => hnodes j)
  have hdAB : Disjoint A B := Finset.disjoint_left.mpr (fun _ ha hb =>
    (Finset.mem_filter.mp hb).2 (Finset.mem_filter.mp ha).2)
  have hab : A ∪ B = W := by
    ext i; simp only [A, B, Finset.mem_union, Finset.mem_filter]; tauto
  have hfsub : F ⊆ P.erase p := by
    intro j hj
    obtain ⟨hh, hj'⟩ := (hfar j).mp hj
    refine Finset.mem_erase.mpr ⟨?_, hh⟩
    rintro rfl; rw [hroot] at hj'; linarith [min_le_left (0 : ℝ) (L - 0)]
  have split : W.val + F.val = (P.erase p).val := tsub_add_cancel_of_le (Finset.val_le_iff.mpr hfsub)
  have hv : A.val + B.val = W.val := Multiset.filter_add_not _ _
  refine ⟨.node (pos p) U Z, ?_, ?_⟩
  · change Multiset.cons (pos p) ((U.points : Multiset V) + (Z.points : Multiset V)) = _
    rw [hU, hZ, add_add_add_comm, ← Multiset.map_add, hv, ← Finset.sum_union hdAB, hab, hsum,
      ← Multiset.map_add, split, ← Multiset.map_cons]
    exact congrArg (Multiset.map pos) (Multiset.cons_erase hpm)
  · simp only [WTree.span, sub_zero]
    linarith [max_le hu hz, hp p hpm]

private theorem circle_jobs {ι : Type*} (pos : ι → V) (P : Finset ι) (D L R δ : ℝ) (hδ : 0 ≤ δ)
    (hu : ∀ i ∈ P, ‖pos i‖ ≤ R) (diam : ∀ i ∈ P, ∀ j ∈ P, ‖pos j - pos i‖ ≤ δ) (s : ι → ℝ) (hs : ∀ i, s i ∈ Icc 0 L)
    (distance : ∀ i ∈ P, ∀ j ∈ P, ‖pos j - pos i‖ ≤ circ L (s i) (s j))
    (hL : 0 ≤ L) (hD : δ ≤ D) (hper : L ≤ 3 * D - δ)
    (pair : ∃ i ∈ P, 2 ≤ (P.filter (fun j => circ L (s i) (s j) ≤ D - δ)).card) :
    ∃ T : WTree V, (T.points : Multiset V) = P.val.map pos ∧ T.span 0 ≤ R + D := by
  classical
  let r := D - δ
  let N := fun i => P.filter (fun j => circ L (s i) (s j) ≤ r)
  let F := fun i => P.filter (fun j => D < circ L (s i) (s j))
  have hr : 0 ≤ r := sub_nonneg.mpr hD
  have win : L - 2 * D ≤ r := by dsimp [r]; linarith
  have self (i : ι) (hi : i ∈ P) : i ∈ N i := by
    simpa [N, circ, min_eq_left hL, hr] using hi
  have symm (i : ι) (hi : i ∈ P) (j : ι) (hj : j ∈ F i) : i ∈ F j :=
    Finset.mem_filter.mpr ⟨hi, circ_comm L (s i) (s j) ▸ (Finset.mem_filter.mp hj).2⟩
  have farpos (i j : ι) (hj : j ∈ F i) :
      D < forward L (s i) (s j) ∧ forward L (s i) (s j) < L - D := by
    have hh := (Finset.mem_filter.mp hj).2
    change D < circ L (s i) (s j) at hh
    rw [(at_root L _ _ (hs i) (hs j)).2, lt_min_iff] at hh
    exact ⟨hh.1, by linarith [hh.2]⟩
  have clique (i : ι) (_ : i ∈ P) (j : ι) (hj : j ∈ F i) : F i ⊆ N j := by
    intro k hk
    have h1 := farpos i j hj
    have h2 := farpos i k hk
    apply Finset.mem_filter.mpr
    refine ⟨(Finset.mem_filter.mp hk).1, (difference_bounds L (s i) _ _ (hs j) (hs k)).trans ?_⟩
    rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have usePlan (p : ι) (hp : p ∈ P) (g : ι → ι)
      (maps : ∀ i ∈ F p, g i ∈ (N p).erase p)
      (cover : ∀ i ∈ F p, ∀ j ∈ F p, g i = g j →
        |forward L (s p) (s j) - forward L (s p) (s i)| ≤ r - circ L (s p) (s (g i))) :
      ∃ T : WTree V, (T.points : Multiset V) = P.val.map pos ∧ T.span 0 ≤ R + D := by
    let t := fun j => forward L (s p) (s j)
    have dist (i : ι) : circ L (s p) (s i) = min (t i) (L - t i) :=
      (at_root L _ _ (hs p) (hs i)).2
    apply window_schedule P pos R δ hδ hu diam p hp t L D (by linarith)
      (fun i _ => (at_root L _ _ (hs p) (hs i)).1) (by simp [t, forward])
      (fun i hi j hj => (distance i hi j hj).trans (by
        rw [abs_sub_comm]; exact difference_bounds L (s p) _ _ (hs i) (hs j)))
      (fun j hj => (distance p hp j hj).trans_eq (dist j)) (F p)
      (fun j => by simp only [F, Finset.mem_filter, dist]) g
    · intro i hi
      obtain ⟨hne, hn'⟩ := Finset.mem_erase.mp (maps i hi)
      obtain ⟨hin, hclose⟩ := Finset.mem_filter.mp hn'
      exact ⟨hin, hne, (dist _ ▸ hclose)⟩
    · intro i hi j hj he
      simpa only [← dist] using cover i hi j hj he
  rcases neighbors_or_equal_far P N F (fun _ => Finset.filter_subset ..)
    (fun _ => Finset.filter_subset ..) self symm clique pair with ⟨p, hp, hcard⟩ | ⟨p, hp, q, hq, hne, hEq⟩
  · have hc : Fintype.card (F p) ≤ Fintype.card ((N p).erase p) := by
      simp only [Fintype.card_coe, Finset.card_erase_of_mem (self p hp)]; omega
    obtain ⟨emb⟩ := Function.Embedding.nonempty_of_card_le hc
    let g (j : ι) : ι := if h : j ∈ F p then (emb ⟨j, h⟩).val else p
    have hg (j : ι) (hj : j ∈ F p) : g j = (emb ⟨j, hj⟩).val := by simp [g, hj]
    apply usePlan p hp g (fun j hj => hg j hj ▸ (emb ⟨j, hj⟩).property)
    intro i hi j hj he
    rw [hg i hi, hg j hj] at he
    have eq : i = j := congrArg Subtype.val (emb.injective (Subtype.ext he))
    subst j
    rw [sub_self, abs_zero]
    have hn' := Finset.mem_of_mem_erase (emb ⟨i, hi⟩).property
    rw [hg i hi]; exact sub_nonneg.mpr (Finset.mem_filter.mp hn').2
  · apply usePlan p hp (fun _ => q) (fun _ _ => Finset.mem_erase.mpr ⟨hne, hq⟩)
    intro i hi j hj _
    let t := fun z => forward L (s p) (s z)
    have hq' := (Finset.mem_filter.mp hq).2
    change circ L (s p) (s q) ≤ r at hq'
    have hdist : circ L (s p) (s q) = min (t q) (L - t q) := (at_root L _ _ (hs p) (hs q)).2
    obtain ⟨hi1, hi2⟩ := farpos p i hi
    obtain ⟨hj1, hj2⟩ := farpos p j hj
    change D < t i at hi1; change t i < L - D at hi2
    change D < t j at hj1; change t j < L - D at hj2
    have reach (x : ι) (h : x ∈ F p) : D < |t q - t x| :=
      (show D < circ L (s q) (s x) from (Finset.mem_filter.mp (hEq ▸ h : x ∈ F q)).2).trans_le
        (difference_bounds L (s p) _ _ (hs q) (hs x))
    have h1 := reach i hi; have h2 := reach j hj
    change |t j - t i| ≤ _
    rw [hdist] at hq' ⊢
    have rd : r ≤ D := by dsimp [r]; linarith
    rcases le_total (t q) (L - t q) with h | h
    · rw [min_eq_left h] at hq' ⊢
      rw [abs_of_nonpos (by linarith)] at h1 h2
      rw [abs_le]; constructor <;> linarith
    · rw [min_eq_right h] at hq' ⊢
      rw [abs_of_nonneg (by linarith)] at h1 h2
      rw [abs_le]; constructor <;> linarith

theorem sphere_of_window_width {ι : Type*} [FiniteDimensional ℝ V]
    (hdim : Module.finrank ℝ V = 2) (e : V ≃ₗ[ℝ] ℂ) (pos : ι → V) (P : Finset ι)
    (hu : ∀ i ∈ P, ‖pos i‖ = 1) (hn : 9 ≤ P.card)
    (hper : perimeter e ≤ 3 * bigLambda V - 2) :
    ∃ T : WTree V, (T.points : Multiset V) = P.val.map pos ∧ T.span 0 ≤ 1 + bigLambda V := by
  classical
  let L := perimeter e
  let D := bigLambda V
  let r := D - 2
  let C := disk_coordinates e
  let s := fun i => C.coordinate (pos i)
  let N := fun i => P.filter (fun j => circ L (s i) (s j) ≤ r)
  have hs (i : ι) : s i ∈ Icc 0 L := C.bounds _
  have hD := two_sqrt_two_le_bigLambda hdim (jamesConst_ge_sqrt_two hdim)
  have hsqrt : (14 / 10 : ℝ) ≤ √2 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hr : 0 ≤ r := by dsimp [r, D]; linarith
  have hL : 0 ≤ L := by linarith [perimeter_ge_six hdim e]
  have hcut : L / 8 ≤ r := by dsimp [L, r, D] at *; linarith
  have distance (i : ι) (hi : i ∈ P) (j : ι) (hj : j ∈ P) :
      ‖pos j - pos i‖ ≤ circ L (s i) (s j) := by
    have H (k : ι) (hk : k ∈ P) : C.direction (pos k) = pos k := by
      simpa only [hu k hk, one_smul] using (C.polar (pos k)).symm
    obtain ⟨h1, h2⟩ := C.chord (pos i) (pos j)
    rw [H i hi, H j hj, abs_sub_comm] at h1 h2
    exact le_min h1 h2
  apply circle_jobs pos P D L 1 2 (by norm_num) (fun i hi => (hu i hi).le)
    (fun i hi j hj => by linarith [norm_sub_le (pos j) (pos i), hu i hi, hu j hj]) s hs distance hL
    (by dsimp [D]; linarith) hper
  choose f hf cell using fun i => interval_cell (w := L / 8) (hs i).1 8 (by decide)
    ((hs i).2.trans_eq (by push_cast; ring))
  obtain ⟨j, _, hm⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (fun i (_ : i ∈ P) => Finset.mem_range.mpr (hf i))
    (by rw [Finset.card_range]; omega : (Finset.range 8).card * 1 < P.card)
  let A := P.filter (fun i => f i = j)
  change 1 < A.card at hm
  obtain ⟨i, hi⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
  have hsub : A ⊆ (P.filter (fun j => circ L (s i) (s j) ≤ r)) := by
    intro k hk
    obtain ⟨hki, he⟩ := Finset.mem_filter.mp hk
    have h1 := cell i
    have h2 := cell k
    rw [(Finset.mem_filter.mp hi).2] at h1
    rw [he] at h2
    apply Finset.mem_filter.mpr
    refine ⟨hki, (min_le_left ..).trans ?_⟩
    change |s i - s k| ≤ r
    rw [abs_le]; constructor <;> nlinarith [h1.1, h1.2, h2.1, h2.2]
  exact ⟨i, (Finset.mem_filter.mp hi).1, hm.trans_le (Finset.card_le_card hsub)⟩

private theorem polygon_chart {k : ℕ} (p : Fin (k + 2) → V) :
    ∃ s : Fin (k + 2) → ℝ, (∀ i, s i ∈ Icc 0 (tourLength p)) ∧
      (∀ i j, ‖p j - p i‖ ≤ circ (tourLength p) (s i) (s j)) ∧
      (∀ i, circ (tourLength p) (s i) (s (i + 1)) ≤ ‖p (i + 1) - p i‖) := by
  let f (j : ℕ) := p (Fin.ofNat (k + 2) j)
  let d (j : ℕ) := ‖f (j + 1) - f j‖
  let S (j : ℕ) := ∑ m ∈ Finset.range j, d m
  have id' (i : Fin (k + 2)) : f i.val = p i :=
    congrArg p (Fin.ext (Nat.mod_eq_of_lt i.isLt))
  have step (i : Fin (k + 2)) : f (i.val + 1) = p (i + 1) := by
    change p (Fin.ofNat (k + 2) (i.val + 1)) = _
    have hs : Fin.ofNat (k + 2) (i.val + 1) = Fin.ofNat (k + 2) i.val + 1 :=
      (Fin.ofNat_add i.val (1 : Fin (k + 2))).symm
    rw [hs, show Fin.ofNat (k + 2) i.val = i from Fin.ext (Nat.mod_eq_of_lt i.isLt)]
  have full : S (k + 2) = tourLength p := by
    dsimp only [S]; rw [← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl (fun i _ => by dsimp only [d]; rw [step, id'])
  have monot : Monotone S := monotone_nat_of_le_succ (fun i => by
    dsimp only [S]; rw [Finset.sum_range_succ]; linarith [show 0 ≤ d i from norm_nonneg _])
  have chord {a b : ℕ} (h : a ≤ b) : ‖f a - f b‖ ≤ S b - S a := by
    have hh := dist_le_Ico_sum_dist f h
    simp only [dist_eq_norm] at hh
    have hsum : ∑ j ∈ Finset.Ico a b, ‖f j - f (j + 1)‖ = ∑ j ∈ Finset.Ico a b, d j :=
      Finset.sum_congr rfl (fun j _ => norm_sub_rev ..)
    rw [hsum] at hh
    dsimp only [S]; rw [← Finset.sum_range_add_sum_Ico d h]; linarith
  have f0 : f (k + 2) = f 0 := by simp [f, Fin.ofNat]
  have zero : S 0 = 0 := by simp [S]
  have order (i j : Fin (k + 2)) (h : i ≤ j) :
      ‖p j - p i‖ ≤ circ (tourLength p) (S i.val) (S j.val) := by
    have hs := monot (show i.val ≤ j.val from h)
    unfold circ; rw [abs_of_nonpos (by linarith)]
    have hi := chord (Nat.zero_le i.val)
    have hj := chord j.isLt.le
    have hmiddle := chord (show i.val ≤ j.val from h)
    rw [id', id', norm_sub_rev] at hmiddle
    rw [zero, id'] at hi; rw [full, f0, id'] at hj
    exact le_min (by linarith) (by linarith [norm_sub_le_norm_sub_add_norm_sub (p j) (f 0) (p i)])
  refine ⟨fun i => S i.val, fun i => ⟨zero ▸ monot (Nat.zero_le _), (monot i.isLt.le).trans_eq full⟩,
    ?_, ?_⟩
  · intro i j
    rcases le_total i j with h | h
    · exact order i j h
    · rw [norm_sub_rev, circ_comm]; exact order j i h
  · intro i
    change circ (tourLength p) (S i.val) (S (i + 1).val) ≤ ‖p (i + 1) - p i‖
    by_cases h : i = Fin.last (k + 1)
    · subst i
      rw [Fin.last_add_one, Fin.val_zero, zero, Fin.val_last]
      have hnon := zero ▸ monot (Nat.zero_le (k + 1))
      have hh := full
      change ∑ m ∈ Finset.range (k + 1 + 1), d m = _ at hh
      rw [Finset.sum_range_succ] at hh
      have hlast : d (k + 1) = ‖p 0 - p (Fin.last (k + 1))‖ := by
        dsimp only [d]; rw [f0]; congr 2
        exact id' (Fin.last (k + 1))
      unfold circ; rw [sub_zero, abs_of_nonneg hnon]
      apply (min_le_right ..).trans
      rw [← hlast]; dsimp only [S]; linarith
    · have hlt : i < Fin.last (k + 1) := lt_of_le_of_ne (Fin.le_last _) h
      rw [Fin.val_add_one_of_lt hlt]
      apply (min_le_left ..).trans
      have hs := monot (Nat.le_succ i.val)
      rw [abs_of_nonpos (by linarith)]
      have hh : S (i.val + 1) = S i.val + d i.val := Finset.sum_range_succ ..
      rw [hh]; dsimp only [d]; rw [step, id']; linarith

theorem metric_tour {k : ℕ} (pos : Fin (k + 2) → V) (R δ D : ℝ) (hδ : 0 ≤ δ) (hd : δ ≤ D)
    (hp : ∀ i, ‖pos i‖ ≤ R) (diam : ∀ i j, ‖pos j - pos i‖ ≤ δ)
    (hlen : tourLength pos ≤ 3 * D - δ) (hnear : tourLength pos ≤ ((k + 2 : ℕ) : ℝ) * (D - δ)) :
    ∃ T : WTree V, (T.points : Multiset V) = Finset.univ.val.map pos ∧ T.span 0 ≤ R + D := by
  classical
  let L := tourLength pos
  have hL : 0 ≤ L := Finset.sum_nonneg (s := Finset.univ) (fun i _ => norm_nonneg _)
  obtain ⟨s, hs, dist, step⟩ := polygon_chart pos
  apply circle_jobs pos Finset.univ D L R δ hδ (fun i _ => hp i) (fun i _ j _ => diam i j) s hs (fun i _ j _ => dist i j)
    hL hd hlen
  have hsum : tourLength pos ≤ ∑ _ : Fin (k + 2), (D - δ) := by
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using hnear
  obtain ⟨i, _, hi⟩ := Finset.exists_le_of_sum_le (Finset.univ_nonempty (α := Fin (k + 2))) hsum
  refine ⟨i, Finset.mem_univ _, ?_⟩
  have hne : i ≠ i + 1 := by
    intro h
    have he : (0 : Fin (k + 2)) = 1 := add_left_cancel (a := i) (by rwa [add_zero])
    exact (by decide : (0 : ℕ) ≠ 1) (congrArg Fin.val he)
  have sub : ({i, i + 1} : Finset (Fin (k + 2))) ⊆
      Finset.univ.filter (fun j => circ L (s i) (s j) ≤ D - δ) := by
    intro j hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [circ, min_eq_left hL]; linarith⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (step i).trans hi⟩
  simpa [hne] using Finset.card_le_card sub

theorem metric_tour_bound {k : ℕ} (pos : Fin (k + 2) → V) (R δ : ℝ) (hδ : 0 ≤ δ)
    (hp : ∀ i, ‖pos i‖ ≤ R) (diam : ∀ i j, ‖pos j - pos i‖ ≤ δ) :
    ∃ T : WTree V, (T.points : Multiset V) = Finset.univ.val.map pos ∧
      T.span 0 ≤ R + max ((tourLength pos + δ) / 3) (δ + tourLength pos / (k + 2 : ℕ)) := by
  let L := tourLength pos
  let D := max ((L + δ) / 3) (δ + L / (k + 2 : ℕ))
  have hL : 0 ≤ L := Finset.sum_nonneg (s := Finset.univ) (fun i _ => norm_nonneg _)
  have hn : (0 : ℝ) < (k + 2 : ℕ) := by positivity
  have far : (L + δ) / 3 ≤ D := le_max_left ..
  have near : δ + L / (k + 2 : ℕ) ≤ D := le_max_right ..
  have hd : δ ≤ D := by linarith [div_nonneg hL hn.le]
  apply metric_tour pos R δ D hδ hd hp diam (by change L ≤ _; linarith)
  rw [mul_comm]
  exact (div_le_iff₀ hn).mp (by linarith : L / (k + 2 : ℕ) ≤ D - δ)

theorem tour_with_diameter [FiniteDimensional ℝ V] (hdim : Module.finrank ℝ V = 2)
    {k : ℕ} (hn : 8 ≤ k + 2) (pos : Fin (k + 2) → V) (hp : ∀ i, ‖pos i‖ ≤ 1)
    {δ : ℝ} (hδ : δ ∈ Icc 0 2) (diam : ∀ i j, ‖pos j - pos i‖ ≤ δ)
    (hlen : tourLength pos ≤ 3 * bigLambda V - δ) :
    ∃ T : WTree V, (T.points : Multiset V) = Finset.univ.val.map pos ∧
      T.span 0 ≤ 1 + bigLambda V := by
  have hl := two_sqrt_two_le_bigLambda hdim (jamesConst_ge_sqrt_two hdim)
  have hs : (7 / 5 : ℝ) ≤ √2 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hd : δ ≤ bigLambda V := by linarith [hδ.2]
  apply metric_tour pos 1 δ (bigLambda V) hδ.1 hd hp diam hlen
  have hn' : (8 : ℝ) ≤ (k + 2 : ℕ) := by exact_mod_cast hn
  nlinarith [mul_nonneg (sub_nonneg.mpr hn') (sub_nonneg.mpr hd), hδ.2]

theorem tour_of_window_width [FiniteDimensional ℝ V] (hdim : Module.finrank ℝ V = 2) {k : ℕ} (hn : 8 ≤ k + 2)
    (pos : Fin (k + 2) → V) (hp : ∀ i, ‖pos i‖ ≤ 1) (hlen : tourLength pos ≤ 3 * bigLambda V - 2) :
    ∃ T : WTree V, (T.points : Multiset V) = Finset.univ.val.map pos ∧
      T.span 0 ≤ 1 + bigLambda V := by
  exact tour_with_diameter hdim hn pos hp ⟨by norm_num, le_rfl⟩
    (fun i j => by linarith [norm_sub_le (pos j) (pos i), hp i, hp j]) hlen

theorem convex_of_perimeter_window [FiniteDimensional ℝ V] (hdim : Module.finrank ℝ V = 2)
    (e : V ≃ₗ[ℝ] ℂ) (hper : perimeter e ≤ 3 * bigLambda V - 2)
    (P : Finset V) (hp : ∀ p ∈ P, ‖p‖ ≤ 1)
    (hfront : ∀ p ∈ P, p ∈ frontier (convexHull ℝ (P : Set V))) :
    ∃ T : WTree V, (T.points : Multiset V) = P.val ∧ T.span 0 ≤ 1 + bigLambda V := by
  obtain ⟨T, hm, hd, ht⟩ := convex_of_boundary hdim P hp hfront (B := 1 + bigLambda V) (by
    intro Q hu _
    by_cases small : Q.card ≤ 9
    · exact boundary_form_le_nine hdim Q hu small
    obtain ⟨T, hT, ht⟩ := sphere_of_window_width hdim e id Q hu (by omega) hper
    have nodes : (T.points : Multiset V) = Q.val := by simpa using hT
    obtain ⟨h1, h2⟩ := (site_nodes Q T).mp nodes
    exact ⟨T, h1, h2, ht⟩)
  exact ⟨T, (site_nodes P T).mpr ⟨hm, hd⟩, ht⟩

theorem convex_of_lambda_ge_three [FiniteDimensional ℝ V] (hdim : Module.finrank ℝ V = 2)
    (hLambda : 3 ≤ bigLambda V) (P : Finset V) (hp : ∀ p ∈ P, ‖p‖ ≤ 1)
    (hfront : ∀ p ∈ P, p ∈ frontier (convexHull ℝ (P : Set V))) :
    ∃ T : WTree V, (T.points : Multiset V) = P.val ∧ T.span 0 ≤ 1 + bigLambda V := by
  let e : V ≃ₗ[ℝ] ℂ := LinearEquiv.ofFinrankEq V ℂ (by rw [hdim, Complex.finrank_real_complex])
  have hper : perimeter e ≤ 3 * bigLambda V - 2 := by
    nlinarith [perimeter_le_lambda_quadratic hdim e,
      mul_nonneg (show 0 ≤ bigLambda V - 2 by linarith) (sub_nonneg.mpr hLambda)]
  exact convex_of_perimeter_window hdim e hper P hp hfront

theorem euclidean_perimeter_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (e : E ≃ₗᵢ[ℝ] ℂ) : perimeter e.toLinearEquiv ≤ 2 * π := by
  let f (t : ℝ) := Complex.exp (t * Complex.I)
  have he (t : ℝ) : circlePt e.toLinearEquiv t = e.symm (f t) := by
    change ‖e.symm (f t)‖⁻¹ • e.symm (f t) = e.symm (f t)
    rw [e.symm.norm_map, show ‖f t‖ = 1 from Complex.norm_exp_ofReal_mul_I t]
    simp
  have lip : LipschitzWith 1 (circlePt e.toLinearEquiv) := by
    apply LipschitzWith.of_dist_le_mul
    intro s t
    rw [he, he, e.symm.dist_map, dist_eq_norm, dist_eq_norm]
    have factor : f s - f t = (Complex.exp (Complex.I * (s - t : ℝ)) - 1) * f t := by
      have arg : Complex.I * ((s - t : ℝ) : ℂ) + (t : ℂ) * Complex.I = (s : ℂ) * Complex.I := by
        push_cast
        ring
      dsimp only [f]
      rw [sub_mul, one_mul, ← Complex.exp_add, arg]
    rw [factor, norm_mul, show ‖f t‖ = 1 from Complex.norm_exp_ofReal_mul_I t, mul_one]
    simpa using (Real.norm_exp_I_mul_ofReal_sub_one_le (x := s - t))
  have bound := (lip.lipschitzOnWith (s := univ)).comp_eVariationOn_le (g := id)
    (s := Icc 0 (2 * π)) (mapsTo_univ _ _)
  rw [eVariationOn_id_Icc, Function.comp_id] at bound
  simp only [sub_zero, ENNReal.coe_one, one_mul] at bound
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top bound).trans_eq
    (ENNReal.toReal_ofReal (by positivity))

theorem euclidean_lambda {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (hdim : Module.finrank ℝ E = 2) : bigLambda E = 2 * √2 := by
  refine le_antisymm ?_ (two_sqrt_two_le_bigLambda hdim (jamesConst_ge_sqrt_two hdim))
  apply csSup_le
  · exact ⟨_, 0, 0, by simp, by simp, rfl⟩
  rintro r ⟨u, v, hu, hv, rfl⟩
  have hh := parallelogram_law_with_norm ℝ u v
  have hu' := sq_le_sq' (show -1 ≤ ‖u‖ by linarith [norm_nonneg u]) hu
  have hv' := sq_le_sq' (show -1 ≤ ‖v‖ by linarith [norm_nonneg v]) hv
  have hsq : (‖u + v‖ + ‖u - v‖) ^ 2 ≤ (2 * √2) ^ 2 := by
    nlinarith [sq_nonneg (‖u + v‖ - ‖u - v‖), Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  exact le_of_sq_le_sq hsq (by positivity)

theorem euclidean_convex {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (hdim : Module.finrank ℝ E = 2) (P : Finset E)
    (hp : ∀ p ∈ P, ‖p‖ ≤ 1) (hf : ∀ p ∈ P, p ∈ frontier (convexHull ℝ (P : Set E))) :
    ∃ T : WTree E, (T.points : Multiset E) = P.val ∧ T.span 0 ≤ 1 + 2 * √2 := by
  let e := (stdOrthonormalBasis ℝ E).equiv (stdOrthonormalBasis ℝ ℂ)
    (finCongr (hdim.trans Complex.finrank_real_complex.symm))
  have hΛ := euclidean_lambda hdim
  have hs : (7 / 5 : ℝ) ≤ √2 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]
    norm_num
  have hper : perimeter e.toLinearEquiv ≤ 3 * bigLambda E - 2 := by
    linarith [euclidean_perimeter_le e, Real.pi_lt_d2]
  simpa only [hΛ] using convex_of_perimeter_window hdim e.toLinearEquiv hper P hp hf

end FreezeTag.Disk
