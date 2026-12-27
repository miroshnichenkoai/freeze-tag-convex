import FreezeTag.Boundary.Cycle
import FreezeTag.DiskInterval

open Real Set
noncomputable section
namespace FreezeTag.Disk.Boundary

variable {V ι : Type*} [NormedAddCommGroup V]

theorem clock_walk (pos : ι → V) (P : Finset ι) (A : V) (s : ι → ℝ) (start stop : ℝ)
    (room : start ≤ stop) (hi : ∀ i ∈ P, s i ≤ stop)
    (entry : ∀ i ∈ P, ‖pos i-A‖ ≤ s i-start)
    (edge : ∀ i ∈ P, ∀ j ∈ P, s i ≤ s j → ‖pos j-pos i‖ ≤ s j-s i) :
    ∃ T : WTree V, (T.points : Multiset V) = P.val.map pos ∧ T.span A ≤ stop-start := by
  rcases P.eq_empty_or_nonempty with rfl | ne
  · exact ⟨.nil, rfl, sub_nonneg.mpr room⟩
  obtain ⟨q,hq,_,T,nodes,ht⟩ := weighted_interval_tree pos s (fun _ => 0) (fun _ => 0) stop P 0 0 ne
    (fun i h => ⟨hi i h,by simp,by simp⟩)
    (fun i h j k le => by simpa using edge i h j k le)
  exact ⟨T,nodes,by simpa only [sub_self,mul_zero,add_zero] using
    (by linarith [ht A,entry q hq] : T.span A ≤ stop-start)⟩

private theorem walk_interval (pos : ι → V) (P : Finset ι) (A : V) (s : ι → ℝ)
    (lo hi δ : ℝ) (range : ∀ i ∈ P, lo ≤ s i ∧ s i ≤ hi) (width : lo ≤ hi) (cap : 0 ≤ δ)
    (entry : ∀ i ∈ P, ‖pos i-A‖ ≤ δ)
    (edge : ∀ i ∈ P, ∀ j ∈ P, s i ≤ s j → ‖pos j-pos i‖ ≤ s j-s i) :
    ∃ T : WTree V, (T.points : Multiset V) = P.val.map pos ∧ T.span A ≤ δ+(hi-lo) := by
  obtain ⟨T,nodes,ht⟩ := clock_walk pos P A s (lo-δ) hi (by linarith)
    (fun i h => (range i h).2) (fun i h => by linarith [(range i h).1, entry i h]) edge
  exact ⟨T,nodes,by linarith⟩

theorem pivot_walk (pos : ι → V) (P : Finset ι) (A : V) (s : ι → ℝ) (q : ι) (hq : q ∈ P)
    (r : ℝ) (radius : ∀ i ∈ P, |s i - s q| ≤ r)
    (edge : ∀ i ∈ P, ∀ j ∈ P, ‖pos j - pos i‖ ≤ |s j - s i|) :
    ∃ T : WTree V, (T.points : Multiset V) = P.val.map pos ∧ T.span A ≤ ‖pos q - A‖ + r := by
  classical
  let S := P.erase q
  let X := S.filter (fun i => s q ≤ s i)
  let Y := S.filter (fun i => ¬s q ≤ s i)
  have cut : X.val+Y.val = S.val := Multiset.filter_add_not _ _
  have xsub : X ⊆ P := (Finset.filter_subset ..).trans (Finset.erase_subset ..)
  have ysub : Y ⊆ P := (Finset.filter_subset ..).trans (Finset.erase_subset ..)
  have hr : 0 ≤ r := (abs_nonneg _).trans (radius q hq)
  obtain ⟨L, hl, left⟩ := clock_walk pos X (pos q) s (s q) (s q + r) (by linarith)
    (fun i mem => by linarith [(abs_le.mp (radius i (xsub mem))).2])
    (fun i mem => by simpa only [abs_of_nonneg (sub_nonneg.mpr (Finset.mem_filter.mp mem).2)] using edge q hq i (xsub mem))
    (fun i hi j hj le => by simpa only [abs_of_nonneg (sub_nonneg.mpr le)] using edge i (xsub hi) j (xsub hj))
  obtain ⟨R, hR, right⟩ := clock_walk pos Y (pos q) (fun i => -s i) (-s q) (-s q + r) (by linarith)
    (fun i mem => by linarith [(abs_le.mp (radius i (ysub mem))).1])
    (fun i mem => by
      have hh := edge q hq i (ysub mem)
      rw [abs_of_nonpos (sub_nonpos.mpr (le_of_not_ge (Finset.mem_filter.mp mem).2))] at hh
      linarith)
    (fun i hi j hj le => by
      have hh := edge i (ysub hi) j (ysub hj)
      rw [abs_of_nonpos (by linarith)] at hh; linarith)
  refine ⟨.node (pos q) L R,?_,?_⟩
  · change Multiset.cons (pos q) ((L.points : Multiset V)+R.points) = _
    rw [hl,hR,← Multiset.map_add,cut,← Multiset.map_cons]
    exact congrArg (Multiset.map pos) (Multiset.cons_erase hq)
  · change ‖pos q-A‖ + max (L.span (pos q)) (R.span (pos q)) ≤ _
    exact add_le_add_right (max_le (by linarith) (by linarith)) _

theorem side_obstruction (pos : ι → V) (P : Finset ι) (A : V) (s : ι → ℝ)
    (cut stop δ D : ℝ) (threshold : cut ≤ D) (span : δ + (stop-cut) ≤ D) (hD : 0 ≤ D)
    (limits : ∀ i ∈ P, s i ≤ stop) (start : ∀ i ∈ P, ‖pos i-A‖ ≤ s i)
    (direct : ∀ i ∈ P, ‖pos i-A‖ ≤ δ) (diam : ∀ i ∈ P, ∀ j ∈ P, ‖pos j-pos i‖ ≤ δ)
    (edge : ∀ i ∈ P, ∀ j ∈ P, s i ≤ s j → ‖pos j-pos i‖ ≤ s j-s i)
    (two : ∀ i ∈ P, ∀ j ∈ P, s i < s j → ‖pos i-A‖+‖pos j-pos i‖ ≤ D)
    (bad : ¬∃ T : WTree V, (T.points : Multiset V) = P.val.map pos ∧ T.span A ≤ D) :
    ∃ q ∈ P, s q ≤ cut ∧ (∀ i ∈ P, s q ≤ s i) ∧ ∃ f ∈ P, ∃ g ∈ P,
      cut < s f ∧ s f < s g ∧ D-δ < s q + s g - s f := by
  classical
  obtain ne | ne := P.eq_empty_or_nonempty
  · subst P; exact (bad ⟨.nil,rfl,hD⟩).elim
  obtain ⟨q,hq,minimum⟩ := Finset.exists_min_image P s ne
  have hδ : 0 ≤ δ := (norm_nonneg _).trans (direct q hq)
  have early : s q ≤ cut := by
    by_contra! h
    obtain ⟨T, nodes, ht⟩ := walk_interval pos P A s cut stop δ
      (fun i hi => ⟨h.le.trans (minimum i hi), limits i hi⟩)
      (h.le.trans (limits q hq)) hδ direct edge
    exact bad ⟨T,nodes,ht.trans span⟩
  let S := P.erase q
  let W := S.filter (fun i => s i ≤ cut)
  let F := S.filter (fun i => ¬s i ≤ cut)
  have wsub : W ⊆ P := (Finset.filter_subset ..).trans (Finset.erase_subset ..)
  have fsub : F ⊆ P := (Finset.filter_subset ..).trans (Finset.erase_subset ..)
  have partition : W.val+F.val=S.val := Multiset.filter_add_not _ _
  obtain ⟨U, nodes, hu⟩ := clock_walk pos W (pos q) s (s q) cut early
    (fun i hi => (Finset.mem_filter.mp hi).2) (fun i hi => edge q hq i (wsub hi) (minimum _ (wsub hi)))
    (fun i hi j hj h => edge i (wsub hi) j (wsub hj) h)
  have failF (T : WTree V) (hT : (T.points:Multiset V)=F.val.map pos) : D < ‖pos q-A‖+T.span (pos q) := by
    by_contra! ok
    apply bad; refine ⟨.node (pos q) U T,?_,?_⟩
    · change Multiset.cons (pos q) ((U.points:Multiset V)+T.points) = _
      rw [nodes,hT,← Multiset.map_add,partition,← Multiset.map_cons]
      exact congrArg (Multiset.map pos) (Multiset.cons_erase hq)
    · rw [WTree.span,add_max]; exact max_le (by linarith [start q hq]) ok
  rcases F.eq_empty_or_nonempty with empty | far
  · have h := failF .nil (by simp [empty,WTree.points]); simp only [WTree.span,add_zero] at h
    linarith [start q hq]
  obtain ⟨f,hf,low⟩ := Finset.exists_min_image F s far
  obtain ⟨g,hg,high⟩ := Finset.exists_max_image F s far
  have late : cut < s f := lt_of_not_ge (Finset.mem_filter.mp hf).2
  obtain ⟨T, rest, ht⟩ := walk_interval pos F (pos q) s (s f) (s g) δ
    (fun i hi => ⟨low i hi,high i hi⟩) (low g hg) hδ (fun i hi => diam q hq i (fsub hi))
    (fun i hi j hj le => edge i (fsub hi) j (fsub hj) le)
  have bound := failF T rest
  have strict : s f < s g := by
    by_contra! equal
    obtain ⟨Z, nz, hz⟩ := walk_interval pos F (pos q) s (s f) (s g) ‖pos f-pos q‖
      (fun i hi => ⟨low i hi,high i hi⟩) (low g hg) (norm_nonneg _) (by
        intro i hi
        have eq : pos i = pos f := sub_eq_zero.mp (norm_le_zero_iff.mp
          (by linarith [edge f (fsub hf) i (fsub hi) (low i hi), high i hi]))
        rw [eq]) (fun i hi j hj le => edge i (fsub hi) j (fsub hj) le)
    linarith [failF Z nz, two q hq f (fsub hf) (early.trans_lt late)]
  exact ⟨q,hq,early,minimum,f,fsub hf,g,fsub hg,late,strict,by linarith [start q hq]⟩

end FreezeTag.Disk.Boundary
