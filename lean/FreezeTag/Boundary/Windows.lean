import FreezeTag.Boundary.Frame
import FreezeTag.DiskWindows

open Real Set
noncomputable section
namespace FreezeTag.Disk.Boundary.Frame

variable {V : Type*} [NormedAddCommGroup V] {n : ℕ} [NeZero n] (S : Frame V n)

def rest : Finset (Fin n) := Finset.univ.erase 0
def far : Finset (Fin n) := Finset.univ.filter (fun i => 7140 < S.x i ∧ S.x i < 9660)
def walkedSet := rest (n := n) \ S.far
def timeAt (i : Fin n) : ℝ := S.rate * min (S.x i) (16800-S.x i)
def helpers : Finset (Fin n) := (rest (n := n)).filter (fun i => min (S.x i) (16800-S.x i) ≤ 2100)
def Safe : Prop := ∃ T : WTree V, (T.points : Multiset V) = Finset.univ.val.map S.p ∧
  T.span 0 ≤ 1+S.deadline

theorem deadline_nonneg : 0 ≤ S.deadline := by linarith [S.early,S.pos]
theorem x_nonneg (i : Fin n) : 0 ≤ S.x i := S.zero ▸ S.mono (Fin.zero_le i)

theorem far_sub : S.far ⊆ rest (n := n) := by
  intro i hi
  refine Finset.mem_erase.mpr ⟨?_,Finset.mem_univ _⟩
  rintro rfl; have h := (Finset.mem_filter.mp hi).2.1; rw [S.zero] at h; linarith

theorem walked_time (i : Fin n) (hi : i ∈ S.walkedSet) : S.timeAt i ≤ S.deadline := by
  have no := (Finset.mem_sdiff.mp hi).2
  have h : min (S.x i) (16800-S.x i) ≤ 7140 := by
    by_contra! h
    obtain ⟨a,b⟩ := lt_min_iff.mp h
    exact no (Finset.mem_filter.mpr ⟨Finset.mem_univ _,a,by linarith⟩)
  exact (mul_le_mul_of_nonneg_left h S.pos.le).trans S.walked

theorem helper_sub : S.helpers ⊆ S.walkedSet := by
  intro i hi; obtain ⟨hr,near⟩ := Finset.mem_filter.mp hi
  refine Finset.mem_sdiff.mpr ⟨hr,?_⟩
  intro late; obtain ⟨a,b⟩ := (Finset.mem_filter.mp late).2
  rcases min_cases (S.x i) (16800-S.x i) with h | h <;> rw [h.1] at near <;> linarith

theorem helper_time (i : Fin n) (hi : i ∈ S.helpers) : S.timeAt i + 2 ≤ S.deadline := by
  have h := mul_le_mul_of_nonneg_left (Finset.mem_filter.mp hi).2 S.pos.le
  dsimp only [timeAt]; linarith [S.early]

theorem jobs_with_extras (extra : Multiset V) (U : Fin n → WTree V)
    (nodes : ∑ i ∈ S.walkedSet, ((U i).points : Multiset V) = S.far.val.map S.p + extra)
    (budget : ∀ i ∈ S.walkedSet, S.timeAt i + (U i).span (S.p i) ≤ S.deadline) :
    ∃ T : WTree V, (T.points : Multiset V) = Finset.univ.val.map S.p + extra ∧
      T.span 0 ≤ 1+S.deadline := by
  classical
  let W := S.walkedSet
  let X := W.filter (fun i => S.x i ≤ 8400)
  let Y := W.filter (fun i => ¬S.x i ≤ 8400)
  have cut : X.val + Y.val = W.val := Multiset.filter_add_not (fun i => S.x i ≤ 8400) W.val
  have subX : X ⊆ W := Finset.filter_subset ..
  have subY : Y ⊆ W := Finset.filter_subset ..
  have xt (i : Fin n) (hi : i ∈ X) : S.timeAt i = S.rate*S.x i := by
    dsimp only [timeAt]; rw [min_eq_left (by linarith [(Finset.mem_filter.mp hi).2])]
  have yt (i : Fin n) (hi : i ∈ Y) : S.timeAt i = S.rate*(16800-S.x i) := by
    have h := (Finset.mem_filter.mp hi).2; change ¬S.x i ≤ 8400 at h
    dsimp only [timeAt]; rw [min_eq_right (by linarith)]
  have run (P : Finset (Fin n)) (sub : P ⊆ W) (clock : Fin n → ℝ)
      (tc : ∀ i ∈ P, S.timeAt i = clock i)
      (hh : ∀ i ∈ P, ∀ j ∈ P, clock i ≤ clock j → ‖S.p j-S.p i‖ ≤ clock j-clock i) :
      ∃ T : WTree V, (T.points : Multiset V) = P.val.map S.p + ∑ i ∈ P, ((U i).points : Multiset V) ∧
        T.span (S.p 0) ≤ S.deadline := by
    simpa only [sub_zero] using ordered_relay_chain S.p clock U P (S.p 0) 0 S.deadline S.deadline_nonneg
      (fun i hi => by rw [sub_zero,← tc i hi]; exact S.first i) hh
      (fun i hi => by rw [← tc i hi]; exact budget i (sub hi))
  obtain ⟨L,hl,tl⟩ := run X subX _ xt (by
    intro i hi j hj order
    have le := le_of_mul_le_mul_left order S.pos
    have h := S.edge i j
    rw [abs_of_nonneg (sub_nonneg.mpr le)] at h; linarith)
  obtain ⟨R,hr,tr⟩ := run Y subY _ yt (by
    intro i hi j hj order
    have le := le_of_mul_le_mul_left order S.pos
    have h := S.edge i j
    rw [abs_of_nonpos (by linarith)] at h; linarith)
  have sep : Disjoint X Y := Finset.disjoint_left.mpr (fun _ x y => (Finset.mem_filter.mp y).2 (Finset.mem_filter.mp x).2)
  have union : X ∪ Y = W := by ext i; simp only [X,Y,Finset.mem_union,Finset.mem_filter]; tauto
  have endW : W.val + S.far.val = (rest (n := n)).val := tsub_add_cancel_of_le (Finset.val_le_iff.mpr S.far_sub)
  have erase : Multiset.cons (0 : Fin n) (rest (n := n)).val = Finset.univ.val := Multiset.cons_erase (Finset.mem_univ _)
  refine ⟨.node (S.p 0) L R,?_,?_⟩
  · change Multiset.cons (S.p 0) ((L.points:Multiset V)+R.points) = _
    rw [hl,hr,add_add_add_comm,← Multiset.map_add,cut,← Finset.sum_union sep,union,nodes,
      ← add_assoc,← Multiset.map_add,endW,← Multiset.cons_add,← Multiset.map_cons,erase]
  · simp only [WTree.span,sub_zero]; linarith [S.inside 0, max_le tl tr]

private theorem jobs (U : Fin n → WTree V)
    (nodes : ∑ i ∈ S.walkedSet, ((U i).points : Multiset V) = S.far.val.map S.p)
    (budget : ∀ i ∈ S.walkedSet, S.timeAt i + (U i).span (S.p i) ≤ S.deadline) : S.Safe := by
  simpa only [add_zero, Safe] using S.jobs_with_extras 0 U (by simpa only [add_zero] using nodes) budget

theorem single_job (q : Fin n) (hq : q ∈ S.walkedSet) (T : WTree V)
    (nodes : (T.points:Multiset V) = S.far.val.map S.p) (time : S.timeAt q + T.span (S.p q) ≤ S.deadline) :
    S.Safe := by
  classical
  let U (i : Fin n) := if i=q then T else .nil
  apply S.jobs U
  · rw [Finset.sum_eq_single q]
    · simpa [U] using nodes
    · intro i _ ne; simp [U,ne,WTree.points]
    · intro no; contradiction
  · intro i hi; by_cases eq : i=q
    · simpa [U,eq] using time
    · simpa [U,eq,WTree.span] using S.walked_time i hi

theorem enough (count : S.far.card ≤ S.helpers.card) : S.Safe := by
  classical
  obtain ⟨emb⟩ := Function.Embedding.nonempty_of_card_le (show Fintype.card S.far ≤ Fintype.card S.helpers by simpa using count)
  let g (i : Fin n) := if h : i ∈ S.far then (emb ⟨i,h⟩).val else 0
  let cell (j : Fin n) := S.far.filter (fun i => g i=j)
  have owns (i : Fin n) (hi : i ∈ S.far) : g i = (emb ⟨i,hi⟩).val := by simp [g,hi]
  have make (j : Fin n) : ∃ T : WTree V, (T.points:Multiset V) = (cell j).val.map S.p ∧
      (j ∈ S.walkedSet → S.timeAt j + T.span (S.p j) ≤ S.deadline) := by
    rcases (cell j).eq_empty_or_nonempty with empty | ⟨i,hi⟩
    · exact ⟨.nil,by simp [empty,WTree.points],fun h => by simpa [WTree.span] using S.walked_time _ h⟩
    obtain ⟨f,eq⟩ := Finset.mem_filter.mp hi
    have single : cell j = {i} := by
      ext k; constructor
      · intro hk; obtain ⟨fk,ek⟩ := Finset.mem_filter.mp hk
        have same := (owns k fk).symm.trans (ek.trans (eq.symm.trans (owns i f)))
        exact Finset.mem_singleton.mpr (congrArg Subtype.val (emb.injective (Subtype.ext same)))
      · intro hk; simpa only [Finset.mem_singleton.mp hk] using hi
    have helper : j ∈ S.helpers := eq ▸ (owns i f ▸ (emb ⟨i,f⟩).property)
    refine ⟨.node (S.p i) .nil .nil,by simp [single,WTree.points],fun _ => ?_⟩
    simp only [WTree.span,max_self,add_zero]
    linarith [S.helper_time _ helper, norm_sub_le (S.p i) (S.p j),S.inside i,S.inside j]
  choose U nodes times using make
  apply S.jobs U _ (fun i hi => times i hi)
  exact sum_fiber_nodes S.walkedSet S.p S.far g
    (fun i hi => S.helper_sub (owns i hi ▸ (emb ⟨i,hi⟩).property)) U (fun j _ => nodes j)

theorem center (q v : Fin n) (hq : q ≠ 0) (hv : v ∈ S.far)
    (room : min (S.x q) (16800-S.x q) + |S.x v-8400| ≤ 840) : S.Safe := by
  have helper : q ∈ S.helpers := Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hq, Finset.mem_univ _⟩,
    by linarith [abs_nonneg (S.x v-8400)]⟩
  have loc (i : Fin n) (hi : i ∈ S.far) : |S.x i-8400| ≤ 1260 := by
    rw [abs_le]; have h := (Finset.mem_filter.mp hi).2; constructor <;> linarith [h.1,h.2]
  obtain ⟨T, nodes, ht⟩ := pivot_walk S.p S.far (S.p q) (fun i => S.rate*S.x i) v hv
    (S.rate*(1260+|S.x v-8400|)) (by
      intro i hi
      rw [← mul_sub,abs_mul,abs_of_nonneg S.pos.le]; apply mul_le_mul_of_nonneg_left _ S.pos.le
      linarith [abs_sub_le (S.x i) 8400 (S.x v),loc i hi,abs_sub_comm (8400:ℝ) (S.x v)])
    (by intro i _ j _; rw [← mul_sub,abs_mul,abs_of_nonneg S.pos.le]; exact S.edge i j)
  apply S.single_job q (S.helper_sub helper) T nodes
  dsimp only [timeAt]
  linarith [mul_le_mul_of_nonneg_left room S.pos.le,S.early,norm_sub_le (S.p v) (S.p q),S.inside v,S.inside q]

end FreezeTag.Disk.Boundary.Frame
