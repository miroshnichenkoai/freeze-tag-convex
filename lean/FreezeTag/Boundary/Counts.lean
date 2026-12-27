import FreezeTag.Boundary.Sides

open Real Set
noncomputable section
namespace FreezeTag.Disk.Boundary.Frame
variable {V : Type*} [NormedAddCommGroup V] {n : ℕ} [NeZero n] (S : Frame V n)

private def sideHelpers (b : Bool) := S.helpers.filter (fun i => if b then S.x i ≤ 8400 else ¬S.x i ≤ 8400)

private theorem index_val {k : ℕ} (hk : k ∈ Model.indices n) (b : Bool) :
    (indexOf n b k).val = (if b then k else n-k) := by
  obtain ⟨lo,hi⟩ := in_indices.mp hk
  cases b <;> simp only [indexOf,Bool.false_eq_true,ite_true,ite_false,Fin.ofNat] <;> rw [Nat.mod_eq_of_lt (by omega)]

private theorem early_prefix (b : Bool) {k : ℕ} (hk : k ∈ Model.indices n) (within : S.phase b k ≤ 2100) :
    k ≤ (S.sideHelpers b).card := by
  let I := Finset.Icc 1 k
  obtain ⟨k1,kn⟩ := in_indices.mp hk
  have good (j : ℕ) (hj : j ∈ I) : j ∈ Model.indices n := by
    obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp hj; exact in_indices.mpr ⟨lo,by omega⟩
  have card : I.card = k := by simp [I,Nat.card_Icc]
  rw [← card]
  apply Finset.card_le_card_of_injOn (indexOf n b)
  · intro j hj
    have j1 := (Finset.mem_Icc.mp hj).1
    have jk := (Finset.mem_Icc.mp hj).2
    have near := (S.phase_mono b j1 jk kn).trans within
    have ne : indexOf n b j ≠ 0 := by
      intro eq; have h := congrArg Fin.val eq
      rw [index_val (good j hj) b, Fin.val_zero] at h; split at h <;> omega
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨ne,Finset.mem_univ _⟩,?_⟩,?_⟩
    · cases b
      · exact (min_le_right ..).trans near
      · exact (min_le_left ..).trans near
    · cases b <;> simp only [phase,direction,Bool.false_eq_true,ite_true,ite_false] at near ⊢ <;> linarith
  · intro i hi j hj eq
    have h := congrArg Fin.val eq
    rw [index_val (good i hi),index_val (good j hj)] at h
    obtain ⟨_,i'⟩ := in_indices.mp (good i hi); obtain ⟨_,j'⟩ := in_indices.mp (good j hj)
    cases b <;> simp at h <;> omega

theorem shortage (bad : ¬S.Safe) :
    ∃ a ∈ Model.indices n, ∃ b ∈ Model.indices n, a ≤ b ∧ ∃ j < b+1-a,
      7140 < S.phase true a ∧ S.phase true b < 9660 ∧
      2100 < S.phase true (j+1) ∧ 2100 < S.phase false (b+1-a-j) := by
  classical
  have fewer : S.helpers.card < S.far.card := lt_of_not_ge (fun h => bad (S.enough h))
  have ne := Finset.card_pos.mp (show 0 < S.far.card by omega)
  let a := S.far.min' ne
  let b := S.far.max' ne
  have ma : a ∈ S.far := S.far.min'_mem _
  have mb : b ∈ S.far := S.far.max'_mem _
  have nonzero (i : Fin n) (hi : i ∈ S.far) : 1 ≤ i.val :=
    Fin.pos_iff_ne_zero.mpr (Finset.mem_erase.mp (S.far_sub hi)).1
  have ab : a ≤ b := S.far.min'_le _ mb
  have ab' : a.val ≤ b.val := ab
  have ct : S.far.card ≤ b.val+1-a.val := by
    rw [← Nat.card_Icc]
    exact Finset.card_le_card_of_injOn Fin.val
      (fun i hi => Finset.mem_Icc.mpr ⟨S.far.min'_le i hi,S.far.le_max' i hi⟩) Fin.val_injective.injOn
  have cut : (S.sideHelpers true).val + (S.sideHelpers false).val = S.helpers.val := by
    simp only [sideHelpers,ite_true,Bool.false_eq_true,ite_false,Finset.filter_val]
    exact Multiset.filter_add_not (fun i => S.x i ≤ 8400) _
  have total : (S.sideHelpers true).card + (S.sideHelpers false).card = S.helpers.card := by
    simpa using congrArg Multiset.card cut
  let j := (S.sideHelpers true).card
  have hlen : b.val+1-a.val < n := by have := b.isLt; have := nonzero a ma; omega
  have hJ : j < b.val+1-a.val := by dsimp [j]; omega
  have cut1 (v : Fin n) : S.phase true v.val = S.x v := by
    change S.x (Fin.ofNat n v.val) = S.x v
    exact congrArg S.x (Fin.ext (Nat.mod_eq_of_lt v.isLt))
  refine ⟨a.val,in_indices.mpr ⟨nonzero a ma,a.isLt⟩,b.val,in_indices.mpr ⟨nonzero b mb,b.isLt⟩,
    ab',j,hJ,?_,?_,?_,?_⟩
  · rw [cut1]; exact (Finset.mem_filter.mp ma).2.1
  · rw [cut1]; exact (Finset.mem_filter.mp mb).2.2
  · by_contra! h
    have h' := S.early_prefix true (in_indices.mpr (show 1 ≤ j+1 ∧ j+1 < n by omega)) h
    change j+1 ≤ j at h'; omega
  · by_contra! h
    have h' := S.early_prefix false (in_indices.mpr (show 1 ≤ b.val+1-a.val-j ∧ b.val+1-a.val-j < n by omega)) h
    change j + (S.sideHelpers false).card = S.helpers.card at total; omega

theorem central_obstruction (bad : ¬S.Safe) (size : 1 < n) (j : Fin n) (b : Bool) :
    S.x j ≤ 7140 ∨ 9660 ≤ S.x j ∨
      735 < S.phase b 1 + S.x j-8400 ∨ 735 < S.phase b 1 + 8400-S.x j := by
  by_contra! h
  obtain ⟨lo,hi,low,high⟩ := h
  have far : j ∈ S.far := Finset.mem_filter.mpr ⟨Finset.mem_univ _,lo,hi⟩
  let q := indexOf n b 1
  have nq : q ≠ 0 := by
    intro eq; have h := congrArg Fin.val eq
    rw [show q.val = _ from index_val (in_indices.mpr (show 1 ≤ 1 ∧ 1 < n from ⟨le_rfl,size⟩)) b,Fin.val_zero] at h
    cases b <;> simp at h <;> omega
  have m : min (S.x q) (16800-S.x q) ≤ S.phase b 1 := by cases b <;> first | exact min_le_right .. | exact min_le_left ..
  apply bad (S.center q j nq far ?_)
  rcases le_total (S.x j) 8400 with le | le
  · rw [abs_of_nonpos (sub_nonpos.mpr le)]; linarith
  · rw [abs_of_nonneg (sub_nonneg.mpr le)]; linarith

end FreezeTag.Disk.Boundary.Frame
