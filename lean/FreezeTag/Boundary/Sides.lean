import FreezeTag.Boundary.Windows

open Real Set
noncomputable section
namespace FreezeTag.Disk.Boundary.Frame
variable {V : Type*} [NormedAddCommGroup V] {n : ℕ} [NeZero n] (S : Frame V n)

def direction (forward : Bool) (i : Fin n) : ℝ := if forward then S.x i else 16800-S.x i

def sideSet (forward : Bool) : Finset (Fin n) :=
  (rest (n := n)).filter (fun i => if forward then S.x i ≤ 8400 else ¬S.x i ≤ 8400)

def indexOf (n : ℕ) [NeZero n] (forward : Bool) (j : ℕ) : Fin n := Fin.ofNat n (if forward then j else n-j)
def phase (forward : Bool) (j : ℕ) := S.direction forward (indexOf n forward j)

theorem in_indices {k : ℕ} : k ∈ Model.indices n ↔ 1 ≤ k ∧ k < n := by
  simp only [Model.indices,List.mem_range',Nat.one_mul]
  constructor
  · rintro ⟨j,hj,e⟩; omega
  · rintro ⟨lo,hi⟩; exact ⟨k-1,by omega,by omega⟩

private theorem side_index (b : Bool) (i : Fin n) (hi : i ∈ S.sideSet b) :
    ∃ k ∈ Model.indices n, indexOf n b k = i := by
  have ne := (Finset.mem_erase.mp (Finset.mem_filter.mp hi).1).1
  have vi : 0 < i.val := Fin.pos_iff_ne_zero.mpr ne
  have lt := i.isLt
  cases b
  · refine ⟨n-i.val,?_,?_⟩
    · apply in_indices.mpr; omega
    · apply Fin.ext; simp [indexOf,Fin.ofNat,show n-(n-i.val)=i.val by omega,Nat.mod_eq_of_lt lt]
  · refine ⟨i.val,?_,?_⟩
    · apply in_indices.mpr; omega
    · apply Fin.ext; simp [indexOf,Fin.ofNat,Nat.mod_eq_of_lt lt]

theorem phase_mono (b : Bool) {i j : ℕ} (i0 : 1 ≤ i) (ij : i ≤ j) (jn : j < n) :
    S.phase b i ≤ S.phase b j := by
  cases b
  · simp only [phase,direction,Bool.false_eq_true,ite_false,tsub_le_tsub_iff_left]
    apply sub_le_sub_left; apply S.mono; change (n-j)%n ≤ (n-i)%n
    rw [Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)]; omega
  · apply S.mono; change i%n ≤ j%n
    rw [Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt jn]; exact ij

private theorem first_in_side (b : Bool) (ne : (S.sideSet b).Nonempty) : indexOf n b 1 ∈ S.sideSet b := by
  obtain ⟨i,hi⟩ := ne
  obtain ⟨k,hk,eq⟩ := S.side_index b i hi
  obtain ⟨k1,kn⟩ := in_indices.mp hk
  have le := S.phase_mono b (i := 1) le_rfl k1 kn
  have notzero : indexOf n b 1 ≠ 0 := by
    intro h; have hval := congrArg Fin.val h
    rw [Fin.val_zero] at hval
    cases b
    · change (n-1)%n = 0 at hval; rw [Nat.mod_eq_of_lt (by omega)] at hval; omega
    · change 1%n = 0 at hval; rw [Nat.mod_eq_of_lt (by omega)] at hval; omega
  refine Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨notzero,Finset.mem_univ _⟩,?_⟩
  have side := (Finset.mem_filter.mp hi).2
  dsimp only [phase] at le; rw [eq] at le
  cases b <;> simp only [direction,Bool.false_eq_true,ite_false,ite_true] at le side ⊢ <;> linarith

theorem side_bad (b : Bool) (bad : ¬∃ U : WTree V,
    (U.points : Multiset V) = (S.sideSet b).val.map S.p ∧ U.span (S.p 0) ≤ S.deadline) :
    ∃ j ∈ Model.indices n, ∃ k ∈ Model.indices n, j < k ∧ S.phase b 1 ≤ 7140 ∧ 7140 < S.phase b j ∧
      (if b then S.phase b k ≤ 8400 else S.phase b k < 8400) ∧
      1995 < S.phase b 1 + S.phase b k - S.phase b j := by
  let W := S.sideSet b
  let t (i : Fin n) := S.rate * S.direction b i
  have dist (i j : Fin n) : ‖S.p j - S.p i‖ ≤ S.rate * |S.direction b j - S.direction b i| := by
    cases b <;> simpa [direction,abs_sub_comm (S.x i) (S.x j)] using S.edge i j
  have inSide (i : Fin n) (hi : i ∈ W) :
      if b then S.direction b i ≤ 8400 else S.direction b i < 8400 := by
    have h := (Finset.mem_filter.mp hi).2
    cases b <;> simp only [direction,Bool.false_eq_true,ite_false,ite_true] at h ⊢ <;> linarith
  obtain ⟨q,hq,early,minimal,f,hf,g,hg,late,strict,spread⟩ :=
    side_obstruction S.p W (S.p 0) t (S.rate*7140) (S.rate*8400) 2 S.deadline S.walked
      (by linarith [S.early,S.pos]) S.deadline_nonneg (by
        intro i hi; apply mul_le_mul_of_nonneg_left _ S.pos.le
        have h := inSide i hi; split at h <;> linarith)
      (by
        intro i _
        apply (S.first i).trans; apply mul_le_mul_of_nonneg_left _ S.pos.le
        cases b <;> first | exact min_le_right .. | exact min_le_left ..)
      (fun i _ => by linarith [norm_sub_le (S.p i) (S.p 0),S.inside i,S.inside 0])
      (fun i _ j _ => by linarith [norm_sub_le (S.p j) (S.p i),S.inside i,S.inside j])
      (by
        intro i _ j _ h; have hh := dist i j
        rw [abs_of_nonneg (sub_nonneg.mpr (le_of_mul_le_mul_left h S.pos))] at hh
        dsimp only [t]; linarith)
      (by
        intro i hi j hj h
        have le := lt_of_mul_lt_mul_left h S.pos.le
        have sj := (Finset.mem_filter.mp hj).2
        cases b <;> simp only [direction,Bool.false_eq_true,ite_false,ite_true] at le sj
        · exact S.backward i j (by linarith) (by linarith)
        · exact S.forward i j le sj) bad
  obtain ⟨j,hj,ej⟩ := S.side_index b f hf
  obtain ⟨k,hk,ek⟩ := S.side_index b g hg
  have ej' : S.phase b j = S.direction b f := congrArg (S.direction b) ej
  have ek' : S.phase b k = S.direction b g := congrArg (S.direction b) ek
  have hfirst := S.first_in_side b ⟨q,hq⟩
  have firstEq : S.direction b q = S.phase b 1 := by
    apply le_antisymm (le_of_mul_le_mul_left (minimal _ hfirst) S.pos)
    obtain ⟨l,hl,el⟩ := S.side_index b q hq
    simpa only [phase,el] using S.phase_mono b (i := 1) le_rfl (in_indices.mp hl).1 (in_indices.mp hl).2
  have ord : S.phase b j < S.phase b k := by rw [ej',ek']; exact lt_of_mul_lt_mul_left strict S.pos.le
  refine ⟨j,hj,k,hk,?_,?_,?_,?_,?_⟩
  · by_contra! h
    exact (not_le.mpr ord) (S.phase_mono b (in_indices.mp hk).1 h (in_indices.mp hj).2)
  · rw [← firstEq]; exact le_of_mul_le_mul_left early S.pos
  · rw [ej']; exact lt_of_mul_lt_mul_left late S.pos.le
  · rw [ek']; exact inSide g hg
  · rw [← firstEq,ej',ek']
    dsimp only [t] at spread
    apply lt_of_mul_lt_mul_left (a := S.rate) _ S.pos.le
    linarith [S.early,S.pos]

theorem failing_side (bad : ¬S.Safe) :
    ∃ b : Bool, ¬∃ U : WTree V, (U.points:Multiset V)=(S.sideSet b).val.map S.p ∧ U.span (S.p 0) ≤ S.deadline := by
  by_contra! all
  obtain ⟨L,hl,tl⟩ := all true
  obtain ⟨R,hr,tr⟩ := all false
  have partition : (S.sideSet true).val+(S.sideSet false).val = (rest (n := n)).val := by
    simp only [sideSet,ite_true,Bool.false_eq_true,ite_false,Finset.filter_val]
    exact Multiset.filter_add_not (fun i => S.x i ≤ 8400) _
  have erase : Multiset.cons (0:Fin n) (rest (n := n)).val = Finset.univ.val := Multiset.cons_erase (Finset.mem_univ _)
  apply bad; refine ⟨.node (S.p 0) L R,?_,?_⟩
  · change Multiset.cons (S.p 0) ((L.points:Multiset V)+R.points) = _
    rw [hl,hr,← Multiset.map_add,partition,← Multiset.map_cons,erase]
  · simp only [WTree.span,sub_zero]; linarith [S.inside 0, max_le tl tr]

end FreezeTag.Disk.Boundary.Frame
