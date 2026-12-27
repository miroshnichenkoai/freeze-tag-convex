import FreezeTag.Boundary.LinearModel
import FreezeTag.Boundary.CertificateData
import Mathlib.Data.Nat.Pairing

namespace FreezeTag.Disk.Boundary.Certificate
open FreezeTag.Lin
open FreezeTag.Disk.Boundary.Model

def positive (v : ℕ) := 2*v
def negative (v : ℕ) := 2*v+1
def flip (l : ℕ) := if l%2=0 then l+1 else l-1
def value (v : ℕ → Bool) (l : ℕ) := if l%2=0 then v (l/2) else !(v (l/2))
def Holds (v : ℕ → Bool) (c : Clause) : Prop := ∃ l ∈ c, value v l = true

private theorem flip_value (v : ℕ → Bool) (l : ℕ) : value v (flip l) = !(value v l) := by
  by_cases h : l%2 = 0
  · simp only [flip,h,ite_true,value,show (l+1)%2 ≠ 0 by omega,ite_false,show (l+1)/2=l/2 by omega]
  · simp only [flip,h,ite_false,value,show (l-1)%2=0 by omega,ite_true,show (l-1)/2=l/2 by omega,Bool.not_not]

private def mark (dead lit : ℕ) : ℕ := dead ||| (1 <<< lit)

private theorem marked (dead lit j : ℕ) :
    (mark dead lit).testBit j = (dead.testBit j || decide (lit=j)) := by
  rw [mark,Nat.testBit_or,Nat.one_shiftLeft,Nat.testBit_two_pow]

private def initialMask (c : Clause) : ℕ := c.foldr (fun l d => mark d l) 0

private theorem initial_marked (c : Clause) (j : ℕ) : (initialMask c).testBit j = true ↔ j ∈ c := by
  induction c with
  | nil => simp [initialMask,Nat.zero_testBit]
  | cons a cs ih =>
    change (mark (initialMask cs) a).testBit j = true ↔ _
    rw [marked,Bool.or_eq_true_iff,ih,decide_eq_true_eq,List.mem_cons]; tauto

def propagate (dead : ℕ) : List Clause → Bool
  | [] => false
  | c :: tail =>
    match c.filter (fun l => !dead.testBit l) with
    | [] => true
    | [a] => propagate (mark dead (flip a)) tail
    | _ => false

private theorem propagate_sound (v : ℕ → Bool) (cs : List Clause) (dead : ℕ)
    (premises : ∀ c ∈ cs, Holds v c) (excluded : ∀ l, dead.testBit l = true → value v l = false)
    (ok : propagate dead cs = true) : False := by
  induction cs generalizing dead with
  | nil => simp [propagate] at ok
  | cons c cs ih =>
    obtain ⟨l, hl, lit⟩ := premises c (by simp)
    have miss : ¬dead.testBit l = true := fun h => by rw [excluded _ h] at lit; contradiction
    have mem : l ∈ c.filter (fun u => !dead.testBit u) := List.mem_filter.mpr ⟨hl, by
      have hn : dead.testBit l = false := Bool.eq_false_iff.mpr miss
      simp only [hn,Bool.not_false]⟩
    cases eq : c.filter (fun u => !dead.testBit u) with
    | nil => rw [eq] at mem; contradiction
    | cons a rest =>
      cases rest with
      | nil =>
        rw [eq] at mem
        have same : l=a := by simpa only [List.mem_singleton] using mem
        subst a
        apply ih (mark dead (flip l)) (fun d hd => premises d (List.mem_cons_of_mem _ hd)) _ (by simpa only [propagate,eq] using ok)
        intro u hu
        have prop : flip l = u ∨ dead.testBit u = true := by
          rw [marked,Bool.or_eq_true_iff,decide_eq_true_eq] at hu; exact hu.symm
        rcases prop with rfl | old
        · simp [flip_value,lit]
        · exact excluded u old
      | cons b rest => simp only [propagate,eq] at ok; contradiction

def atomVar (i : ℕ) := 2*i
def choiceVar (b j : ℕ) := 2*Nat.pair b j + 1

def coefficients (p : Pool) (i : ℕ) : List ℤ := p[i]?.getD []
def rowOf (p : Pool) (l : ℕ) : Row :=
  let v := coefficients p (l/4)
  if l%2=0 then ⟨v.tail,v.headD 0,false⟩ else ⟨addScaled (-1) [] v.tail,-(v.headD 0),true⟩

abbrev Options := Array (Array (Array Row))
def compiled (n : ℕ) : Options := ((blocks n).map (fun b => (b.map List.toArray).toArray)).toArray
def options (bs : Options) (b : ℕ) := bs[b]?.getD #[]
def rowsAt (bs : Options) (b j : ℕ) := (options bs b)[j]?.getD #[]

noncomputable def valuation (p : Pool) (bs : Options) (x : ℕ → ℝ) (v : ℕ) : Bool := by
  classical
  exact if v%2=0 then decide (0 ≤ dot (coefficients p (v/2)).tail x + ((coefficients p (v/2)).headD 0 : ℤ))
    else let i := Nat.unpair (v/2)
         decide (AllHold (rowsAt bs i.1 i.2).toList x)

private theorem row_value (p : Pool) (bs : Options) (x : ℕ → ℝ) (l : ℕ) (atom : l/2%2 = 0) :
    value (valuation p bs x) l = true ↔ (rowOf p l).Holds x := by
  have div : l/2/2 = l/4 := by omega
  by_cases sign : l%2=0
  · simp [value,valuation,atom,div,rowOf,sign,Row.Holds,Row.val]
  · simp [value,valuation,atom,div,rowOf,sign,Row.Holds,Row.val,dot_addScaled,dot]
    constructor <;> intro h <;> linarith

private theorem choice_value (p : Pool) (bs : Options) (x : ℕ → ℝ) (b j : ℕ) :
    value (valuation p bs x) (positive (choiceVar b j)) = true ↔ AllHold (rowsAt bs b j).toList x := by
  have a : positive (choiceVar b j)%2=0 := by dsimp [positive]; omega
  have b1 : positive (choiceVar b j)/2 = choiceVar b j := by dsimp [positive]; omega
  have odd : choiceVar b j%2 ≠ 0 := by dsimp [choiceVar]; omega
  have idx : choiceVar b j/2 = Nat.pair b j := by dsimp [choiceVar]; omega
  simp only [value,a,ite_true,b1,valuation,odd,ite_false,idx,Nat.unpair_pair,decide_eq_true_eq]

def Step.clause (bs : Options) : Step → Clause
  | .choose b count => (List.range count).map (fun j => positive (choiceVar b j))
  | .useRow b j _ l => [flip (positive (choiceVar b j)),l]
  | .conflict ts => ts.map (fun t => flip t.1)
  | .derive c _ => c

def inconsistent (p : Pool) (ts : List (ℕ × ℕ)) : Bool :=
  let rs := ts.map (fun t => rowOf p t.1)
  let cert := ts.zipIdx.map (fun t => (t.2,t.1.2))
  ts.all (fun t => decide (t.1/2%2=0)) &&
    match combine rs cert with
    | some (c,k,s) => c.all (· == 0) && (decide (k<0) || (s && decide (k≤0)))
    | none => false

private theorem zero_dot (c : List ℤ) (x : ℕ → ℝ) (ok : c.all (· == 0) = true) : dot c x = 0 := by
  induction c generalizing x with
  | nil => rfl
  | cons a as ih => simp only [List.all_cons,Bool.and_eq_true,beq_iff_eq] at ok; simp [dot,ok.1,ih _ ok.2]

private theorem conflict_sound (p : Pool) (bs : Options) (x : ℕ → ℝ) (ts)
    (ok : inconsistent p ts = true) : Holds (valuation p bs x) ((Step.conflict ts).clause bs) := by
  classical
  let v := valuation p bs x
  by_contra fail
  have facts : AllHold (ts.map (fun t => rowOf p t.1)) x := by
    intro r hr
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr
    have parts := Bool.and_eq_true_iff.mp ok
    have signed := (List.all_eq_true.mp parts.1) t ht
    apply (row_value p bs x t.1 (of_decide_eq_true signed)).mp
    cases h : value (valuation p bs x) t.1 with
    | true => rfl
    | false =>
      apply False.elim; apply fail
      exact ⟨flip t.1,List.mem_map.mpr ⟨t,ht,rfl⟩,by simp [flip_value,h]⟩
  unfold inconsistent at ok
  obtain ⟨_, check⟩ := Bool.and_eq_true_iff.mp ok
  generalize he : combine (List.map (fun t : ℕ × ℕ => rowOf p t.1) ts)
    (List.map (fun t : (ℕ × ℕ) × ℕ => (t.2,t.1.2)) ts.zipIdx) = res at check
  cases res with
  | none => contradiction
  | some val =>
    obtain ⟨c,k,s⟩ := val
    obtain ⟨zeros, bad⟩ := Bool.and_eq_true_iff.mp check
    obtain ⟨weak, strong⟩ := combine_sound facts he
    rw [zero_dot c x zeros, zero_add] at weak strong
    rcases Bool.or_eq_true_iff.mp bad with h | h
    · have kk : k < 0 := of_decide_eq_true h
      exact (not_lt.mpr weak) (by exact_mod_cast kk)
    · obtain ⟨ss,kk⟩ := Bool.and_eq_true_iff.mp h
      exact (not_lt.mpr (by exact_mod_cast (of_decide_eq_true kk : k ≤ 0))) (strong ss)

def valid (p : Pool) (bs : Options) (program : ℕ → Step) (i : ℕ) : Bool :=
  match program i with
  | .choose b count => decide (b < bs.size ∧ count = (options bs b).size)
  | .useRow b j k lit => decide (lit/2%2=0 ∧ (rowsAt bs b j)[k]? = some (rowOf p lit))
  | .conflict ts => inconsistent p ts
  | .derive target refs =>
      refs.all (· < i) && propagate (initialMask target) (refs.map (fun j => (program j).clause bs))

theorem verified_step (p : Pool) (bs : Options) (program : ℕ → Step) (x : ℕ → ℝ)
    (blockSat : ∀ b < bs.size, ∃ j < (options bs b).size, AllHold (rowsAt bs b j).toList x)
    (i : ℕ) (ok : valid p bs program i = true)
    (prior : ∀ j < i, Holds (valuation p bs x) ((program j).clause bs)) :
    Holds (valuation p bs x) ((program i).clause bs) := by
  classical
  unfold valid at ok
  cases eq : program i with
  | choose b count =>
    rw [eq] at ok
    obtain ⟨size,rfl⟩ := of_decide_eq_true ok
    obtain ⟨j,hj,h⟩ := blockSat b size
    exact ⟨_,List.mem_map.mpr ⟨j,List.mem_range.mpr hj,rfl⟩,(choice_value p bs x b j).mpr h⟩
  | useRow b j k lit =>
    rw [eq] at ok
    obtain ⟨atom,r⟩ := of_decide_eq_true ok
    by_cases h : AllHold (rowsAt bs b j).toList x
    · exact ⟨lit,by simp [Step.clause],(row_value p bs x lit atom).mpr (h _ (by
        exact Array.mem_toList_iff.mpr (Array.mem_of_getElem? r)))⟩
    · refine ⟨flip (positive (choiceVar b j)),by simp [Step.clause],?_⟩
      have hh := (choice_value p bs x b j).not.mpr h
      simp only [flip_value,Bool.not_eq_true,Bool.not_eq_true'] at *
      simpa using hh
  | conflict ts =>
    rw [eq] at ok; exact conflict_sound p bs x ts ok
  | derive c refs =>
    rw [eq] at ok
    obtain ⟨bounds,cert⟩ := Bool.and_eq_true_iff.mp ok
    by_contra fail
    apply propagate_sound (valuation p bs x) _ _ _ _ cert
    · intro a ha; obtain ⟨j,hj,rfl⟩ := List.mem_map.mp ha
      exact prior j (of_decide_eq_true (List.all_eq_true.mp bounds j hj))
    · intro l hl
      cases h : value (valuation p bs x) l with
      | false => rfl
      | true => exact (fail ⟨l,(initial_marked c l).mp hl,h⟩).elim

theorem bad_blocks {n : ℕ} {x : ℕ → ℝ} (h : Bad n x) :
    ∀ b < (compiled n).size, ∃ j < (options (compiled n) b).size,
      AllHold (rowsAt (compiled n) b j).toList x := by
  intro b hb
  have bound : b < (blocks n).length := by simpa [compiled] using hb
  obtain ⟨option,mem,holds⟩ := h _ (List.getElem_mem bound)
  obtain ⟨j,hj,eq⟩ := List.mem_iff_getElem.mp mem
  have opt : options (compiled n) b = ((blocks n)[b].map List.toArray).toArray := by
    simp [options,compiled,bound]
  refine ⟨j,by simpa [opt] using hj,?_⟩
  simpa [rowsAt,opt,hj,eq] using holds

def checkRange (p : Pool) (bs : Options) (program : ℕ → Step) (start size : ℕ) : Bool :=
  (List.range size).all (fun i => valid p bs program (start+i))

theorem checkRange_at {p : Pool} {bs : Options} {prog : ℕ → Step} {a count i : ℕ}
    (ok : checkRange p bs prog a count = true) (lo : a ≤ i) (hi : i < a+count) :
    valid p bs prog i = true := by
  have hh := List.all_eq_true.mp ok (i-a) (List.mem_range.mpr (by omega))
  simpa only [Nat.add_sub_of_le lo] using hh

theorem refute {n : ℕ} (p : Pool) (program : ℕ → Step) (last : ℕ)
    (ok : ∀ i ≤ last, valid p (compiled n) program i = true)
    (empty : (program last).clause (compiled n) = []) (x : ℕ → ℝ) : ¬Bad n x := by
  intro h
  have all (i : ℕ) (within : i ≤ last) : Holds (valuation p (compiled n) x) ((program i).clause (compiled n)) := by
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      exact verified_step p _ program x (bad_blocks h) i (ok i within)
        (fun j hj => ih j hj (by omega))
  have no := all last le_rfl
  rw [empty] at no; simpa [Holds] using no

theorem refute_chunks {n : ℕ} (p : Pool) (program : ℕ → Step) (last : ℕ)
    (checks : ∀ j < last/64+1, checkRange p (compiled n) program (j*64) (min 64 (last+1-j*64)) = true)
    (empty : (program last).clause (compiled n) = []) (x : ℕ → ℝ) : ¬Bad n x := by
  apply refute p program last _ empty x
  intro i hi
  exact checkRange_at (checks (i/64) (by omega)) (by omega) (by omega)

end FreezeTag.Disk.Boundary.Certificate
