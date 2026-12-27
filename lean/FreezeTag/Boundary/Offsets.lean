import FreezeTag.Boundary.Counts
import FreezeTag.Boundary.Shortcuts
import FreezeTag.Boundary.Pairs

open Real Set
noncomputable section
namespace FreezeTag.Disk.Boundary
open FreezeTag.Arc (evalF)

theorem periodic_mod {α : Type*} (f : ℕ → α) (m : ℕ) (per : ∀ i, f (i+m) = f i) (j : ℕ) : f (j%m) = f j := by
  have reps (k q : ℕ) : f (k+m*q) = f k := by
    induction q with
    | zero => simp
    | succ q ih => rw [Nat.mul_succ,← Nat.add_assoc,per,ih]
  exact (reps (j%m) (j/m)).symm.trans (congrArg f (Nat.mod_add_div j m))

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
variable {n : ℕ} [NeZero n]

namespace Cycle
variable (C : Cycle V n)

theorem arc_period (hdim : Module.finrank ℝ V = 2) (i k : ℕ) : C.arc (i+n) k = C.arc i k := by
  simp only [arc,show i+n+k=i+k+n by omega,C.clock_period hdim]; ring

theorem rotated_order (a : ℕ) : ∃ D : Cycle V n, D.coord = C.coord ∧
    (∀ i, D.angle i = C.angle (a+i)) ∧ D.sites = (fun j => C.point (a+j.val)) := by
  refine ⟨⟨C.coord,fun j => C.point (a+j.val),fun i => C.angle (a+i),
    fun _ _ h => C.mono (Nat.add_le_add_left h a),fun i => ?_,fun i => ?_⟩,rfl,fun _ => rfl,rfl⟩
  · rw [← Nat.add_assoc,C.period]
  · rw [← C.drawn]; apply congrArg C.sites; apply Fin.ext
    change (a+i%n)%n = (a+i)%n; exact Nat.add_mod_mod ..

theorem shortest_rotation (hdim : Module.finrank ℝ V = 2) :
    ∃ D : Cycle V n, Finset.univ.val.map D.sites = Finset.univ.val.map C.sites ∧
      ∀ i, D.arc 0 1 ≤ D.arc i 1 := by
  obtain ⟨a,ha,minimum⟩ := Finset.exists_min_image (Finset.range n) (fun j => C.arc j 1)
    (Finset.nonempty_range_iff.mpr (NeZero.ne n))
  obtain ⟨D,same,angles,points⟩ := C.rotated_order a
  have arcs (i : ℕ) : D.arc i 1 = C.arc (a+i) 1 := by
    have d := D.arc_length hdim i 1
    have c := C.arc_length hdim (a+i) 1
    have length : D.length = C.length := congrArg perimeter same
    rw [length,same,angles,angles,← Nat.add_assoc] at d
    exact mul_right_cancel₀ (C.length_pos hdim).ne' (d.trans c.symm)
  refine ⟨D,by rw [points]; exact C.rotated_multiset a,?_⟩
  intro i; rw [arcs,arcs,Nat.add_zero,← periodic_mod (fun k => C.arc k 1) n
    (fun k => C.arc_period hdim k 1) (a+i)]
  exact minimum _ (Finset.mem_range.mpr (Nat.mod_lt _ (NeZero.pos n)))

def readings (j : ℕ) : ℝ := C.clock j * 16800

theorem readings_zero : C.readings 0 = 0 := by simp [readings,C.clock_zero]

theorem eval_offset (hdim : Module.finrank ℝ V = 2) {i j : ℕ} (hi : i<n) (hj : j≤n) :
    evalF (Model.offset n i j) C.readings = C.ticks i j := by
  have eqvar (k : ℕ) (h : k<n) := Model.eval_site h C.readings C.readings_zero
  simp only [Model.offset,FreezeTag.Arc.evalF_add,FreezeTag.Arc.evalF_sub,Model.eval_constant,
    eqvar _ hi,eqvar _ (Nat.mod_lt _ (NeZero.pos n))]
  by_cases wrap : n ≤ i+j
  · have eq : (i+j)%n = i+j-n := by rw [Nat.mod_eq_sub_mod wrap,Nat.mod_eq_of_lt (by omega)]
    have per := C.clock_period hdim (i+j-n)
    rw [show i+j-n+n=i+j by omega] at per
    rw [ite_eq_left wrap, eq]; dsimp only [readings,ticks,arc,Model.scale]; push_cast; linarith
  · rw [ite_eq_right wrap,Nat.mod_eq_of_lt (by omega)]
    dsimp only [readings,ticks,arc]; push_cast; ring

theorem eval_phase (hdim : Module.finrank ℝ V = 2) {i : ℕ} (hi : i < n) (F : Frame V n)
    (clock : F.x = (fun k => C.ticks i k.val)) (b : Bool) {j : ℕ} (hj : j ∈ Model.indices n) :
    evalF (Model.side n i b j) C.readings = F.phase b j := by
  obtain ⟨lo,lt⟩ := Frame.in_indices.mp hj
  cases b
  · simp only [Model.side,Bool.false_eq_true,ite_false,Model.reverseOffset,FreezeTag.Arc.evalF_sub,
      Model.eval_constant,Model.scale,Frame.phase,Frame.direction,clock,Frame.indexOf]
    rw [C.eval_offset hdim hi (by omega)]
    change (16800:ℝ)-C.ticks i (n-j) = 16800-C.ticks i ((n-j)%n)
    rw [Nat.mod_eq_of_lt (by omega)]
  · simp only [Model.side,ite_true,Frame.phase,Frame.direction,Frame.indexOf,clock]
    rw [C.eval_offset hdim hi lt.le]
    change C.ticks i j = C.ticks i (j%n); rw [Nat.mod_eq_of_lt lt]

end Cycle
end FreezeTag.Disk.Boundary
