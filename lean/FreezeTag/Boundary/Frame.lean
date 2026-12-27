import FreezeTag.Boundary.Sweep
import FreezeTag.Boundary.LinearModel

open Real Set
noncomputable section
namespace FreezeTag.Disk.Boundary

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

structure Frame (V : Type*) [NormedAddCommGroup V] (n : ℕ) [NeZero n] where
  p : Fin n → V
  x : Fin n → ℝ
  rate : ℝ
  deadline : ℝ
  pos : 0 < rate
  walked : rate * 7140 ≤ deadline
  early : 2 + rate * 2100 ≤ deadline
  zero : x 0 = 0
  mono : Monotone x
  hi : ∀ j, x j ≤ 16800
  inside : ∀ j, ‖p j‖ ≤ 1
  edge : ∀ i j, ‖p j-p i‖ ≤ rate * |x j - x i|
  first : ∀ j, ‖p j-p 0‖ ≤ rate * min (x j) (16800-x j)
  forward : ∀ i j, x i < x j → x j ≤ 8400 → ‖p i-p 0‖ + ‖p j-p i‖ ≤ deadline
  backward : ∀ i j, 8400 ≤ x j → x j < x i → ‖p i-p 0‖ + ‖p j-p i‖ ≤ deadline

def Frame.contract {n : ℕ} [NeZero n] (S : Frame V n) (p : Fin n → V)
    (inside : ∀ i, ‖p i‖ ≤ 1) (dist : ∀ i j, ‖p i - p j‖ ≤ ‖S.p i - S.p j‖) : Frame V n :=
  { S with
    p := p
    inside := inside
    edge := fun i j => (dist j i).trans (S.edge i j)
    first := fun j => (dist j 0).trans (S.first j)
    forward := fun i j lt hf => (add_le_add (dist i 0) (dist j i)).trans (S.forward i j lt hf)
    backward := fun i j hf lt => (add_le_add (dist i 0) (dist j i)).trans (S.backward i j hf lt) }

variable {n : ℕ} [NeZero n] [FiniteDimensional ℝ V]

def Cycle.ticks (C : Cycle V n) (r j : ℕ) : ℝ := C.arc r j * 16800

theorem Cycle.tick_mono (C : Cycle V n) (hdim : Module.finrank ℝ V = 2) (r : ℕ) : Monotone (C.ticks r) := by
  intro i j h
  have hh := C.clock_mono hdim (Nat.add_le_add_left h r)
  dsimp only [Cycle.ticks,Cycle.arc]; linarith

theorem Cycle.frame (C : Cycle V n) (hdim : Module.finrank ℝ V = 2) (r : ℕ) :
    ∃ S : Frame V n, S.p = (fun j => C.point (r+j.val)) ∧
      S.x = (fun j => C.ticks r j.val) ∧ S.rate = C.length/16800 ∧ S.deadline = bigLambda V := by
  let p (j : Fin n) := C.point (r+j.val)
  let x (j : Fin n) := C.ticks r j.val
  let s := C.length/16800
  have pos := C.length_pos hdim
  have sm : Monotone x := fun i j h => C.tick_mono hdim r h
  have x0 : x 0 = 0 := by simp [x,Cycle.ticks,Cycle.arc]
  have period : C.ticks r n = 16800 := by simp [Cycle.ticks,Cycle.arc,C.clock_period hdim]
  have hi (j : Fin n) : x j ≤ 16800 := (C.tick_mono hdim r j.isLt.le).trans_eq period
  have dist (i j : ℕ) (h : i ≤ j) :
      ‖C.point (r+j)-C.point (r+i)‖ ≤ s * (C.ticks r j-C.ticks r i) := by
    have d := C.travel hdim (r+i) (j-i)
    dsimp only [Cycle.arc,Cycle.chord] at d
    rw [show r+i+(j-i)=r+j by omega] at d
    dsimp only [s,Cycle.ticks,Cycle.arc]; linarith
  have root : p 0 = C.point r := by simp [p]
  refine ⟨⟨p,x,s,bigLambda V,by dsimp [s]; positivity,?_,?_,x0,sm,hi,
    fun j => (C.unit _).le,?_,?_,?_,?_⟩,rfl,rfl,rfl,rfl⟩
  · dsimp [s]; linarith [(C.radial_budget hdim).1]
  · dsimp [s]; linarith [(C.radial_budget hdim).2]
  · intro i j
    rcases le_total i j with h | h
    · rw [abs_of_nonneg (sub_nonneg.mpr (sm h))]; exact dist _ _ h
    · rw [abs_sub_comm,norm_sub_rev,abs_of_nonneg (sub_nonneg.mpr (sm h))]; exact dist _ _ h
  · intro j
    rw [mul_min_of_nonneg _ _ (by dsimp [s]; positivity : 0 ≤ s)]
    apply le_min
    · have h := dist 0 j.val (Nat.zero_le _)
      change ‖p j - p 0‖ ≤ s*(x j-x 0) at h; simpa only [x0, sub_zero] using h
    · have h := dist j.val n j.isLt.le
      rw [C.point_period, period, norm_sub_rev] at h; simpa only [root] using h
  · intro i j lt hf
    have ij : i ≤ j := le_of_not_gt (fun gt => (not_lt.mpr (sm gt.le)) lt)
    have h := C.semicircle hdim r i.val (j.val-i.val) (by omega) (by
      have eq : i.val + (j.val-i.val) = j.val := by omega
      rw [eq]; change C.arc r j.val * 16800 ≤ 8400 at hf; linarith)
    dsimp only [Cycle.chord] at h
    rw [show r+i.val+(j.val-i.val) = r+j.val by omega] at h
    simpa only [root] using h
  · intro i j hf lt
    have ji : j ≤ i := le_of_not_gt (fun gt => (not_lt.mpr (sm gt.le)) lt)
    have h := C.semicircle hdim (r+j.val) (i.val-j.val) (n-i.val) (by omega) (by
      dsimp only [Cycle.arc]
      rw [show r+j.val+(i.val-j.val+(n-i.val))=r+n by omega,C.clock_period hdim]
      change 8400 ≤ (C.clock (r+j.val)-C.clock r)*16800 at hf; linarith)
    dsimp only [Cycle.chord] at h
    rw [show r+j.val+(i.val-j.val)=r+i.val by omega, show r+i.val+(n-i.val)=r+n by omega,
      C.point_period, norm_sub_rev (C.point (r+i.val)) (C.point (r+j.val)),
      norm_sub_rev (C.point r) (C.point (r+i.val)), add_comm] at h
    simpa only [root] using h

theorem Cycle.rotated_multiset (C : Cycle V n) (r : ℕ) :
    Finset.univ.val.map (fun j : Fin n => C.point (r+j.val)) = Finset.univ.val.map C.sites := by
  let e := Equiv.addLeft (Fin.ofNat n r)
  have f : (fun j : Fin n => C.point (r+j.val)) = C.sites ∘ e := by
    funext j; apply congrArg C.sites; apply Fin.ext
    change (r+j.val)%n = (r%n+j.val)%n; exact (Nat.mod_add_mod ..).symm
  rw [f,← Multiset.map_map,Multiset.map_univ_val_equiv]

end FreezeTag.Disk.Boundary
