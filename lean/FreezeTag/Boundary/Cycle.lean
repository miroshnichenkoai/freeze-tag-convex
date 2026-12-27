import FreezeTag.DiskFiveRays
import FreezeTag.DiskTour
import FreezeTag.DiskPerimeter

open Real Set
noncomputable section
namespace FreezeTag.Disk.Boundary

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

structure Cycle (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] (n : ℕ) [NeZero n] where
  coord : V ≃ₗ[ℝ] ℂ
  sites : Fin n → V
  angle : ℕ → ℝ
  mono : Monotone angle
  period : ∀ i, angle (i+n) = angle i + 2*π
  drawn : ∀ i, sites (Fin.ofNat n i) = circlePt coord (angle i)

variable {n : ℕ} [NeZero n] [FiniteDimensional ℝ V]

theorem cycle_of_sites (e : V ≃ₗ[ℝ] ℂ) (p : Fin n → V) (hp : ∀ i, ‖p i‖ = 1) :
    ∃ (σ : Equiv.Perm (Fin n)) (C : Cycle V n), C.sites = p ∘ σ := by
  obtain ⟨θ, σ, mono, per, polar⟩ := angular_order e p
  exact ⟨σ, ⟨e, p ∘ σ, θ, mono, per, fun i => by simpa [hp] using polar i⟩, rfl⟩

namespace Cycle

variable (C : Cycle V n)

abbrev point (i : ℕ) := C.sites (Fin.ofNat n i)
abbrev length := perimeter C.coord
def clock (i : ℕ) : ℝ := arcLen C.coord (C.angle 0) (C.angle i) / C.length
def chord (i k : ℕ) : ℝ := ‖C.point (i+k) - C.point i‖
def arc (i k : ℕ) : ℝ := C.clock (i+k) - C.clock i

theorem unit (i : ℕ) : ‖C.point i‖ = 1 := by rw [point, C.drawn, norm_circlePt]

theorem length_pos (hdim : Module.finrank ℝ V = 2) : 0 < C.length := by
  linarith [perimeter_ge_six hdim C.coord]

theorem clock_mono (hdim : Module.finrank ℝ V = 2) : Monotone C.clock := by
  intro i j h
  exact div_le_div_of_nonneg_right (arcLen_mono C.coord (C.mono (Nat.zero_le _)) (C.mono h)) (C.length_pos hdim).le

theorem arc_length (hdim : Module.finrank ℝ V = 2) (i k : ℕ) :
    C.arc i k * C.length = arcLen C.coord (C.angle i) (C.angle (i+k)) := by
  have pos := C.length_pos hdim
  have add := arcLen_add C.coord (C.mono (Nat.zero_le i)) (C.mono (Nat.le_add_right i k))
  dsimp only [arc, clock]; rw [← sub_div, div_mul_cancel₀ _ pos.ne']; linarith

theorem clock_period (hdim : Module.finrank ℝ V = 2) (i : ℕ) :
    C.clock (i+n) = C.clock i + 1 := by
  have h := C.arc_length hdim i n
  rw [C.period, arcLen_full] at h
  change (C.clock (i+n) - C.clock i)*C.length = C.length at h
  have eq := mul_right_cancel₀ (C.length_pos hdim).ne'
    (show (C.clock (i+n)-C.clock i)*C.length = 1*C.length by linarith)
  linarith

theorem point_period (i : ℕ) : C.point (i+n) = C.point i := by
  apply congrArg C.sites; apply Fin.ext; simp [Fin.ofNat]

theorem chord_period (i k : ℕ) : C.chord (i+n) k = C.chord i k := by
  dsimp only [chord]; rw [show i+n+k = i+k+n by omega, C.point_period, C.point_period]

theorem travel (hdim : Module.finrank ℝ V = 2) (i k : ℕ) : C.chord i k ≤ C.arc i k*C.length := by
  rw [C.arc_length hdim]; dsimp only [chord,point]; rw [C.drawn, C.drawn]
  exact dist_le_arcLen C.coord (C.mono (Nat.le_add_right ..))

theorem clock_zero : C.clock 0 = 0 := by simp [clock, arcLen_self]

private theorem half_angle (hdim : Module.finrank ℝ V = 2) {i k : ℕ} (size : k ≤ n)
    (half : C.arc i k ≤ 1/2) : C.angle (i+k) ≤ C.angle i + π := by
  apply (arcLen_le_half_iff C.coord (C.mono (Nat.le_add_right ..)) (by
    have d := (C.mono (Nat.add_le_add_left size i)).trans_eq (C.period i); linarith [pi_pos])).mp
  rw [← C.arc_length hdim]
  linarith [mul_le_mul_of_nonneg_right half (C.length_pos hdim).le]

theorem semicircle (hdim : Module.finrank ℝ V = 2) (i j k : ℕ) (size : j+k ≤ n)
    (h : C.arc i (j+k) ≤ 1/2) : C.chord i j + C.chord (i+j) k ≤ bigLambda V := by
  have ha := C.half_angle hdim size h
  dsimp only [chord,point]; simp only [C.drawn, Nat.add_assoc]
  exact half_walk C.coord (C.mono (by omega)) (C.mono (by omega)) ha

theorem antipodal_lower (hdim : Module.finrank ℝ V = 2) (i k : ℕ) (size : k ≤ n)
    (h : C.arc i k ≤ 1/2) : 2 - (1/2-C.arc i k)*C.length ≤ C.chord i k := by
  have ha := C.half_angle hdim size h
  have travel := dist_le_arcLen C.coord ha
  have total := arcLen_add C.coord (a := C.angle i) (C.mono (Nat.le_add_right i k)) ha
  rw [arcLen_half, ← C.arc_length hdim] at total
  let a := C.point i
  have eq : circlePt C.coord (C.angle i + π) = -a := by rw [circlePt_add_pi]; exact congrArg Neg.neg (C.drawn i).symm
  rw [eq, ← C.drawn] at travel
  have opposite : ‖-a-a‖ = 2 := by
    rw [show -a-a = -((2:ℝ) • a) by module, norm_neg, norm_smul, C.unit]; norm_num
  have tri := norm_sub_le_norm_sub_add_norm_sub (-a) (C.point (i+k)) a
  change _ ≤ ‖-a - C.point (i+k)‖ + C.chord i k at tri
  linarith

theorem quadrilateral (i a b c d : ℕ) (laps : a+b+c+d = n) :
    C.chord i a + C.chord (i+a) b + C.chord (i+a+b) c + C.chord (i+a+b+c) d ≤ 2*bigLambda V := by
  have h := four_boundary_perimeter C.coord
    (C.mono (show i ≤ i+a by omega)) (C.mono (show i+a ≤ i+a+b by omega))
    (C.mono (show i+a+b ≤ i+a+b+c by omega))
    ((C.mono (show i+a+b+c ≤ i+n by omega)).trans_eq (C.period i))
  dsimp only [chord]; rw [show i+a+b+c+d = i+n by omega, C.point_period]
  simpa only [point,C.drawn] using h

theorem sum_shift (f : ℕ → ℝ) (m k : ℕ) (drift : ℝ) (per : ∀ j, f (j+m) = f j + drift) :
    ∑ i ∈ Finset.range m, f (i+k) = (∑ i ∈ Finset.range m, f i) + k*drift := by
  have e1 := Finset.sum_range_add f m k
  have e2 := Finset.sum_range_add f k m
  rw [Nat.add_comm k m] at e2
  have shift : (∑ i ∈ Finset.range k, f (m+i)) = (∑ i ∈ Finset.range k, f i) + k*drift := by
    simp only [Nat.add_comm m _, per, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul]
  rw [shift] at e1
  simp only [Nat.add_comm _ k]
  linarith

theorem sum_chords (a k : ℕ) :
    ∑ i ∈ Finset.range n, C.chord (i+a) k = ∑ i ∈ Finset.range n, C.chord i k := by
  simpa using sum_shift (fun i => C.chord i k) n a 0 (fun i => by simp [C.chord_period])

theorem sum_arcs (hdim : Module.finrank ℝ V = 2) (k : ℕ) : ∑ i ∈ Finset.range n, C.arc i k = k := by
  simp only [arc,Finset.sum_sub_distrib, sum_shift C.clock n k 1 (C.clock_period hdim)]
  ring

theorem radial_budget (hdim : Module.finrank ℝ V = 2) :
    (17/40 : ℝ)*C.length ≤ bigLambda V ∧ C.length/8 ≤ bigLambda V - 2 := by
  have b := two_sqrt_two_le_bigLambda hdim (jamesConst_ge_sqrt_two hdim)
  have circ := perimeter_le_lambda_ratio hdim C.coord
  have sq : (1414/1000 : ℝ) ≤ √2 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have b0 : 0 ≤ bigLambda V := by linarith
  constructor
  · dsimp only [length]; nlinarith [mul_nonneg b0 (sub_nonneg.mpr sq)]
  · dsimp only [length]
    nlinarith [mul_le_mul_of_nonneg_left b (by positivity : 0 ≤ 4*√2), Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]

theorem rotated_nodes (i : ℕ) (T : WTree (Fin n)) (nodes : (T.points : Multiset (Fin n)) = Finset.univ.val) :
    ((T.relabel (fun j => C.point (i+j.val))).points : Multiset V) = Finset.univ.val.map C.sites := by
  let e := Equiv.addLeft (Fin.ofNat n i)
  have idx (j : Fin n) : Fin.ofNat n (i+j.val) = e j := by
    apply Fin.ext; change (i+j.val)%n = (i%n+j.val)%n
    exact (Nat.mod_add_mod ..).symm
  have eq : (fun j : Fin n => C.point (i+j.val)) = C.sites ∘ e := by
    funext j; exact congrArg C.sites (idx j)
  rw [WTree.points_relabel, ← Multiset.map_coe, nodes, eq, ← Multiset.map_map, Multiset.map_univ_val_equiv]

end Cycle
end FreezeTag.Disk.Boundary
