import FreezeTag.Boundary.Obstruction
import FreezeTag.Boundary.RelayModel
import FreezeTag.DiskRelays

open Real Set
noncomputable section
namespace FreezeTag.Disk.Boundary
open FreezeTag.Arc (evalF)

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
variable {n : ℕ} [NeZero n]

private theorem add_index (n a b : ℕ) [NeZero n] :
    Fin.ofNat n a + Fin.ofNat n b = Fin.ofNat n (a + b) :=
  Fin.ext (Nat.add_mod ..).symm

private theorem Cycle.next_edge (C : Cycle V n) (i : ℕ) :
    ‖C.sites (Fin.ofNat n i + 1) - C.sites (Fin.ofNat n i)‖ = C.chord i 1 := by
  change ‖C.sites (Fin.ofNat n i + Fin.ofNat n 1) - _‖ = _
  rw [add_index]
  rfl

private theorem Cycle.tour_le {k : ℕ} (C : Cycle V (k + 2)) (hdim : Module.finrank ℝ V = 2) :
    tourLength C.sites ≤ C.length := by
  have edges (i : Fin (k + 2)) : ‖C.sites (i + 1) - C.sites i‖ = C.chord i.val 1 := by
    have eq : Fin.ofNat (k + 2) i.val = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
    simpa only [eq] using C.next_edge i.val
  simp only [tourLength, edges]
  rw [Fin.sum_univ_eq_sum_range (fun i => C.chord i 1) (k + 2)]
  have h := Finset.sum_le_sum (s := Finset.range (k + 2)) (fun i _ => C.travel hdim i 1)
  rw [← Finset.sum_mul, C.sum_arcs hdim] at h
  simpa only [Nat.cast_one, one_mul] using h

private theorem Cycle.start_le (C : Cycle V n) (hdim : Module.finrank ℝ V = 2) (i : ℕ) :
    relayStart C.sites (Fin.ofNat n i) ≤ (C.arc i 4 + C.arc (i + 1) 2) * C.length := by
  let d (j : Fin n) := ‖C.sites (j + 1) - C.sites j‖
  have edge (k : ℕ) : d (Fin.ofNat n i + Fin.ofNat n k) = C.chord (i + k) 1 := by
    rw [add_index]
    exact C.next_edge _
  change d (Fin.ofNat n i) + 2 * d (Fin.ofNat n i + Fin.ofNat n 1) +
    2 * d (Fin.ofNat n i + Fin.ofNat n 2) + d (Fin.ofNat n i + Fin.ofNat n 3) ≤ _
  rw [edge, edge, edge, show d (Fin.ofNat n i) = C.chord i 1 from C.next_edge i]
  have telescopes : C.arc i 4 + C.arc (i + 1) 2 =
      C.arc i 1 + 2 * C.arc (i + 1) 1 + 2 * C.arc (i + 2) 1 + C.arc (i + 3) 1 := by
    dsimp only [Cycle.arc]
    simp only [Nat.add_assoc]
    norm_num
    ring
  rw [telescopes]
  linarith [C.travel hdim i 1, C.travel hdim (i + 1) 1, C.travel hdim (i + 2) 1,
    C.travel hdim (i + 3) 1]

private theorem Cycle.small_start (C : Cycle V n) (hdim : Module.finrank ℝ V = 2) (five : 5 ≤ n)
    (i : ℕ) (short : C.arc i 4 + C.arc (i + 1) 2 ≤ 5936 / 16800) : C.Safe := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 5 := ⟨n - 5, by omega⟩
  have start := (C.start_le hdim i).trans (mul_le_mul_of_nonneg_right short (C.length_pos hdim).le)
  have length := C.tour_le hdim
  have root := two_sqrt_two_le_bigLambda hdim (jamesConst_ge_sqrt_two hdim)
  have sq : (7071 / 5000 : ℝ) ≤ √2 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have pos : 0 ≤ bigLambda V := by linarith
  have geometry := perimeter_le_lambda_ratio hdim C.coord
  have ratio : C.length ≤ 2929 / 1250 * bigLambda V := by
    change perimeter C.coord ≤ _
    nlinarith [mul_nonneg pos (sub_nonneg.mpr sq)]
  have unit (j : Fin (k + 5)) : ‖C.sites j‖ = 1 := by
    have eq : Fin.ofNat (k + 5) j.val = j := Fin.ext (Nat.mod_eq_of_lt j.isLt)
    simpa only [Cycle.point, eq] using C.unit j.val
  apply metric_relay_block C.sites 1 2 (bigLambda V) (fun j => (unit j).le)
    (fun j l => ?_) (Fin.ofNat _ i) (by linarith [(C.radial_budget hdim).1, C.length_pos hdim])
    (by linarith)
  linarith [norm_sub_le (C.sites j) (C.sites l), unit j, unit l]

theorem failed_relay_model (C : Cycle V n) (hdim : Module.finrank ℝ V = 2) (five : 5 ≤ n)
    (minimum : ∀ i, C.arc 0 1 ≤ C.arc i 1) (bad : ¬C.Safe) : Model.RelayBad n C.readings := by
  intro b mem
  rcases List.mem_append.mp mem with old | new
  · exact failed_model C hdim (by omega) minimum bad b old
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp new
  have nonzero := NeZero.pos n
  let row := Model.lt (Model.constant n 5936)
    ((Model.offset n i 4).add (Model.offset n ((i + 1) % n) 2))
  refine ⟨[row], by simp [row, Model.relayBlock], ?_⟩
  intro q hq
  have eq : q = row := List.mem_singleton.mp hq
  rw [eq, Model.lt_holds, Model.eval_constant, FreezeTag.Arc.evalF_add,
    C.eval_offset hdim (List.mem_range.mp hi) (by omega),
    C.eval_offset hdim (Nat.mod_lt _ nonzero) (by omega)]
  have period := periodic_mod (fun j => C.arc j 2) n (fun j => C.arc_period hdim j 2) (i + 1)
  dsimp only [Cycle.ticks]
  rw [period]
  by_contra! h
  exact bad (C.small_start hdim five i (by norm_num at h; linarith))

theorem sphere_of_relay_refutation (hdim : Module.finrank ℝ V = 2) (five : 5 ≤ n)
    (test : ∀ x : ℕ → ℝ, ¬Model.RelayBad n x) (p : Fin n → V) (hp : ∀ i, ‖p i‖ = 1) :
    ∃ T : WTree V, (T.points : Multiset V) = Finset.univ.val.map p ∧ T.span 0 ≤ 1 + bigLambda V := by
  let e : V ≃ₗ[ℝ] ℂ := LinearEquiv.ofFinrankEq V ℂ (by rw [hdim, Complex.finrank_real_complex])
  obtain ⟨σ, C, sites⟩ := cycle_of_sites e p hp
  obtain ⟨D, same, minimum⟩ := C.shortest_rotation hdim
  have safe : D.Safe := Classical.byContradiction (fun h => test _ (failed_relay_model D hdim five minimum h))
  obtain ⟨T, nodes, ht⟩ := safe
  rw [same, sites, ← Multiset.map_map, Multiset.map_univ_val_equiv] at nodes
  exact ⟨T, nodes, ht⟩

end FreezeTag.Disk.Boundary
