import FreezeTag.Boundary.RelayObstruction
import FreezeTag.Boundary.Certified.N10.Result
import FreezeTag.Boundary.Certified.N11.Result
import FreezeTag.Boundary.Certified.N12.Result
import FreezeTag.Boundary.Certified.N13.Result
import FreezeTag.Boundary.Certified.N14.Result
import FreezeTag.Boundary.Certified.N15.Result
import FreezeTag.Boundary.Certified.N16.Result

open Real Set
noncomputable section
namespace FreezeTag.Disk

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

private theorem boundary_refutations {n : ℕ} (lo : 10 ≤ n) (hi : n ≤ 12) (x : ℕ → ℝ) :
    ¬Boundary.Model.Bad n x := by
  interval_cases n
  · exact Boundary.Certified.N10.complete x
  · exact Boundary.Certified.N11.complete x
  · exact Boundary.Certified.N12.complete x

theorem sphere_ten_to_sixteen (hdim : Module.finrank ℝ V = 2) {n : ℕ} (lo : 10 ≤ n) (hi : n ≤ 16)
    (p : Fin n → V) (hp : ∀ i, ‖p i‖ = 1) :
    ∃ T : WTree V, (T.points : Multiset V) = Finset.univ.val.map p ∧ T.span 0 ≤ 1 + bigLambda V := by
  letI : NeZero n := ⟨by omega⟩
  by_cases small : n ≤ 12
  · exact Boundary.sphere_of_refutation hdim (by omega) (boundary_refutations lo small) p hp
  · apply Boundary.sphere_of_relay_refutation hdim (by omega) _ p hp
    rcases (show n = 13 ∨ n = 14 ∨ n = 15 ∨ n = 16 by omega) with rfl | rfl | rfl | rfl
    · exact Boundary.Certified.N13.complete
    · exact Boundary.Certified.N14.complete
    · exact Boundary.Certified.N15.complete
    · exact Boundary.Certified.N16.complete

theorem convex_all_sizes (hdim : Module.finrank ℝ V = 2) (P : Finset V)
    (hp : ∀ p ∈ P, ‖p‖ ≤ 1) (boundary : ∀ p ∈ P, p ∈ frontier (convexHull ℝ (P : Set V))) :
    ∃ T : WTree V, (T.points : Multiset V) = P.val ∧ T.span 0 ≤ 1 + bigLambda V := by
  by_cases small : P.card ≤ 9
  · obtain ⟨T,hm,hd,ht⟩ := convex_disk_le_nine hdim P hp boundary small
    exact ⟨T,(site_nodes P T).mpr ⟨hm,hd⟩,ht⟩
  by_cases large : 17 ≤ P.card
  · exact convex_ge_seventeen hdim P large hp boundary
  obtain ⟨T,hm,hd,ht⟩ := convex_of_boundary hdim P hp boundary (B := 1+bigLambda V) (by
    intro Q unit size
    let τ := Q.equivFin.symm
    obtain ⟨T,nodes,limit⟩ := sphere_ten_to_sixteen hdim (by omega : 10 ≤ Q.card) (by omega)
      (Subtype.val ∘ τ) (fun i => unit _ (τ i).property)
    rw [← Multiset.map_map,Multiset.map_univ_val_equiv,Finset.univ_eq_attach,
      Finset.attach_val,Multiset.attach_map_val] at nodes
    obtain ⟨mem,uniq⟩ := (site_nodes Q T).mp nodes
    exact ⟨T,mem,uniq,limit⟩)
  exact ⟨T,(site_nodes P T).mpr ⟨hm,hd⟩,ht⟩

end FreezeTag.Disk
