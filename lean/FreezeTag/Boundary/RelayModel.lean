import FreezeTag.Boundary.Certificate

namespace FreezeTag.Disk.Boundary.Model

def relayBlock (n i : ℕ) : Block :=
  [[lt (constant n 5936) ((offset n i 4).add (offset n ((i + 1) % n) 2))]]

def relayBlocks (n : ℕ) : List Block := blocks n ++ (List.range n).map (relayBlock n)

def RelayBad (n : ℕ) (x : ℕ → ℝ) : Prop := ∀ b ∈ relayBlocks n, BlockHolds x b

end FreezeTag.Disk.Boundary.Model

namespace FreezeTag.Disk.Boundary.Certificate
open FreezeTag.Lin FreezeTag.Disk.Boundary.Model

def compiledRelays (n : ℕ) : Options :=
  ((relayBlocks n).map (fun b => (b.map List.toArray).toArray)).toArray

theorem refuteRelays {n : ℕ} (p : Pool) (program : ℕ → Step) (last : ℕ)
    (ok : ∀ i ≤ last, valid p (compiledRelays n) program i = true)
    (empty : (program last).clause (compiledRelays n) = []) (x : ℕ → ℝ) : ¬RelayBad n x := by
  intro h
  let bs := compiledRelays n
  have witnesses (b : ℕ) (hb : b < bs.size) :
      ∃ j < (options bs b).size, AllHold (rowsAt bs b j).toList x := by
    have bound : b < (relayBlocks n).length := by simpa [bs, compiledRelays] using hb
    obtain ⟨alt, mem, truth⟩ := h _ (List.getElem_mem bound)
    obtain ⟨j, hj, eq⟩ := List.mem_iff_getElem.mp mem
    have opts : options bs b = ((relayBlocks n)[b].map List.toArray).toArray := by
      simp [options, bs, compiledRelays, bound]
    exact ⟨j, by simpa [opts] using hj, by simpa [rowsAt, opts, hj, eq] using truth⟩
  have step (i : ℕ) (bound : i ≤ last) : Holds (valuation p bs x) ((program i).clause bs) := by
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      exact verified_step p bs program x witnesses i (ok i bound) (fun j hj => ih j hj (by omega))
  have no := step last le_rfl
  change Holds _ ((program last).clause (compiledRelays n)) at no
  rw [empty] at no
  simpa [Holds] using no

end FreezeTag.Disk.Boundary.Certificate
