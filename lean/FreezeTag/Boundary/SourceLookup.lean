import FreezeTag.Boundary.RelayModel

namespace FreezeTag.Disk.Boundary.Certificate
open FreezeTag.Disk.Boundary.Model

private def blockAt (n b : Nat) : Block := (relayBlocks n)[b]?.getD []
private def rowsList (n b j : Nat) := (blockAt n b)[j]?.getD []

private theorem block_eq (n b : Nat) :
    options (compiledRelays n) b = ((blockAt n b).map List.toArray).toArray := by
  by_cases available : b < (relayBlocks n).length <;> simp [options, compiledRelays, blockAt, available]

private theorem rows_eq (n b j : Nat) :
    rowsAt (compiledRelays n) b j = (rowsList n b j).toArray := by
  by_cases available : j < (blockAt n b).length <;> simp [rowsAt, block_eq, rowsList, available]

private def sourceStep (p : Pool) (n : Nat) (program : Nat → Step) (i : Nat) : Bool :=
  match program i with
  | .choose b count => decide (b < (relayBlocks n).length ∧ count = (blockAt n b).length)
  | .useRow b j k l => decide (l / 2 % 2 = 0 ∧ (rowsList n b j)[k]? = some (rowOf p l))
  | _ => valid p (compiledRelays n) program i

private theorem sourceStep_eq (p : Pool) (n : Nat) (program : Nat → Step) (i : Nat) :
    sourceStep p n program i = valid p (compiledRelays n) program i := by
  unfold sourceStep
  cases h : program i with
  | choose b count =>
    have length : (compiledRelays n).size = (relayBlocks n).length := by simp [compiledRelays]
    simp [valid, h, block_eq, length]
  | useRow b j k l => simp [valid, h, rows_eq]
  | _ => rfl

def sourceRange (p : Pool) (n : Nat) (program : Nat → Step) (start size : Nat) : Bool :=
  (List.range size).all (fun i => sourceStep p n program (start+i))

theorem sourceRange_at {p : Pool} {n : Nat} {prog : Nat → Step} {a count i : Nat}
    (ok : sourceRange p n prog a count = true) (lo : a ≤ i) (hi : i < a + count) :
    valid p (compiledRelays n) prog i = true := by
  apply checkRange_at (a := a) (count := count) _ lo hi
  simpa only [sourceRange, sourceStep_eq, checkRange] using ok

end FreezeTag.Disk.Boundary.Certificate
