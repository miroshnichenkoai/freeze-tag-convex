namespace FreezeTag.Disk.Boundary.Certificate

abbrev Clause := List Nat
abbrev Pool := Array (List Int)

inductive Step where
  | choose (block count : Nat)
  | useRow (block option row lit : Nat)
  | conflict (terms : List (Nat × Nat))
  | derive (target : Clause) (hints : List Nat)
deriving Inhabited

end FreezeTag.Disk.Boundary.Certificate
