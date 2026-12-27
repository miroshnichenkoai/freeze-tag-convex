import FreezeTag.Boundary.CertificateData

namespace FreezeTag.Disk.Boundary.Certificate

private def unpackWord : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, word => (word % 65536) :: unpackWord n (word / 65536)

def packedHints (words : List Nat) (tailSize tailWord : Nat) : List Nat :=
  words.flatMap (unpackWord 16) ++ unpackWord tailSize tailWord

end FreezeTag.Disk.Boundary.Certificate
