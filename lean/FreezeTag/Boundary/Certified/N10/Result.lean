import FreezeTag.Boundary.Certified.N10.Proof000
import FreezeTag.Boundary.Certified.N10.Proof001
import FreezeTag.Boundary.Certified.N10.Proof002
import FreezeTag.Boundary.Certified.N10.Proof003
import FreezeTag.Boundary.Certified.N10.Proof004
import FreezeTag.Boundary.Certified.N10.Proof005
import FreezeTag.Boundary.Certified.N10.Proof006
import FreezeTag.Boundary.Certified.N10.Proof007

namespace FreezeTag.Disk.Boundary.Certified.N10
open FreezeTag.Disk.Boundary.Certificate

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

theorem complete (x : ℕ → ℝ) : ¬Model.Bad 10 x := by
  apply refute pool program 7441 _ (by decide +kernel) x
  intro i hi
  by_cases cut6186 : i < 6186
  · by_cases cut5280 : i < 5280
    · by_cases cut2640 : i < 2640
      · exact valid0 i (by omega) (by omega)
      · exact valid2640 i (by omega) (by omega)
    · by_cases cut6069 : i < 6069
      · exact valid5280 i (by omega) (by omega)
      · exact valid6069 i (by omega) (by omega)
  · by_cases cut6671 : i < 6671
    · by_cases cut6579 : i < 6579
      · exact valid6186 i (by omega) (by omega)
      · exact valid6579 i (by omega) (by omega)
    · by_cases cut7263 : i < 7263
      · exact valid6671 i (by omega) (by omega)
      · exact valid7263 i (by omega) (by omega)

end FreezeTag.Disk.Boundary.Certified.N10
