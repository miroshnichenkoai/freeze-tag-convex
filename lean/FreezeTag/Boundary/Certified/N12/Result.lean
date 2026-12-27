import FreezeTag.Boundary.Certified.N12.Proof000
import FreezeTag.Boundary.Certified.N12.Proof001
import FreezeTag.Boundary.Certified.N12.Proof002
import FreezeTag.Boundary.Certified.N12.Proof003
import FreezeTag.Boundary.Certified.N12.Proof004
import FreezeTag.Boundary.Certified.N12.Proof005
import FreezeTag.Boundary.Certified.N12.Proof006
import FreezeTag.Boundary.Certified.N12.Proof007
import FreezeTag.Boundary.Certified.N12.Proof008
import FreezeTag.Boundary.Certified.N12.Proof009
import FreezeTag.Boundary.Certified.N12.Proof010
import FreezeTag.Boundary.Certified.N12.Proof011
import FreezeTag.Boundary.Certified.N12.Proof012
import FreezeTag.Boundary.Certified.N12.Proof013
import FreezeTag.Boundary.Certified.N12.Proof014
import FreezeTag.Boundary.Certified.N12.Proof015

namespace FreezeTag.Disk.Boundary.Certified.N12
open FreezeTag.Disk.Boundary.Certificate

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

theorem complete (x : ℕ → ℝ) : ¬Model.Bad 12 x := by
  apply refute pool program 13797 _ (by decide +kernel) x
  intro i hi
  by_cases cut11702 : i < 11702
  · by_cases cut10560 : i < 10560
    · by_cases cut5280 : i < 5280
      · by_cases cut2640 : i < 2640
        · exact valid0 i (by omega) (by omega)
        · exact valid2640 i (by omega) (by omega)
      · by_cases cut7920 : i < 7920
        · exact valid5280 i (by omega) (by omega)
        · exact valid7920 i (by omega) (by omega)
    · by_cases cut11571 : i < 11571
      · by_cases cut11480 : i < 11480
        · exact valid10560 i (by omega) (by omega)
        · exact valid11480 i (by omega) (by omega)
      · by_cases cut11639 : i < 11639
        · exact valid11571 i (by omega) (by omega)
        · exact valid11639 i (by omega) (by omega)
  · by_cases cut12170 : i < 12170
    · by_cases cut12018 : i < 12018
      · by_cases cut11798 : i < 11798
        · exact valid11702 i (by omega) (by omega)
        · exact valid11798 i (by omega) (by omega)
      · by_cases cut12108 : i < 12108
        · exact valid12018 i (by omega) (by omega)
        · exact valid12108 i (by omega) (by omega)
    · by_cases cut12301 : i < 12301
      · by_cases cut12238 : i < 12238
        · exact valid12170 i (by omega) (by omega)
        · exact valid12238 i (by omega) (by omega)
      · by_cases cut12982 : i < 12982
        · exact valid12301 i (by omega) (by omega)
        · exact valid12982 i (by omega) (by omega)

end FreezeTag.Disk.Boundary.Certified.N12
