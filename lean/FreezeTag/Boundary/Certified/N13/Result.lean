import FreezeTag.Boundary.Certified.N13.Proof000
import FreezeTag.Boundary.Certified.N13.Proof001
import FreezeTag.Boundary.Certified.N13.Proof002
import FreezeTag.Boundary.Certified.N13.Proof003
import FreezeTag.Boundary.Certified.N13.Proof004
import FreezeTag.Boundary.Certified.N13.Proof005
import FreezeTag.Boundary.Certified.N13.Proof006
import FreezeTag.Boundary.Certified.N13.Proof007
import FreezeTag.Boundary.Certified.N13.Proof008
import FreezeTag.Boundary.Certified.N13.Proof009
import FreezeTag.Boundary.Certified.N13.Proof010
import FreezeTag.Boundary.Certified.N13.Proof011

namespace FreezeTag.Disk.Boundary.Certified.N13
open FreezeTag.Disk.Boundary.Certificate

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

theorem complete (x : ℕ → ℝ) : ¬Model.RelayBad 13 x := by
  apply refuteRelays pool program 13277 _ (by decide +kernel) x
  intro i hi
  by_cases cut11565 : i < 11565
  · by_cases cut7920 : i < 7920
    · by_cases cut2640 : i < 2640
      · exact valid0 i (by omega) (by omega)
      · by_cases cut5280 : i < 5280
        · exact valid2640 i (by omega) (by omega)
        · exact valid5280 i (by omega) (by omega)
    · by_cases cut10504 : i < 10504
      · exact valid7920 i (by omega) (by omega)
      · by_cases cut10580 : i < 10580
        · exact valid10504 i (by omega) (by omega)
        · exact valid10580 i (by omega) (by omega)
  · by_cases cut11811 : i < 11811
    · by_cases cut11651 : i < 11651
      · exact valid11565 i (by omega) (by omega)
      · by_cases cut11738 : i < 11738
        · exact valid11651 i (by omega) (by omega)
        · exact valid11738 i (by omega) (by omega)
    · by_cases cut12663 : i < 12663
      · exact valid11811 i (by omega) (by omega)
      · by_cases cut12929 : i < 12929
        · exact valid12663 i (by omega) (by omega)
        · exact valid12929 i (by omega) (by omega)

end FreezeTag.Disk.Boundary.Certified.N13
