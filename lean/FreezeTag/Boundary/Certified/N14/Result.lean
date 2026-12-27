import FreezeTag.Boundary.Certified.N14.Proof000
import FreezeTag.Boundary.Certified.N14.Proof001
import FreezeTag.Boundary.Certified.N14.Proof002
import FreezeTag.Boundary.Certified.N14.Proof003
import FreezeTag.Boundary.Certified.N14.Proof004
import FreezeTag.Boundary.Certified.N14.Proof005
import FreezeTag.Boundary.Certified.N14.Proof006
import FreezeTag.Boundary.Certified.N14.Proof007
import FreezeTag.Boundary.Certified.N14.Proof008
import FreezeTag.Boundary.Certified.N14.Proof009
import FreezeTag.Boundary.Certified.N14.Proof010
import FreezeTag.Boundary.Certified.N14.Proof011
import FreezeTag.Boundary.Certified.N14.Proof012
import FreezeTag.Boundary.Certified.N14.Proof013

namespace FreezeTag.Disk.Boundary.Certified.N14
open FreezeTag.Disk.Boundary.Certificate

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

theorem complete (x : ℕ → ℝ) : ¬Model.RelayBad 14 x := by
  apply refuteRelays pool program 19571 _ (by decide +kernel) x
  intro i hi
  by_cases cut15618 : i < 15618
  · by_cases cut7920 : i < 7920
    · by_cases cut2640 : i < 2640
      · exact valid0 i (by omega) (by omega)
      · by_cases cut5280 : i < 5280
        · exact valid2640 i (by omega) (by omega)
        · exact valid5280 i (by omega) (by omega)
    · by_cases cut13200 : i < 13200
      · by_cases cut10560 : i < 10560
        · exact valid7920 i (by omega) (by omega)
        · exact valid10560 i (by omega) (by omega)
      · by_cases cut15500 : i < 15500
        · exact valid13200 i (by omega) (by omega)
        · exact valid15500 i (by omega) (by omega)
  · by_cases cut16180 : i < 16180
    · by_cases cut15688 : i < 15688
      · exact valid15618 i (by omega) (by omega)
      · by_cases cut15777 : i < 15777
        · exact valid15688 i (by omega) (by omega)
        · exact valid15777 i (by omega) (by omega)
    · by_cases cut17690 : i < 17690
      · by_cases cut17288 : i < 17288
        · exact valid16180 i (by omega) (by omega)
        · exact valid17288 i (by omega) (by omega)
      · by_cases cut19510 : i < 19510
        · exact valid17690 i (by omega) (by omega)
        · exact valid19510 i (by omega) (by omega)

end FreezeTag.Disk.Boundary.Certified.N14
