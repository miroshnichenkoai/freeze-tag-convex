import FreezeTag.Boundary.Certified.N11.Proof000
import FreezeTag.Boundary.Certified.N11.Proof001
import FreezeTag.Boundary.Certified.N11.Proof002
import FreezeTag.Boundary.Certified.N11.Proof003
import FreezeTag.Boundary.Certified.N11.Proof004
import FreezeTag.Boundary.Certified.N11.Proof005
import FreezeTag.Boundary.Certified.N11.Proof006
import FreezeTag.Boundary.Certified.N11.Proof007
import FreezeTag.Boundary.Certified.N11.Proof008
import FreezeTag.Boundary.Certified.N11.Proof009

namespace FreezeTag.Disk.Boundary.Certified.N11
open FreezeTag.Disk.Boundary.Certificate

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

theorem complete (x : ℕ → ℝ) : ¬Model.Bad 11 x := by
  apply refute pool program 9644 _ (by decide +kernel) x
  intro i hi
  by_cases cut8209 : i < 8209
  · by_cases cut5280 : i < 5280
    · by_cases cut2640 : i < 2640
      · exact valid0 i (by omega) (by omega)
      · exact valid2640 i (by omega) (by omega)
    · by_cases cut7920 : i < 7920
      · exact valid5280 i (by omega) (by omega)
      · by_cases cut8104 : i < 8104
        · exact valid7920 i (by omega) (by omega)
        · exact valid8104 i (by omega) (by omega)
  · by_cases cut8368 : i < 8368
    · by_cases cut8296 : i < 8296
      · exact valid8209 i (by omega) (by omega)
      · exact valid8296 i (by omega) (by omega)
    · by_cases cut9258 : i < 9258
      · exact valid8368 i (by omega) (by omega)
      · by_cases cut9407 : i < 9407
        · exact valid9258 i (by omega) (by omega)
        · exact valid9407 i (by omega) (by omega)

end FreezeTag.Disk.Boundary.Certified.N11
