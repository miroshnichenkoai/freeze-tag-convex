import FreezeTag.Boundary.Certified.N16.Proof000
import FreezeTag.Boundary.Certified.N16.Proof001
import FreezeTag.Boundary.Certified.N16.Proof002
import FreezeTag.Boundary.Certified.N16.Proof003
import FreezeTag.Boundary.Certified.N16.Proof004
import FreezeTag.Boundary.Certified.N16.Proof005
import FreezeTag.Boundary.Certified.N16.Proof006
import FreezeTag.Boundary.Certified.N16.Proof007
import FreezeTag.Boundary.Certified.N16.Proof008
import FreezeTag.Boundary.Certified.N16.Proof009
import FreezeTag.Boundary.Certified.N16.Proof010
import FreezeTag.Boundary.Certified.N16.Proof011
import FreezeTag.Boundary.Certified.N16.Proof012
import FreezeTag.Boundary.Certified.N16.Proof013
import FreezeTag.Boundary.Certified.N16.Proof014
import FreezeTag.Boundary.Certified.N16.Proof015
import FreezeTag.Boundary.Certified.N16.Proof016
import FreezeTag.Boundary.Certified.N16.Proof017
import FreezeTag.Boundary.Certified.N16.Proof018
import FreezeTag.Boundary.Certified.N16.Proof019

namespace FreezeTag.Disk.Boundary.Certified.N16
open FreezeTag.Disk.Boundary.Certificate

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

theorem complete (x : ℕ → ℝ) : ¬Model.RelayBad 16 x := by
  apply refuteRelays pool program 22173 _ (by decide +kernel) x
  intro i hi
  by_cases cut14411 : i < 14411
  · by_cases cut11002 : i < 11002
    · by_cases cut5280 : i < 5280
      · by_cases cut2640 : i < 2640
        · exact valid0 i (by omega) (by omega)
        · exact valid2640 i (by omega) (by omega)
      · by_cases cut7920 : i < 7920
        · exact valid5280 i (by omega) (by omega)
        · by_cases cut10465 : i < 10465
          · exact valid7920 i (by omega) (by omega)
          · exact valid10465 i (by omega) (by omega)
    · by_cases cut12358 : i < 12358
      · by_cases cut11417 : i < 11417
        · exact valid11002 i (by omega) (by omega)
        · exact valid11417 i (by omega) (by omega)
      · by_cases cut13259 : i < 13259
        · exact valid12358 i (by omega) (by omega)
        · by_cases cut13769 : i < 13769
          · exact valid13259 i (by omega) (by omega)
          · exact valid13769 i (by omega) (by omega)
  · by_cases cut17745 : i < 17745
    · by_cases cut15518 : i < 15518
      · by_cases cut15002 : i < 15002
        · exact valid14411 i (by omega) (by omega)
        · exact valid15002 i (by omega) (by omega)
      · by_cases cut16283 : i < 16283
        · exact valid15518 i (by omega) (by omega)
        · by_cases cut16943 : i < 16943
          · exact valid16283 i (by omega) (by omega)
          · exact valid16943 i (by omega) (by omega)
    · by_cases cut19419 : i < 19419
      · by_cases cut18582 : i < 18582
        · exact valid17745 i (by omega) (by omega)
        · exact valid18582 i (by omega) (by omega)
      · by_cases cut20472 : i < 20472
        · exact valid19419 i (by omega) (by omega)
        · by_cases cut20865 : i < 20865
          · exact valid20472 i (by omega) (by omega)
          · exact valid20865 i (by omega) (by omega)

end FreezeTag.Disk.Boundary.Certified.N16
