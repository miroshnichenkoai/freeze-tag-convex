import FreezeTag.Boundary.Certified.N15.Proof000
import FreezeTag.Boundary.Certified.N15.Proof001
import FreezeTag.Boundary.Certified.N15.Proof002
import FreezeTag.Boundary.Certified.N15.Proof003
import FreezeTag.Boundary.Certified.N15.Proof004
import FreezeTag.Boundary.Certified.N15.Proof005
import FreezeTag.Boundary.Certified.N15.Proof006
import FreezeTag.Boundary.Certified.N15.Proof007
import FreezeTag.Boundary.Certified.N15.Proof008
import FreezeTag.Boundary.Certified.N15.Proof009
import FreezeTag.Boundary.Certified.N15.Proof010
import FreezeTag.Boundary.Certified.N15.Proof011
import FreezeTag.Boundary.Certified.N15.Proof012
import FreezeTag.Boundary.Certified.N15.Proof013
import FreezeTag.Boundary.Certified.N15.Proof014
import FreezeTag.Boundary.Certified.N15.Proof015
import FreezeTag.Boundary.Certified.N15.Proof016
import FreezeTag.Boundary.Certified.N15.Proof017
import FreezeTag.Boundary.Certified.N15.Proof018
import FreezeTag.Boundary.Certified.N15.Proof019
import FreezeTag.Boundary.Certified.N15.Proof020
import FreezeTag.Boundary.Certified.N15.Proof021
import FreezeTag.Boundary.Certified.N15.Proof022
import FreezeTag.Boundary.Certified.N15.Proof023
import FreezeTag.Boundary.Certified.N15.Proof024
import FreezeTag.Boundary.Certified.N15.Proof025
import FreezeTag.Boundary.Certified.N15.Proof026
import FreezeTag.Boundary.Certified.N15.Proof027
import FreezeTag.Boundary.Certified.N15.Proof028
import FreezeTag.Boundary.Certified.N15.Proof029
import FreezeTag.Boundary.Certified.N15.Proof030
import FreezeTag.Boundary.Certified.N15.Proof031
import FreezeTag.Boundary.Certified.N15.Proof032
import FreezeTag.Boundary.Certified.N15.Proof033
import FreezeTag.Boundary.Certified.N15.Proof034
import FreezeTag.Boundary.Certified.N15.Proof035
import FreezeTag.Boundary.Certified.N15.Proof036
import FreezeTag.Boundary.Certified.N15.Proof037

namespace FreezeTag.Disk.Boundary.Certified.N15
open FreezeTag.Disk.Boundary.Certificate

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

theorem complete (x : ℕ → ℝ) : ¬Model.RelayBad 15 x := by
  apply refuteRelays pool program 40332 _ (by decide +kernel) x
  intro i hi
  by_cases cut25429 : i < 25429
  · by_cases cut17553 : i < 17553
    · by_cases cut10560 : i < 10560
      · by_cases cut5280 : i < 5280
        · by_cases cut2640 : i < 2640
          · exact valid0 i (by omega) (by omega)
          · exact valid2640 i (by omega) (by omega)
        · by_cases cut7920 : i < 7920
          · exact valid5280 i (by omega) (by omega)
          · exact valid7920 i (by omega) (by omega)
      · by_cases cut14873 : i < 14873
        · by_cases cut13198 : i < 13198
          · exact valid10560 i (by omega) (by omega)
          · exact valid13198 i (by omega) (by omega)
        · by_cases cut15582 : i < 15582
          · exact valid14873 i (by omega) (by omega)
          · by_cases cut16333 : i < 16333
            · exact valid15582 i (by omega) (by omega)
            · exact valid16333 i (by omega) (by omega)
    · by_cases cut21870 : i < 21870
      · by_cases cut18721 : i < 18721
        · by_cases cut18135 : i < 18135
          · exact valid17553 i (by omega) (by omega)
          · exact valid18135 i (by omega) (by omega)
        · by_cases cut19860 : i < 19860
          · exact valid18721 i (by omega) (by omega)
          · by_cases cut20934 : i < 20934
            · exact valid19860 i (by omega) (by omega)
            · exact valid20934 i (by omega) (by omega)
      · by_cases cut23055 : i < 23055
        · by_cases cut22409 : i < 22409
          · exact valid21870 i (by omega) (by omega)
          · exact valid22409 i (by omega) (by omega)
        · by_cases cut23820 : i < 23820
          · exact valid23055 i (by omega) (by omega)
          · by_cases cut24956 : i < 24956
            · exact valid23820 i (by omega) (by omega)
            · exact valid24956 i (by omega) (by omega)
  · by_cases cut32503 : i < 32503
    · by_cases cut28032 : i < 28032
      · by_cases cut26177 : i < 26177
        · by_cases cut25840 : i < 25840
          · exact valid25429 i (by omega) (by omega)
          · exact valid25840 i (by omega) (by omega)
        · by_cases cut26756 : i < 26756
          · exact valid26177 i (by omega) (by omega)
          · exact valid26756 i (by omega) (by omega)
      · by_cases cut29853 : i < 29853
        · by_cases cut28976 : i < 28976
          · exact valid28032 i (by omega) (by omega)
          · exact valid28976 i (by omega) (by omega)
        · by_cases cut30857 : i < 30857
          · exact valid29853 i (by omega) (by omega)
          · by_cases cut31455 : i < 31455
            · exact valid30857 i (by omega) (by omega)
            · exact valid31455 i (by omega) (by omega)
    · by_cases cut36744 : i < 36744
      · by_cases cut34295 : i < 34295
        · by_cases cut33586 : i < 33586
          · exact valid32503 i (by omega) (by omega)
          · exact valid33586 i (by omega) (by omega)
        · by_cases cut34925 : i < 34925
          · exact valid34295 i (by omega) (by omega)
          · by_cases cut35666 : i < 35666
            · exact valid34925 i (by omega) (by omega)
            · exact valid35666 i (by omega) (by omega)
      · by_cases cut39074 : i < 39074
        · by_cases cut36964 : i < 36964
          · exact valid36744 i (by omega) (by omega)
          · exact valid36964 i (by omega) (by omega)
        · by_cases cut39305 : i < 39305
          · exact valid39074 i (by omega) (by omega)
          · by_cases cut40053 : i < 40053
            · exact valid39305 i (by omega) (by omega)
            · exact valid40053 i (by omega) (by omega)

end FreezeTag.Disk.Boundary.Certified.N15
