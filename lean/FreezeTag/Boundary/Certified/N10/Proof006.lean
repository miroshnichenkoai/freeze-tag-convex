import FreezeTag.Boundary.Certificate
import FreezeTag.Boundary.Certified.N10.Program

namespace FreezeTag.Disk.Boundary.Certified.N10
open FreezeTag.Disk.Boundary.Certificate

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

private theorem step6671 : checkRange pool (compiled 10) program 6671 1 = true := by
  decide +kernel

private theorem step6672 : checkRange pool (compiled 10) program 6672 1 = true := by
  decide +kernel

private theorem step6673 : checkRange pool (compiled 10) program 6673 1 = true := by
  decide +kernel

private theorem step6674 : checkRange pool (compiled 10) program 6674 6 = true := by
  decide +kernel

private theorem step6680 : checkRange pool (compiled 10) program 6680 1 = true := by
  decide +kernel

private theorem step6681 : checkRange pool (compiled 10) program 6681 1 = true := by
  decide +kernel

private theorem step6682 : checkRange pool (compiled 10) program 6682 1 = true := by
  decide +kernel

private theorem step6683 : checkRange pool (compiled 10) program 6683 2 = true := by
  decide +kernel

private theorem step6685 : checkRange pool (compiled 10) program 6685 2 = true := by
  decide +kernel

private theorem step6687 : checkRange pool (compiled 10) program 6687 1 = true := by
  decide +kernel

private theorem step6688 : checkRange pool (compiled 10) program 6688 2 = true := by
  decide +kernel

private theorem step6690 : checkRange pool (compiled 10) program 6690 3 = true := by
  decide +kernel

private theorem step6693 : checkRange pool (compiled 10) program 6693 1 = true := by
  decide +kernel

private theorem step6694 : checkRange pool (compiled 10) program 6694 1 = true := by
  decide +kernel

private theorem step6695 : checkRange pool (compiled 10) program 6695 1 = true := by
  decide +kernel

private theorem step6696 : checkRange pool (compiled 10) program 6696 1 = true := by
  decide +kernel

private theorem step6697 : checkRange pool (compiled 10) program 6697 1 = true := by
  decide +kernel

private theorem step6698 : checkRange pool (compiled 10) program 6698 2 = true := by
  decide +kernel

private theorem step6700 : checkRange pool (compiled 10) program 6700 1 = true := by
  decide +kernel

private theorem step6701 : checkRange pool (compiled 10) program 6701 3 = true := by
  decide +kernel

private theorem step6704 : checkRange pool (compiled 10) program 6704 1 = true := by
  decide +kernel

private theorem step6705 : checkRange pool (compiled 10) program 6705 27 = true := by
  decide +kernel

private theorem step6732 : checkRange pool (compiled 10) program 6732 48 = true := by
  decide +kernel

private theorem step6780 : checkRange pool (compiled 10) program 6780 48 = true := by
  decide +kernel

private theorem step6828 : checkRange pool (compiled 10) program 6828 48 = true := by
  decide +kernel

private theorem step6876 : checkRange pool (compiled 10) program 6876 48 = true := by
  decide +kernel

private theorem step6924 : checkRange pool (compiled 10) program 6924 48 = true := by
  decide +kernel

private theorem step6972 : checkRange pool (compiled 10) program 6972 14 = true := by
  decide +kernel

private theorem step6986 : checkRange pool (compiled 10) program 6986 1 = true := by
  decide +kernel

private theorem step6987 : checkRange pool (compiled 10) program 6987 1 = true := by
  decide +kernel

private theorem step6988 : checkRange pool (compiled 10) program 6988 1 = true := by
  decide +kernel

private theorem step6989 : checkRange pool (compiled 10) program 6989 1 = true := by
  decide +kernel

private theorem step6990 : checkRange pool (compiled 10) program 6990 1 = true := by
  decide +kernel

private theorem step6991 : checkRange pool (compiled 10) program 6991 1 = true := by
  decide +kernel

private theorem step6992 : checkRange pool (compiled 10) program 6992 1 = true := by
  decide +kernel

private theorem step6993 : checkRange pool (compiled 10) program 6993 1 = true := by
  decide +kernel

private theorem step6994 : checkRange pool (compiled 10) program 6994 1 = true := by
  decide +kernel

private theorem step6995 : checkRange pool (compiled 10) program 6995 1 = true := by
  decide +kernel

private theorem step6996 : checkRange pool (compiled 10) program 6996 2 = true := by
  decide +kernel

private theorem step6998 : checkRange pool (compiled 10) program 6998 5 = true := by
  decide +kernel

private theorem step7003 : checkRange pool (compiled 10) program 7003 1 = true := by
  decide +kernel

private theorem step7004 : checkRange pool (compiled 10) program 7004 48 = true := by
  decide +kernel

private theorem step7052 : checkRange pool (compiled 10) program 7052 48 = true := by
  decide +kernel

private theorem step7100 : checkRange pool (compiled 10) program 7100 48 = true := by
  decide +kernel

private theorem step7148 : checkRange pool (compiled 10) program 7148 48 = true := by
  decide +kernel

private theorem step7196 : checkRange pool (compiled 10) program 7196 48 = true := by
  decide +kernel

private theorem step7244 : checkRange pool (compiled 10) program 7244 9 = true := by
  decide +kernel

private theorem step7253 : checkRange pool (compiled 10) program 7253 1 = true := by
  decide +kernel

private theorem step7254 : checkRange pool (compiled 10) program 7254 1 = true := by
  decide +kernel

private theorem step7255 : checkRange pool (compiled 10) program 7255 3 = true := by
  decide +kernel

private theorem step7258 : checkRange pool (compiled 10) program 7258 1 = true := by
  decide +kernel

private theorem step7259 : checkRange pool (compiled 10) program 7259 1 = true := by
  decide +kernel

private theorem step7260 : checkRange pool (compiled 10) program 7260 1 = true := by
  decide +kernel

private theorem step7261 : checkRange pool (compiled 10) program 7261 1 = true := by
  decide +kernel

private theorem step7262 : checkRange pool (compiled 10) program 7262 1 = true := by
  decide +kernel

theorem valid6671 (i : ℕ) (lo : 6671 ≤ i) (hi : i < 7263) :
    valid pool (compiled 10) program i = true := by
  by_cases cut6972 : i < 6972
  · by_cases cut6694 : i < 6694
    · by_cases cut6682 : i < 6682
      · by_cases cut6674 : i < 6674
        · by_cases cut6672 : i < 6672
          · exact checkRange_at step6671 (by omega) (by omega)
          · by_cases cut6673 : i < 6673
            · exact checkRange_at step6672 (by omega) (by omega)
            · exact checkRange_at step6673 (by omega) (by omega)
        · by_cases cut6680 : i < 6680
          · exact checkRange_at step6674 (by omega) (by omega)
          · by_cases cut6681 : i < 6681
            · exact checkRange_at step6680 (by omega) (by omega)
            · exact checkRange_at step6681 (by omega) (by omega)
      · by_cases cut6687 : i < 6687
        · by_cases cut6683 : i < 6683
          · exact checkRange_at step6682 (by omega) (by omega)
          · by_cases cut6685 : i < 6685
            · exact checkRange_at step6683 (by omega) (by omega)
            · exact checkRange_at step6685 (by omega) (by omega)
        · by_cases cut6690 : i < 6690
          · by_cases cut6688 : i < 6688
            · exact checkRange_at step6687 (by omega) (by omega)
            · exact checkRange_at step6688 (by omega) (by omega)
          · by_cases cut6693 : i < 6693
            · exact checkRange_at step6690 (by omega) (by omega)
            · exact checkRange_at step6693 (by omega) (by omega)
    · by_cases cut6704 : i < 6704
      · by_cases cut6697 : i < 6697
        · by_cases cut6695 : i < 6695
          · exact checkRange_at step6694 (by omega) (by omega)
          · by_cases cut6696 : i < 6696
            · exact checkRange_at step6695 (by omega) (by omega)
            · exact checkRange_at step6696 (by omega) (by omega)
        · by_cases cut6700 : i < 6700
          · by_cases cut6698 : i < 6698
            · exact checkRange_at step6697 (by omega) (by omega)
            · exact checkRange_at step6698 (by omega) (by omega)
          · by_cases cut6701 : i < 6701
            · exact checkRange_at step6700 (by omega) (by omega)
            · exact checkRange_at step6701 (by omega) (by omega)
      · by_cases cut6780 : i < 6780
        · by_cases cut6705 : i < 6705
          · exact checkRange_at step6704 (by omega) (by omega)
          · by_cases cut6732 : i < 6732
            · exact checkRange_at step6705 (by omega) (by omega)
            · exact checkRange_at step6732 (by omega) (by omega)
        · by_cases cut6876 : i < 6876
          · by_cases cut6828 : i < 6828
            · exact checkRange_at step6780 (by omega) (by omega)
            · exact checkRange_at step6828 (by omega) (by omega)
          · by_cases cut6924 : i < 6924
            · exact checkRange_at step6876 (by omega) (by omega)
            · exact checkRange_at step6924 (by omega) (by omega)
  · by_cases cut7004 : i < 7004
    · by_cases cut6992 : i < 6992
      · by_cases cut6988 : i < 6988
        · by_cases cut6986 : i < 6986
          · exact checkRange_at step6972 (by omega) (by omega)
          · by_cases cut6987 : i < 6987
            · exact checkRange_at step6986 (by omega) (by omega)
            · exact checkRange_at step6987 (by omega) (by omega)
        · by_cases cut6990 : i < 6990
          · by_cases cut6989 : i < 6989
            · exact checkRange_at step6988 (by omega) (by omega)
            · exact checkRange_at step6989 (by omega) (by omega)
          · by_cases cut6991 : i < 6991
            · exact checkRange_at step6990 (by omega) (by omega)
            · exact checkRange_at step6991 (by omega) (by omega)
      · by_cases cut6995 : i < 6995
        · by_cases cut6993 : i < 6993
          · exact checkRange_at step6992 (by omega) (by omega)
          · by_cases cut6994 : i < 6994
            · exact checkRange_at step6993 (by omega) (by omega)
            · exact checkRange_at step6994 (by omega) (by omega)
        · by_cases cut6998 : i < 6998
          · by_cases cut6996 : i < 6996
            · exact checkRange_at step6995 (by omega) (by omega)
            · exact checkRange_at step6996 (by omega) (by omega)
          · by_cases cut7003 : i < 7003
            · exact checkRange_at step6998 (by omega) (by omega)
            · exact checkRange_at step7003 (by omega) (by omega)
    · by_cases cut7254 : i < 7254
      · by_cases cut7148 : i < 7148
        · by_cases cut7052 : i < 7052
          · exact checkRange_at step7004 (by omega) (by omega)
          · by_cases cut7100 : i < 7100
            · exact checkRange_at step7052 (by omega) (by omega)
            · exact checkRange_at step7100 (by omega) (by omega)
        · by_cases cut7244 : i < 7244
          · by_cases cut7196 : i < 7196
            · exact checkRange_at step7148 (by omega) (by omega)
            · exact checkRange_at step7196 (by omega) (by omega)
          · by_cases cut7253 : i < 7253
            · exact checkRange_at step7244 (by omega) (by omega)
            · exact checkRange_at step7253 (by omega) (by omega)
      · by_cases cut7259 : i < 7259
        · by_cases cut7255 : i < 7255
          · exact checkRange_at step7254 (by omega) (by omega)
          · by_cases cut7258 : i < 7258
            · exact checkRange_at step7255 (by omega) (by omega)
            · exact checkRange_at step7258 (by omega) (by omega)
        · by_cases cut7261 : i < 7261
          · by_cases cut7260 : i < 7260
            · exact checkRange_at step7259 (by omega) (by omega)
            · exact checkRange_at step7260 (by omega) (by omega)
          · by_cases cut7262 : i < 7262
            · exact checkRange_at step7261 (by omega) (by omega)
            · exact checkRange_at step7262 (by omega) (by omega)

end FreezeTag.Disk.Boundary.Certified.N10
