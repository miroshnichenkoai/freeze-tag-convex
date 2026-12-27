import FreezeTag.Boundary.RelayModel
import FreezeTag.Boundary.Certified.N16.Program

namespace FreezeTag.Disk.Boundary.Certified.N16
open FreezeTag.Disk.Boundary.Certificate

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

private theorem step13769 : checkRange pool (compiledRelays 16) program 13769 3 = true := by
  decide +kernel

private theorem step13772 : checkRange pool (compiledRelays 16) program 13772 11 = true := by
  decide +kernel

private theorem step13783 : checkRange pool (compiledRelays 16) program 13783 3 = true := by
  decide +kernel

private theorem step13786 : checkRange pool (compiledRelays 16) program 13786 10 = true := by
  decide +kernel

private theorem step13796 : checkRange pool (compiledRelays 16) program 13796 3 = true := by
  decide +kernel

private theorem step13799 : checkRange pool (compiledRelays 16) program 13799 17 = true := by
  decide +kernel

private theorem step13816 : checkRange pool (compiledRelays 16) program 13816 5 = true := by
  decide +kernel

private theorem step13821 : checkRange pool (compiledRelays 16) program 13821 6 = true := by
  decide +kernel

private theorem step13827 : checkRange pool (compiledRelays 16) program 13827 9 = true := by
  decide +kernel

private theorem step13836 : checkRange pool (compiledRelays 16) program 13836 5 = true := by
  decide +kernel

private theorem step13841 : checkRange pool (compiledRelays 16) program 13841 13 = true := by
  decide +kernel

private theorem step13854 : checkRange pool (compiledRelays 16) program 13854 3 = true := by
  decide +kernel

private theorem step13857 : checkRange pool (compiledRelays 16) program 13857 24 = true := by
  decide +kernel

private theorem step13881 : checkRange pool (compiledRelays 16) program 13881 3 = true := by
  decide +kernel

private theorem step13884 : checkRange pool (compiledRelays 16) program 13884 12 = true := by
  decide +kernel

private theorem step13896 : checkRange pool (compiledRelays 16) program 13896 3 = true := by
  decide +kernel

private theorem step13899 : checkRange pool (compiledRelays 16) program 13899 9 = true := by
  decide +kernel

private theorem step13908 : checkRange pool (compiledRelays 16) program 13908 39 = true := by
  decide +kernel

private theorem step13947 : checkRange pool (compiledRelays 16) program 13947 6 = true := by
  decide +kernel

private theorem step13953 : checkRange pool (compiledRelays 16) program 13953 4 = true := by
  decide +kernel

private theorem step13957 : checkRange pool (compiledRelays 16) program 13957 13 = true := by
  decide +kernel

private theorem step13970 : checkRange pool (compiledRelays 16) program 13970 3 = true := by
  decide +kernel

private theorem step13973 : checkRange pool (compiledRelays 16) program 13973 21 = true := by
  decide +kernel

private theorem step13994 : checkRange pool (compiledRelays 16) program 13994 7 = true := by
  decide +kernel

private theorem step14001 : checkRange pool (compiledRelays 16) program 14001 4 = true := by
  decide +kernel

private theorem step14005 : checkRange pool (compiledRelays 16) program 14005 11 = true := by
  decide +kernel

private theorem step14016 : checkRange pool (compiledRelays 16) program 14016 8 = true := by
  decide +kernel

private theorem step14024 : checkRange pool (compiledRelays 16) program 14024 3 = true := by
  decide +kernel

private theorem step14027 : checkRange pool (compiledRelays 16) program 14027 4 = true := by
  decide +kernel

private theorem step14031 : checkRange pool (compiledRelays 16) program 14031 17 = true := by
  decide +kernel

private theorem step14048 : checkRange pool (compiledRelays 16) program 14048 6 = true := by
  decide +kernel

private theorem step14054 : checkRange pool (compiledRelays 16) program 14054 1 = true := by
  decide +kernel

private theorem step14055 : checkRange pool (compiledRelays 16) program 14055 1 = true := by
  decide +kernel

private theorem step14056 : checkRange pool (compiledRelays 16) program 14056 1 = true := by
  decide +kernel

private theorem step14057 : checkRange pool (compiledRelays 16) program 14057 2 = true := by
  decide +kernel

private theorem step14059 : checkRange pool (compiledRelays 16) program 14059 2 = true := by
  decide +kernel

private theorem step14061 : checkRange pool (compiledRelays 16) program 14061 3 = true := by
  decide +kernel

private theorem step14064 : checkRange pool (compiledRelays 16) program 14064 3 = true := by
  decide +kernel

private theorem step14067 : checkRange pool (compiledRelays 16) program 14067 3 = true := by
  decide +kernel

private theorem step14070 : checkRange pool (compiledRelays 16) program 14070 2 = true := by
  decide +kernel

private theorem step14072 : checkRange pool (compiledRelays 16) program 14072 3 = true := by
  decide +kernel

private theorem step14075 : checkRange pool (compiledRelays 16) program 14075 9 = true := by
  decide +kernel

private theorem step14084 : checkRange pool (compiledRelays 16) program 14084 3 = true := by
  decide +kernel

private theorem step14087 : checkRange pool (compiledRelays 16) program 14087 8 = true := by
  decide +kernel

private theorem step14095 : checkRange pool (compiledRelays 16) program 14095 3 = true := by
  decide +kernel

private theorem step14098 : checkRange pool (compiledRelays 16) program 14098 37 = true := by
  decide +kernel

private theorem step14135 : checkRange pool (compiledRelays 16) program 14135 28 = true := by
  decide +kernel

private theorem step14163 : checkRange pool (compiledRelays 16) program 14163 2 = true := by
  decide +kernel

private theorem step14165 : checkRange pool (compiledRelays 16) program 14165 2 = true := by
  decide +kernel

private theorem step14167 : checkRange pool (compiledRelays 16) program 14167 4 = true := by
  decide +kernel

private theorem step14171 : checkRange pool (compiledRelays 16) program 14171 48 = true := by
  decide +kernel

private theorem step14219 : checkRange pool (compiledRelays 16) program 14219 48 = true := by
  decide +kernel

private theorem step14267 : checkRange pool (compiledRelays 16) program 14267 48 = true := by
  decide +kernel

private theorem step14315 : checkRange pool (compiledRelays 16) program 14315 48 = true := by
  decide +kernel

private theorem step14363 : checkRange pool (compiledRelays 16) program 14363 48 = true := by
  decide +kernel

theorem valid13769 (i : ℕ) (lo : 13769 ≤ i) (hi : i < 14411) :
    valid pool (compiledRelays 16) program i = true := by
  by_cases cut14024 : i < 14024
  · by_cases cut13881 : i < 13881
    · by_cases cut13816 : i < 13816
      · by_cases cut13786 : i < 13786
        · by_cases cut13772 : i < 13772
          · exact checkRange_at step13769 (by omega) (by omega)
          · by_cases cut13783 : i < 13783
            · exact checkRange_at step13772 (by omega) (by omega)
            · exact checkRange_at step13783 (by omega) (by omega)
        · by_cases cut13796 : i < 13796
          · exact checkRange_at step13786 (by omega) (by omega)
          · by_cases cut13799 : i < 13799
            · exact checkRange_at step13796 (by omega) (by omega)
            · exact checkRange_at step13799 (by omega) (by omega)
      · by_cases cut13836 : i < 13836
        · by_cases cut13821 : i < 13821
          · exact checkRange_at step13816 (by omega) (by omega)
          · by_cases cut13827 : i < 13827
            · exact checkRange_at step13821 (by omega) (by omega)
            · exact checkRange_at step13827 (by omega) (by omega)
        · by_cases cut13854 : i < 13854
          · by_cases cut13841 : i < 13841
            · exact checkRange_at step13836 (by omega) (by omega)
            · exact checkRange_at step13841 (by omega) (by omega)
          · by_cases cut13857 : i < 13857
            · exact checkRange_at step13854 (by omega) (by omega)
            · exact checkRange_at step13857 (by omega) (by omega)
    · by_cases cut13957 : i < 13957
      · by_cases cut13899 : i < 13899
        · by_cases cut13884 : i < 13884
          · exact checkRange_at step13881 (by omega) (by omega)
          · by_cases cut13896 : i < 13896
            · exact checkRange_at step13884 (by omega) (by omega)
            · exact checkRange_at step13896 (by omega) (by omega)
        · by_cases cut13947 : i < 13947
          · by_cases cut13908 : i < 13908
            · exact checkRange_at step13899 (by omega) (by omega)
            · exact checkRange_at step13908 (by omega) (by omega)
          · by_cases cut13953 : i < 13953
            · exact checkRange_at step13947 (by omega) (by omega)
            · exact checkRange_at step13953 (by omega) (by omega)
      · by_cases cut13994 : i < 13994
        · by_cases cut13970 : i < 13970
          · exact checkRange_at step13957 (by omega) (by omega)
          · by_cases cut13973 : i < 13973
            · exact checkRange_at step13970 (by omega) (by omega)
            · exact checkRange_at step13973 (by omega) (by omega)
        · by_cases cut14005 : i < 14005
          · by_cases cut14001 : i < 14001
            · exact checkRange_at step13994 (by omega) (by omega)
            · exact checkRange_at step14001 (by omega) (by omega)
          · by_cases cut14016 : i < 14016
            · exact checkRange_at step14005 (by omega) (by omega)
            · exact checkRange_at step14016 (by omega) (by omega)
  · by_cases cut14075 : i < 14075
    · by_cases cut14057 : i < 14057
      · by_cases cut14048 : i < 14048
        · by_cases cut14027 : i < 14027
          · exact checkRange_at step14024 (by omega) (by omega)
          · by_cases cut14031 : i < 14031
            · exact checkRange_at step14027 (by omega) (by omega)
            · exact checkRange_at step14031 (by omega) (by omega)
        · by_cases cut14055 : i < 14055
          · by_cases cut14054 : i < 14054
            · exact checkRange_at step14048 (by omega) (by omega)
            · exact checkRange_at step14054 (by omega) (by omega)
          · by_cases cut14056 : i < 14056
            · exact checkRange_at step14055 (by omega) (by omega)
            · exact checkRange_at step14056 (by omega) (by omega)
      · by_cases cut14064 : i < 14064
        · by_cases cut14059 : i < 14059
          · exact checkRange_at step14057 (by omega) (by omega)
          · by_cases cut14061 : i < 14061
            · exact checkRange_at step14059 (by omega) (by omega)
            · exact checkRange_at step14061 (by omega) (by omega)
        · by_cases cut14070 : i < 14070
          · by_cases cut14067 : i < 14067
            · exact checkRange_at step14064 (by omega) (by omega)
            · exact checkRange_at step14067 (by omega) (by omega)
          · by_cases cut14072 : i < 14072
            · exact checkRange_at step14070 (by omega) (by omega)
            · exact checkRange_at step14072 (by omega) (by omega)
    · by_cases cut14165 : i < 14165
      · by_cases cut14095 : i < 14095
        · by_cases cut14084 : i < 14084
          · exact checkRange_at step14075 (by omega) (by omega)
          · by_cases cut14087 : i < 14087
            · exact checkRange_at step14084 (by omega) (by omega)
            · exact checkRange_at step14087 (by omega) (by omega)
        · by_cases cut14135 : i < 14135
          · by_cases cut14098 : i < 14098
            · exact checkRange_at step14095 (by omega) (by omega)
            · exact checkRange_at step14098 (by omega) (by omega)
          · by_cases cut14163 : i < 14163
            · exact checkRange_at step14135 (by omega) (by omega)
            · exact checkRange_at step14163 (by omega) (by omega)
      · by_cases cut14219 : i < 14219
        · by_cases cut14167 : i < 14167
          · exact checkRange_at step14165 (by omega) (by omega)
          · by_cases cut14171 : i < 14171
            · exact checkRange_at step14167 (by omega) (by omega)
            · exact checkRange_at step14171 (by omega) (by omega)
        · by_cases cut14315 : i < 14315
          · by_cases cut14267 : i < 14267
            · exact checkRange_at step14219 (by omega) (by omega)
            · exact checkRange_at step14267 (by omega) (by omega)
          · by_cases cut14363 : i < 14363
            · exact checkRange_at step14315 (by omega) (by omega)
            · exact checkRange_at step14363 (by omega) (by omega)

end FreezeTag.Disk.Boundary.Certified.N16
