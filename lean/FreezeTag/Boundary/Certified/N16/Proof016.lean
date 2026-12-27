import FreezeTag.Boundary.RelayModel
import FreezeTag.Boundary.Certified.N16.Program

namespace FreezeTag.Disk.Boundary.Certified.N16
open FreezeTag.Disk.Boundary.Certificate

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

private theorem step18582 : checkRange pool (compiledRelays 16) program 18582 48 = true := by
  decide +kernel

private theorem step18630 : checkRange pool (compiledRelays 16) program 18630 28 = true := by
  decide +kernel

private theorem step18658 : checkRange pool (compiledRelays 16) program 18658 11 = true := by
  decide +kernel

private theorem step18669 : checkRange pool (compiledRelays 16) program 18669 4 = true := by
  decide +kernel

private theorem step18673 : checkRange pool (compiledRelays 16) program 18673 2 = true := by
  decide +kernel

private theorem step18675 : checkRange pool (compiledRelays 16) program 18675 2 = true := by
  decide +kernel

private theorem step18677 : checkRange pool (compiledRelays 16) program 18677 2 = true := by
  decide +kernel

private theorem step18679 : checkRange pool (compiledRelays 16) program 18679 4 = true := by
  decide +kernel

private theorem step18683 : checkRange pool (compiledRelays 16) program 18683 48 = true := by
  decide +kernel

private theorem step18731 : checkRange pool (compiledRelays 16) program 18731 48 = true := by
  decide +kernel

private theorem step18779 : checkRange pool (compiledRelays 16) program 18779 48 = true := by
  decide +kernel

private theorem step18827 : checkRange pool (compiledRelays 16) program 18827 3 = true := by
  decide +kernel

private theorem step18830 : checkRange pool (compiledRelays 16) program 18830 9 = true := by
  decide +kernel

private theorem step18839 : checkRange pool (compiledRelays 16) program 18839 1 = true := by
  decide +kernel

private theorem step18840 : checkRange pool (compiledRelays 16) program 18840 2 = true := by
  decide +kernel

private theorem step18842 : checkRange pool (compiledRelays 16) program 18842 2 = true := by
  decide +kernel

private theorem step18844 : checkRange pool (compiledRelays 16) program 18844 2 = true := by
  decide +kernel

private theorem step18846 : checkRange pool (compiledRelays 16) program 18846 4 = true := by
  decide +kernel

private theorem step18850 : checkRange pool (compiledRelays 16) program 18850 31 = true := by
  decide +kernel

private theorem step18881 : checkRange pool (compiledRelays 16) program 18881 4 = true := by
  decide +kernel

private theorem step18885 : checkRange pool (compiledRelays 16) program 18885 25 = true := by
  decide +kernel

private theorem step18910 : checkRange pool (compiledRelays 16) program 18910 4 = true := by
  decide +kernel

private theorem step18914 : checkRange pool (compiledRelays 16) program 18914 48 = true := by
  decide +kernel

private theorem step18962 : checkRange pool (compiledRelays 16) program 18962 48 = true := by
  decide +kernel

private theorem step19010 : checkRange pool (compiledRelays 16) program 19010 48 = true := by
  decide +kernel

private theorem step19058 : checkRange pool (compiledRelays 16) program 19058 36 = true := by
  decide +kernel

private theorem step19094 : checkRange pool (compiledRelays 16) program 19094 14 = true := by
  decide +kernel

private theorem step19108 : checkRange pool (compiledRelays 16) program 19108 9 = true := by
  decide +kernel

private theorem step19117 : checkRange pool (compiledRelays 16) program 19117 2 = true := by
  decide +kernel

private theorem step19119 : checkRange pool (compiledRelays 16) program 19119 2 = true := by
  decide +kernel

private theorem step19121 : checkRange pool (compiledRelays 16) program 19121 3 = true := by
  decide +kernel

private theorem step19124 : checkRange pool (compiledRelays 16) program 19124 6 = true := by
  decide +kernel

private theorem step19130 : checkRange pool (compiledRelays 16) program 19130 48 = true := by
  decide +kernel

private theorem step19178 : checkRange pool (compiledRelays 16) program 19178 16 = true := by
  decide +kernel

private theorem step19194 : checkRange pool (compiledRelays 16) program 19194 3 = true := by
  decide +kernel

private theorem step19197 : checkRange pool (compiledRelays 16) program 19197 17 = true := by
  decide +kernel

private theorem step19214 : checkRange pool (compiledRelays 16) program 19214 2 = true := by
  decide +kernel

private theorem step19216 : checkRange pool (compiledRelays 16) program 19216 2 = true := by
  decide +kernel

private theorem step19218 : checkRange pool (compiledRelays 16) program 19218 3 = true := by
  decide +kernel

private theorem step19221 : checkRange pool (compiledRelays 16) program 19221 21 = true := by
  decide +kernel

private theorem step19242 : checkRange pool (compiledRelays 16) program 19242 3 = true := by
  decide +kernel

private theorem step19245 : checkRange pool (compiledRelays 16) program 19245 3 = true := by
  decide +kernel

private theorem step19248 : checkRange pool (compiledRelays 16) program 19248 2 = true := by
  decide +kernel

private theorem step19250 : checkRange pool (compiledRelays 16) program 19250 2 = true := by
  decide +kernel

private theorem step19252 : checkRange pool (compiledRelays 16) program 19252 4 = true := by
  decide +kernel

private theorem step19256 : checkRange pool (compiledRelays 16) program 19256 48 = true := by
  decide +kernel

private theorem step19304 : checkRange pool (compiledRelays 16) program 19304 28 = true := by
  decide +kernel

private theorem step19332 : checkRange pool (compiledRelays 16) program 19332 3 = true := by
  decide +kernel

private theorem step19335 : checkRange pool (compiledRelays 16) program 19335 31 = true := by
  decide +kernel

private theorem step19366 : checkRange pool (compiledRelays 16) program 19366 16 = true := by
  decide +kernel

private theorem step19382 : checkRange pool (compiledRelays 16) program 19382 3 = true := by
  decide +kernel

private theorem step19385 : checkRange pool (compiledRelays 16) program 19385 5 = true := by
  decide +kernel

private theorem step19390 : checkRange pool (compiledRelays 16) program 19390 4 = true := by
  decide +kernel

private theorem step19394 : checkRange pool (compiledRelays 16) program 19394 9 = true := by
  decide +kernel

private theorem step19403 : checkRange pool (compiledRelays 16) program 19403 16 = true := by
  decide +kernel

theorem valid18582 (i : ℕ) (lo : 18582 ≤ i) (hi : i < 19419) :
    valid pool (compiledRelays 16) program i = true := by
  by_cases cut19108 : i < 19108
  · by_cases cut18839 : i < 18839
    · by_cases cut18677 : i < 18677
      · by_cases cut18669 : i < 18669
        · by_cases cut18630 : i < 18630
          · exact checkRange_at step18582 (by omega) (by omega)
          · by_cases cut18658 : i < 18658
            · exact checkRange_at step18630 (by omega) (by omega)
            · exact checkRange_at step18658 (by omega) (by omega)
        · by_cases cut18673 : i < 18673
          · exact checkRange_at step18669 (by omega) (by omega)
          · by_cases cut18675 : i < 18675
            · exact checkRange_at step18673 (by omega) (by omega)
            · exact checkRange_at step18675 (by omega) (by omega)
      · by_cases cut18731 : i < 18731
        · by_cases cut18679 : i < 18679
          · exact checkRange_at step18677 (by omega) (by omega)
          · by_cases cut18683 : i < 18683
            · exact checkRange_at step18679 (by omega) (by omega)
            · exact checkRange_at step18683 (by omega) (by omega)
        · by_cases cut18827 : i < 18827
          · by_cases cut18779 : i < 18779
            · exact checkRange_at step18731 (by omega) (by omega)
            · exact checkRange_at step18779 (by omega) (by omega)
          · by_cases cut18830 : i < 18830
            · exact checkRange_at step18827 (by omega) (by omega)
            · exact checkRange_at step18830 (by omega) (by omega)
    · by_cases cut18885 : i < 18885
      · by_cases cut18844 : i < 18844
        · by_cases cut18840 : i < 18840
          · exact checkRange_at step18839 (by omega) (by omega)
          · by_cases cut18842 : i < 18842
            · exact checkRange_at step18840 (by omega) (by omega)
            · exact checkRange_at step18842 (by omega) (by omega)
        · by_cases cut18850 : i < 18850
          · by_cases cut18846 : i < 18846
            · exact checkRange_at step18844 (by omega) (by omega)
            · exact checkRange_at step18846 (by omega) (by omega)
          · by_cases cut18881 : i < 18881
            · exact checkRange_at step18850 (by omega) (by omega)
            · exact checkRange_at step18881 (by omega) (by omega)
      · by_cases cut18962 : i < 18962
        · by_cases cut18910 : i < 18910
          · exact checkRange_at step18885 (by omega) (by omega)
          · by_cases cut18914 : i < 18914
            · exact checkRange_at step18910 (by omega) (by omega)
            · exact checkRange_at step18914 (by omega) (by omega)
        · by_cases cut19058 : i < 19058
          · by_cases cut19010 : i < 19010
            · exact checkRange_at step18962 (by omega) (by omega)
            · exact checkRange_at step19010 (by omega) (by omega)
          · by_cases cut19094 : i < 19094
            · exact checkRange_at step19058 (by omega) (by omega)
            · exact checkRange_at step19094 (by omega) (by omega)
  · by_cases cut19245 : i < 19245
    · by_cases cut19194 : i < 19194
      · by_cases cut19121 : i < 19121
        · by_cases cut19117 : i < 19117
          · exact checkRange_at step19108 (by omega) (by omega)
          · by_cases cut19119 : i < 19119
            · exact checkRange_at step19117 (by omega) (by omega)
            · exact checkRange_at step19119 (by omega) (by omega)
        · by_cases cut19130 : i < 19130
          · by_cases cut19124 : i < 19124
            · exact checkRange_at step19121 (by omega) (by omega)
            · exact checkRange_at step19124 (by omega) (by omega)
          · by_cases cut19178 : i < 19178
            · exact checkRange_at step19130 (by omega) (by omega)
            · exact checkRange_at step19178 (by omega) (by omega)
      · by_cases cut19216 : i < 19216
        · by_cases cut19197 : i < 19197
          · exact checkRange_at step19194 (by omega) (by omega)
          · by_cases cut19214 : i < 19214
            · exact checkRange_at step19197 (by omega) (by omega)
            · exact checkRange_at step19214 (by omega) (by omega)
        · by_cases cut19221 : i < 19221
          · by_cases cut19218 : i < 19218
            · exact checkRange_at step19216 (by omega) (by omega)
            · exact checkRange_at step19218 (by omega) (by omega)
          · by_cases cut19242 : i < 19242
            · exact checkRange_at step19221 (by omega) (by omega)
            · exact checkRange_at step19242 (by omega) (by omega)
    · by_cases cut19335 : i < 19335
      · by_cases cut19252 : i < 19252
        · by_cases cut19248 : i < 19248
          · exact checkRange_at step19245 (by omega) (by omega)
          · by_cases cut19250 : i < 19250
            · exact checkRange_at step19248 (by omega) (by omega)
            · exact checkRange_at step19250 (by omega) (by omega)
        · by_cases cut19304 : i < 19304
          · by_cases cut19256 : i < 19256
            · exact checkRange_at step19252 (by omega) (by omega)
            · exact checkRange_at step19256 (by omega) (by omega)
          · by_cases cut19332 : i < 19332
            · exact checkRange_at step19304 (by omega) (by omega)
            · exact checkRange_at step19332 (by omega) (by omega)
      · by_cases cut19385 : i < 19385
        · by_cases cut19366 : i < 19366
          · exact checkRange_at step19335 (by omega) (by omega)
          · by_cases cut19382 : i < 19382
            · exact checkRange_at step19366 (by omega) (by omega)
            · exact checkRange_at step19382 (by omega) (by omega)
        · by_cases cut19394 : i < 19394
          · by_cases cut19390 : i < 19390
            · exact checkRange_at step19385 (by omega) (by omega)
            · exact checkRange_at step19390 (by omega) (by omega)
          · by_cases cut19403 : i < 19403
            · exact checkRange_at step19394 (by omega) (by omega)
            · exact checkRange_at step19403 (by omega) (by omega)

end FreezeTag.Disk.Boundary.Certified.N16
