import FreezeTag.Boundary.SourceLookup
import FreezeTag.Boundary.Certified.N13.Program

namespace FreezeTag.Disk.Boundary.Certified.N13
open FreezeTag.Disk.Boundary.Certificate

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

private theorem step7920 : sourceRange pool 13 program 7920 240 = true := by
  decide +kernel

private theorem step8160 : sourceRange pool 13 program 8160 192 = true := by
  decide +kernel

private theorem step8352 : checkRange pool (compiledRelays 13) program 8352 48 = true := by
  decide +kernel

private theorem step8400 : checkRange pool (compiledRelays 13) program 8400 48 = true := by
  decide +kernel

private theorem step8448 : checkRange pool (compiledRelays 13) program 8448 48 = true := by
  decide +kernel

private theorem step8496 : checkRange pool (compiledRelays 13) program 8496 48 = true := by
  decide +kernel

private theorem step8544 : checkRange pool (compiledRelays 13) program 8544 48 = true := by
  decide +kernel

private theorem step8592 : checkRange pool (compiledRelays 13) program 8592 48 = true := by
  decide +kernel

private theorem step8640 : checkRange pool (compiledRelays 13) program 8640 48 = true := by
  decide +kernel

private theorem step8688 : checkRange pool (compiledRelays 13) program 8688 48 = true := by
  decide +kernel

private theorem step8736 : checkRange pool (compiledRelays 13) program 8736 48 = true := by
  decide +kernel

private theorem step8784 : checkRange pool (compiledRelays 13) program 8784 48 = true := by
  decide +kernel

private theorem step8832 : checkRange pool (compiledRelays 13) program 8832 48 = true := by
  decide +kernel

private theorem step8880 : checkRange pool (compiledRelays 13) program 8880 48 = true := by
  decide +kernel

private theorem step8928 : checkRange pool (compiledRelays 13) program 8928 48 = true := by
  decide +kernel

private theorem step8976 : checkRange pool (compiledRelays 13) program 8976 48 = true := by
  decide +kernel

private theorem step9024 : checkRange pool (compiledRelays 13) program 9024 48 = true := by
  decide +kernel

private theorem step9072 : checkRange pool (compiledRelays 13) program 9072 48 = true := by
  decide +kernel

private theorem step9120 : checkRange pool (compiledRelays 13) program 9120 48 = true := by
  decide +kernel

private theorem step9168 : checkRange pool (compiledRelays 13) program 9168 48 = true := by
  decide +kernel

private theorem step9216 : checkRange pool (compiledRelays 13) program 9216 48 = true := by
  decide +kernel

private theorem step9264 : checkRange pool (compiledRelays 13) program 9264 48 = true := by
  decide +kernel

private theorem step9312 : checkRange pool (compiledRelays 13) program 9312 48 = true := by
  decide +kernel

private theorem step9360 : checkRange pool (compiledRelays 13) program 9360 48 = true := by
  decide +kernel

private theorem step9408 : checkRange pool (compiledRelays 13) program 9408 48 = true := by
  decide +kernel

private theorem step9456 : checkRange pool (compiledRelays 13) program 9456 48 = true := by
  decide +kernel

private theorem step9504 : checkRange pool (compiledRelays 13) program 9504 48 = true := by
  decide +kernel

private theorem step9552 : checkRange pool (compiledRelays 13) program 9552 48 = true := by
  decide +kernel

private theorem step9600 : checkRange pool (compiledRelays 13) program 9600 48 = true := by
  decide +kernel

private theorem step9648 : checkRange pool (compiledRelays 13) program 9648 47 = true := by
  decide +kernel

private theorem step9695 : checkRange pool (compiledRelays 13) program 9695 48 = true := by
  decide +kernel

private theorem step9743 : checkRange pool (compiledRelays 13) program 9743 48 = true := by
  decide +kernel

private theorem step9791 : checkRange pool (compiledRelays 13) program 9791 48 = true := by
  decide +kernel

private theorem step9839 : checkRange pool (compiledRelays 13) program 9839 48 = true := by
  decide +kernel

private theorem step9887 : checkRange pool (compiledRelays 13) program 9887 48 = true := by
  decide +kernel

private theorem step9935 : checkRange pool (compiledRelays 13) program 9935 48 = true := by
  decide +kernel

private theorem step9983 : checkRange pool (compiledRelays 13) program 9983 48 = true := by
  decide +kernel

private theorem step10031 : checkRange pool (compiledRelays 13) program 10031 48 = true := by
  decide +kernel

private theorem step10079 : checkRange pool (compiledRelays 13) program 10079 48 = true := by
  decide +kernel

private theorem step10127 : checkRange pool (compiledRelays 13) program 10127 48 = true := by
  decide +kernel

private theorem step10175 : checkRange pool (compiledRelays 13) program 10175 48 = true := by
  decide +kernel

private theorem step10223 : checkRange pool (compiledRelays 13) program 10223 48 = true := by
  decide +kernel

private theorem step10271 : checkRange pool (compiledRelays 13) program 10271 48 = true := by
  decide +kernel

private theorem step10319 : checkRange pool (compiledRelays 13) program 10319 48 = true := by
  decide +kernel

private theorem step10367 : checkRange pool (compiledRelays 13) program 10367 48 = true := by
  decide +kernel

private theorem step10415 : checkRange pool (compiledRelays 13) program 10415 48 = true := by
  decide +kernel

private theorem step10463 : checkRange pool (compiledRelays 13) program 10463 40 = true := by
  decide +kernel

private theorem step10503 : checkRange pool (compiledRelays 13) program 10503 1 = true := by
  decide +kernel

theorem valid7920 (i : ℕ) (lo : 7920 ≤ i) (hi : i < 10504) :
    valid pool (compiledRelays 13) program i = true := by
  by_cases cut9408 : i < 9408
  · by_cases cut8832 : i < 8832
    · by_cases cut8544 : i < 8544
      · by_cases cut8400 : i < 8400
        · by_cases cut8160 : i < 8160
          · exact sourceRange_at step7920 (by omega) (by omega)
          · by_cases cut8352 : i < 8352
            · exact sourceRange_at step8160 (by omega) (by omega)
            · exact checkRange_at step8352 (by omega) (by omega)
        · by_cases cut8448 : i < 8448
          · exact checkRange_at step8400 (by omega) (by omega)
          · by_cases cut8496 : i < 8496
            · exact checkRange_at step8448 (by omega) (by omega)
            · exact checkRange_at step8496 (by omega) (by omega)
      · by_cases cut8688 : i < 8688
        · by_cases cut8592 : i < 8592
          · exact checkRange_at step8544 (by omega) (by omega)
          · by_cases cut8640 : i < 8640
            · exact checkRange_at step8592 (by omega) (by omega)
            · exact checkRange_at step8640 (by omega) (by omega)
        · by_cases cut8736 : i < 8736
          · exact checkRange_at step8688 (by omega) (by omega)
          · by_cases cut8784 : i < 8784
            · exact checkRange_at step8736 (by omega) (by omega)
            · exact checkRange_at step8784 (by omega) (by omega)
    · by_cases cut9120 : i < 9120
      · by_cases cut8976 : i < 8976
        · by_cases cut8880 : i < 8880
          · exact checkRange_at step8832 (by omega) (by omega)
          · by_cases cut8928 : i < 8928
            · exact checkRange_at step8880 (by omega) (by omega)
            · exact checkRange_at step8928 (by omega) (by omega)
        · by_cases cut9024 : i < 9024
          · exact checkRange_at step8976 (by omega) (by omega)
          · by_cases cut9072 : i < 9072
            · exact checkRange_at step9024 (by omega) (by omega)
            · exact checkRange_at step9072 (by omega) (by omega)
      · by_cases cut9264 : i < 9264
        · by_cases cut9168 : i < 9168
          · exact checkRange_at step9120 (by omega) (by omega)
          · by_cases cut9216 : i < 9216
            · exact checkRange_at step9168 (by omega) (by omega)
            · exact checkRange_at step9216 (by omega) (by omega)
        · by_cases cut9312 : i < 9312
          · exact checkRange_at step9264 (by omega) (by omega)
          · by_cases cut9360 : i < 9360
            · exact checkRange_at step9312 (by omega) (by omega)
            · exact checkRange_at step9360 (by omega) (by omega)
  · by_cases cut9983 : i < 9983
    · by_cases cut9695 : i < 9695
      · by_cases cut9552 : i < 9552
        · by_cases cut9456 : i < 9456
          · exact checkRange_at step9408 (by omega) (by omega)
          · by_cases cut9504 : i < 9504
            · exact checkRange_at step9456 (by omega) (by omega)
            · exact checkRange_at step9504 (by omega) (by omega)
        · by_cases cut9600 : i < 9600
          · exact checkRange_at step9552 (by omega) (by omega)
          · by_cases cut9648 : i < 9648
            · exact checkRange_at step9600 (by omega) (by omega)
            · exact checkRange_at step9648 (by omega) (by omega)
      · by_cases cut9839 : i < 9839
        · by_cases cut9743 : i < 9743
          · exact checkRange_at step9695 (by omega) (by omega)
          · by_cases cut9791 : i < 9791
            · exact checkRange_at step9743 (by omega) (by omega)
            · exact checkRange_at step9791 (by omega) (by omega)
        · by_cases cut9887 : i < 9887
          · exact checkRange_at step9839 (by omega) (by omega)
          · by_cases cut9935 : i < 9935
            · exact checkRange_at step9887 (by omega) (by omega)
            · exact checkRange_at step9935 (by omega) (by omega)
    · by_cases cut10271 : i < 10271
      · by_cases cut10127 : i < 10127
        · by_cases cut10031 : i < 10031
          · exact checkRange_at step9983 (by omega) (by omega)
          · by_cases cut10079 : i < 10079
            · exact checkRange_at step10031 (by omega) (by omega)
            · exact checkRange_at step10079 (by omega) (by omega)
        · by_cases cut10175 : i < 10175
          · exact checkRange_at step10127 (by omega) (by omega)
          · by_cases cut10223 : i < 10223
            · exact checkRange_at step10175 (by omega) (by omega)
            · exact checkRange_at step10223 (by omega) (by omega)
      · by_cases cut10415 : i < 10415
        · by_cases cut10319 : i < 10319
          · exact checkRange_at step10271 (by omega) (by omega)
          · by_cases cut10367 : i < 10367
            · exact checkRange_at step10319 (by omega) (by omega)
            · exact checkRange_at step10367 (by omega) (by omega)
        · by_cases cut10463 : i < 10463
          · exact checkRange_at step10415 (by omega) (by omega)
          · by_cases cut10503 : i < 10503
            · exact checkRange_at step10463 (by omega) (by omega)
            · exact checkRange_at step10503 (by omega) (by omega)

end FreezeTag.Disk.Boundary.Certified.N13
