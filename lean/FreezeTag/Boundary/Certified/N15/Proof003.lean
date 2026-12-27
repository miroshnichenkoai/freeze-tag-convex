import FreezeTag.Boundary.SourceLookup
import FreezeTag.Boundary.Certified.N15.Program

namespace FreezeTag.Disk.Boundary.Certified.N15
open FreezeTag.Disk.Boundary.Certificate

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

private theorem step7920 : sourceRange pool 15 program 7920 240 = true := by
  decide +kernel

private theorem step8160 : sourceRange pool 15 program 8160 240 = true := by
  decide +kernel

private theorem step8400 : sourceRange pool 15 program 8400 240 = true := by
  decide +kernel

private theorem step8640 : sourceRange pool 15 program 8640 240 = true := by
  decide +kernel

private theorem step8880 : sourceRange pool 15 program 8880 240 = true := by
  decide +kernel

private theorem step9120 : sourceRange pool 15 program 9120 240 = true := by
  decide +kernel

private theorem step9360 : sourceRange pool 15 program 9360 240 = true := by
  decide +kernel

private theorem step9600 : sourceRange pool 15 program 9600 48 = true := by
  decide +kernel

private theorem step9648 : checkRange pool (compiledRelays 15) program 9648 48 = true := by
  decide +kernel

private theorem step9696 : checkRange pool (compiledRelays 15) program 9696 48 = true := by
  decide +kernel

private theorem step9744 : checkRange pool (compiledRelays 15) program 9744 48 = true := by
  decide +kernel

private theorem step9792 : checkRange pool (compiledRelays 15) program 9792 48 = true := by
  decide +kernel

private theorem step9840 : checkRange pool (compiledRelays 15) program 9840 48 = true := by
  decide +kernel

private theorem step9888 : checkRange pool (compiledRelays 15) program 9888 48 = true := by
  decide +kernel

private theorem step9936 : checkRange pool (compiledRelays 15) program 9936 48 = true := by
  decide +kernel

private theorem step9984 : checkRange pool (compiledRelays 15) program 9984 48 = true := by
  decide +kernel

private theorem step10032 : checkRange pool (compiledRelays 15) program 10032 48 = true := by
  decide +kernel

private theorem step10080 : checkRange pool (compiledRelays 15) program 10080 48 = true := by
  decide +kernel

private theorem step10128 : checkRange pool (compiledRelays 15) program 10128 48 = true := by
  decide +kernel

private theorem step10176 : checkRange pool (compiledRelays 15) program 10176 48 = true := by
  decide +kernel

private theorem step10224 : checkRange pool (compiledRelays 15) program 10224 48 = true := by
  decide +kernel

private theorem step10272 : checkRange pool (compiledRelays 15) program 10272 48 = true := by
  decide +kernel

private theorem step10320 : checkRange pool (compiledRelays 15) program 10320 48 = true := by
  decide +kernel

private theorem step10368 : checkRange pool (compiledRelays 15) program 10368 48 = true := by
  decide +kernel

private theorem step10416 : checkRange pool (compiledRelays 15) program 10416 48 = true := by
  decide +kernel

private theorem step10464 : checkRange pool (compiledRelays 15) program 10464 48 = true := by
  decide +kernel

private theorem step10512 : checkRange pool (compiledRelays 15) program 10512 48 = true := by
  decide +kernel

theorem valid7920 (i : ℕ) (lo : 7920 ≤ i) (hi : i < 10560) :
    valid pool (compiledRelays 15) program i = true := by
  by_cases cut9888 : i < 9888
  · by_cases cut9360 : i < 9360
    · by_cases cut8640 : i < 8640
      · by_cases cut8160 : i < 8160
        · exact sourceRange_at step7920 (by omega) (by omega)
        · by_cases cut8400 : i < 8400
          · exact sourceRange_at step8160 (by omega) (by omega)
          · exact sourceRange_at step8400 (by omega) (by omega)
      · by_cases cut8880 : i < 8880
        · exact sourceRange_at step8640 (by omega) (by omega)
        · by_cases cut9120 : i < 9120
          · exact sourceRange_at step8880 (by omega) (by omega)
          · exact sourceRange_at step9120 (by omega) (by omega)
    · by_cases cut9696 : i < 9696
      · by_cases cut9600 : i < 9600
        · exact sourceRange_at step9360 (by omega) (by omega)
        · by_cases cut9648 : i < 9648
          · exact sourceRange_at step9600 (by omega) (by omega)
          · exact checkRange_at step9648 (by omega) (by omega)
      · by_cases cut9792 : i < 9792
        · by_cases cut9744 : i < 9744
          · exact checkRange_at step9696 (by omega) (by omega)
          · exact checkRange_at step9744 (by omega) (by omega)
        · by_cases cut9840 : i < 9840
          · exact checkRange_at step9792 (by omega) (by omega)
          · exact checkRange_at step9840 (by omega) (by omega)
  · by_cases cut10224 : i < 10224
    · by_cases cut10032 : i < 10032
      · by_cases cut9936 : i < 9936
        · exact checkRange_at step9888 (by omega) (by omega)
        · by_cases cut9984 : i < 9984
          · exact checkRange_at step9936 (by omega) (by omega)
          · exact checkRange_at step9984 (by omega) (by omega)
      · by_cases cut10128 : i < 10128
        · by_cases cut10080 : i < 10080
          · exact checkRange_at step10032 (by omega) (by omega)
          · exact checkRange_at step10080 (by omega) (by omega)
        · by_cases cut10176 : i < 10176
          · exact checkRange_at step10128 (by omega) (by omega)
          · exact checkRange_at step10176 (by omega) (by omega)
    · by_cases cut10368 : i < 10368
      · by_cases cut10272 : i < 10272
        · exact checkRange_at step10224 (by omega) (by omega)
        · by_cases cut10320 : i < 10320
          · exact checkRange_at step10272 (by omega) (by omega)
          · exact checkRange_at step10320 (by omega) (by omega)
      · by_cases cut10464 : i < 10464
        · by_cases cut10416 : i < 10416
          · exact checkRange_at step10368 (by omega) (by omega)
          · exact checkRange_at step10416 (by omega) (by omega)
        · by_cases cut10512 : i < 10512
          · exact checkRange_at step10464 (by omega) (by omega)
          · exact checkRange_at step10512 (by omega) (by omega)

end FreezeTag.Disk.Boundary.Certified.N15
