import FreezeTag.Boundary.SourceLookup
import FreezeTag.Boundary.Certified.N14.Program

namespace FreezeTag.Disk.Boundary.Certified.N14
open FreezeTag.Disk.Boundary.Certificate

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

private theorem step7920 : sourceRange pool 14 program 7920 240 = true := by
  decide +kernel

private theorem step8160 : sourceRange pool 14 program 8160 240 = true := by
  decide +kernel

private theorem step8400 : sourceRange pool 14 program 8400 240 = true := by
  decide +kernel

private theorem step8640 : sourceRange pool 14 program 8640 240 = true := by
  decide +kernel

private theorem step8880 : sourceRange pool 14 program 8880 240 = true := by
  decide +kernel

private theorem step9120 : sourceRange pool 14 program 9120 240 = true := by
  decide +kernel

private theorem step9360 : sourceRange pool 14 program 9360 240 = true := by
  decide +kernel

private theorem step9600 : sourceRange pool 14 program 9600 240 = true := by
  decide +kernel

private theorem step9840 : sourceRange pool 14 program 9840 240 = true := by
  decide +kernel

private theorem step10080 : sourceRange pool 14 program 10080 240 = true := by
  decide +kernel

private theorem step10320 : sourceRange pool 14 program 10320 240 = true := by
  decide +kernel

theorem valid7920 (i : ℕ) (lo : 7920 ≤ i) (hi : i < 10560) :
    valid pool (compiledRelays 14) program i = true := by
  by_cases cut9120 : i < 9120
  · by_cases cut8400 : i < 8400
    · by_cases cut8160 : i < 8160
      · exact sourceRange_at step7920 (by omega) (by omega)
      · exact sourceRange_at step8160 (by omega) (by omega)
    · by_cases cut8640 : i < 8640
      · exact sourceRange_at step8400 (by omega) (by omega)
      · by_cases cut8880 : i < 8880
        · exact sourceRange_at step8640 (by omega) (by omega)
        · exact sourceRange_at step8880 (by omega) (by omega)
  · by_cases cut9840 : i < 9840
    · by_cases cut9360 : i < 9360
      · exact sourceRange_at step9120 (by omega) (by omega)
      · by_cases cut9600 : i < 9600
        · exact sourceRange_at step9360 (by omega) (by omega)
        · exact sourceRange_at step9600 (by omega) (by omega)
    · by_cases cut10080 : i < 10080
      · exact sourceRange_at step9840 (by omega) (by omega)
      · by_cases cut10320 : i < 10320
        · exact sourceRange_at step10080 (by omega) (by omega)
        · exact sourceRange_at step10320 (by omega) (by omega)

end FreezeTag.Disk.Boundary.Certified.N14
