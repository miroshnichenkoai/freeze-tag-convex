import FreezeTag.Boundary.SourceLookup
import FreezeTag.Boundary.Certified.N14.Program

namespace FreezeTag.Disk.Boundary.Certified.N14
open FreezeTag.Disk.Boundary.Certificate

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

private theorem step2640 : sourceRange pool 14 program 2640 240 = true := by
  decide +kernel

private theorem step2880 : sourceRange pool 14 program 2880 240 = true := by
  decide +kernel

private theorem step3120 : sourceRange pool 14 program 3120 240 = true := by
  decide +kernel

private theorem step3360 : sourceRange pool 14 program 3360 240 = true := by
  decide +kernel

private theorem step3600 : sourceRange pool 14 program 3600 240 = true := by
  decide +kernel

private theorem step3840 : sourceRange pool 14 program 3840 240 = true := by
  decide +kernel

private theorem step4080 : sourceRange pool 14 program 4080 240 = true := by
  decide +kernel

private theorem step4320 : sourceRange pool 14 program 4320 240 = true := by
  decide +kernel

private theorem step4560 : sourceRange pool 14 program 4560 240 = true := by
  decide +kernel

private theorem step4800 : sourceRange pool 14 program 4800 240 = true := by
  decide +kernel

private theorem step5040 : sourceRange pool 14 program 5040 240 = true := by
  decide +kernel

theorem valid2640 (i : ℕ) (lo : 2640 ≤ i) (hi : i < 5280) :
    valid pool (compiledRelays 14) program i = true := by
  by_cases cut3840 : i < 3840
  · by_cases cut3120 : i < 3120
    · by_cases cut2880 : i < 2880
      · exact sourceRange_at step2640 (by omega) (by omega)
      · exact sourceRange_at step2880 (by omega) (by omega)
    · by_cases cut3360 : i < 3360
      · exact sourceRange_at step3120 (by omega) (by omega)
      · by_cases cut3600 : i < 3600
        · exact sourceRange_at step3360 (by omega) (by omega)
        · exact sourceRange_at step3600 (by omega) (by omega)
  · by_cases cut4560 : i < 4560
    · by_cases cut4080 : i < 4080
      · exact sourceRange_at step3840 (by omega) (by omega)
      · by_cases cut4320 : i < 4320
        · exact sourceRange_at step4080 (by omega) (by omega)
        · exact sourceRange_at step4320 (by omega) (by omega)
    · by_cases cut4800 : i < 4800
      · exact sourceRange_at step4560 (by omega) (by omega)
      · by_cases cut5040 : i < 5040
        · exact sourceRange_at step4800 (by omega) (by omega)
        · exact sourceRange_at step5040 (by omega) (by omega)

end FreezeTag.Disk.Boundary.Certified.N14
