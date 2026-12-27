import FreezeTag.Boundary.SourceLookup
import FreezeTag.Boundary.Certified.N13.Program

namespace FreezeTag.Disk.Boundary.Certified.N13
open FreezeTag.Disk.Boundary.Certificate

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

private theorem step0 : sourceRange pool 13 program 0 240 = true := by
  decide +kernel

private theorem step240 : sourceRange pool 13 program 240 240 = true := by
  decide +kernel

private theorem step480 : sourceRange pool 13 program 480 240 = true := by
  decide +kernel

private theorem step720 : sourceRange pool 13 program 720 240 = true := by
  decide +kernel

private theorem step960 : sourceRange pool 13 program 960 240 = true := by
  decide +kernel

private theorem step1200 : sourceRange pool 13 program 1200 240 = true := by
  decide +kernel

private theorem step1440 : sourceRange pool 13 program 1440 240 = true := by
  decide +kernel

private theorem step1680 : sourceRange pool 13 program 1680 240 = true := by
  decide +kernel

private theorem step1920 : sourceRange pool 13 program 1920 240 = true := by
  decide +kernel

private theorem step2160 : sourceRange pool 13 program 2160 240 = true := by
  decide +kernel

private theorem step2400 : sourceRange pool 13 program 2400 240 = true := by
  decide +kernel

theorem valid0 (i : ℕ) (lo : 0 ≤ i) (hi : i < 2640) :
    valid pool (compiledRelays 13) program i = true := by
  by_cases cut1200 : i < 1200
  · by_cases cut480 : i < 480
    · by_cases cut240 : i < 240
      · exact sourceRange_at step0 (by omega) (by omega)
      · exact sourceRange_at step240 (by omega) (by omega)
    · by_cases cut720 : i < 720
      · exact sourceRange_at step480 (by omega) (by omega)
      · by_cases cut960 : i < 960
        · exact sourceRange_at step720 (by omega) (by omega)
        · exact sourceRange_at step960 (by omega) (by omega)
  · by_cases cut1920 : i < 1920
    · by_cases cut1440 : i < 1440
      · exact sourceRange_at step1200 (by omega) (by omega)
      · by_cases cut1680 : i < 1680
        · exact sourceRange_at step1440 (by omega) (by omega)
        · exact sourceRange_at step1680 (by omega) (by omega)
    · by_cases cut2160 : i < 2160
      · exact sourceRange_at step1920 (by omega) (by omega)
      · by_cases cut2400 : i < 2400
        · exact sourceRange_at step2160 (by omega) (by omega)
        · exact sourceRange_at step2400 (by omega) (by omega)

end FreezeTag.Disk.Boundary.Certified.N13
