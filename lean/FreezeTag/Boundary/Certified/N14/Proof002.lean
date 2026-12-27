import FreezeTag.Boundary.SourceLookup
import FreezeTag.Boundary.Certified.N14.Program

namespace FreezeTag.Disk.Boundary.Certified.N14
open FreezeTag.Disk.Boundary.Certificate

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

private theorem step5280 : sourceRange pool 14 program 5280 240 = true := by
  decide +kernel

private theorem step5520 : sourceRange pool 14 program 5520 240 = true := by
  decide +kernel

private theorem step5760 : sourceRange pool 14 program 5760 240 = true := by
  decide +kernel

private theorem step6000 : sourceRange pool 14 program 6000 240 = true := by
  decide +kernel

private theorem step6240 : sourceRange pool 14 program 6240 240 = true := by
  decide +kernel

private theorem step6480 : sourceRange pool 14 program 6480 240 = true := by
  decide +kernel

private theorem step6720 : sourceRange pool 14 program 6720 240 = true := by
  decide +kernel

private theorem step6960 : sourceRange pool 14 program 6960 240 = true := by
  decide +kernel

private theorem step7200 : sourceRange pool 14 program 7200 240 = true := by
  decide +kernel

private theorem step7440 : sourceRange pool 14 program 7440 240 = true := by
  decide +kernel

private theorem step7680 : sourceRange pool 14 program 7680 240 = true := by
  decide +kernel

theorem valid5280 (i : ℕ) (lo : 5280 ≤ i) (hi : i < 7920) :
    valid pool (compiledRelays 14) program i = true := by
  by_cases cut6480 : i < 6480
  · by_cases cut5760 : i < 5760
    · by_cases cut5520 : i < 5520
      · exact sourceRange_at step5280 (by omega) (by omega)
      · exact sourceRange_at step5520 (by omega) (by omega)
    · by_cases cut6000 : i < 6000
      · exact sourceRange_at step5760 (by omega) (by omega)
      · by_cases cut6240 : i < 6240
        · exact sourceRange_at step6000 (by omega) (by omega)
        · exact sourceRange_at step6240 (by omega) (by omega)
  · by_cases cut7200 : i < 7200
    · by_cases cut6720 : i < 6720
      · exact sourceRange_at step6480 (by omega) (by omega)
      · by_cases cut6960 : i < 6960
        · exact sourceRange_at step6720 (by omega) (by omega)
        · exact sourceRange_at step6960 (by omega) (by omega)
    · by_cases cut7440 : i < 7440
      · exact sourceRange_at step7200 (by omega) (by omega)
      · by_cases cut7680 : i < 7680
        · exact sourceRange_at step7440 (by omega) (by omega)
        · exact sourceRange_at step7680 (by omega) (by omega)

end FreezeTag.Disk.Boundary.Certified.N14
