import FreezeTag.Boundary.RelayModel
import FreezeTag.Boundary.Certified.N13.Program

namespace FreezeTag.Disk.Boundary.Certified.N13
open FreezeTag.Disk.Boundary.Certificate

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

private theorem step12929 : checkRange pool (compiledRelays 13) program 12929 48 = true := by
  decide +kernel

private theorem step12977 : checkRange pool (compiledRelays 13) program 12977 48 = true := by
  decide +kernel

private theorem step13025 : checkRange pool (compiledRelays 13) program 13025 48 = true := by
  decide +kernel

private theorem step13073 : checkRange pool (compiledRelays 13) program 13073 48 = true := by
  decide +kernel

private theorem step13121 : checkRange pool (compiledRelays 13) program 13121 48 = true := by
  decide +kernel

private theorem step13169 : checkRange pool (compiledRelays 13) program 13169 44 = true := by
  decide +kernel

private theorem step13213 : checkRange pool (compiledRelays 13) program 13213 35 = true := by
  decide +kernel

private theorem step13248 : checkRange pool (compiledRelays 13) program 13248 21 = true := by
  decide +kernel

private theorem step13269 : checkRange pool (compiledRelays 13) program 13269 8 = true := by
  decide +kernel

private theorem step13277 : checkRange pool (compiledRelays 13) program 13277 1 = true := by
  decide +kernel

theorem valid12929 (i : ℕ) (lo : 12929 ≤ i) (hi : i < 13278) :
    valid pool (compiledRelays 13) program i = true := by
  by_cases cut13169 : i < 13169
  · by_cases cut13025 : i < 13025
    · by_cases cut12977 : i < 12977
      · exact checkRange_at step12929 (by omega) (by omega)
      · exact checkRange_at step12977 (by omega) (by omega)
    · by_cases cut13073 : i < 13073
      · exact checkRange_at step13025 (by omega) (by omega)
      · by_cases cut13121 : i < 13121
        · exact checkRange_at step13073 (by omega) (by omega)
        · exact checkRange_at step13121 (by omega) (by omega)
  · by_cases cut13248 : i < 13248
    · by_cases cut13213 : i < 13213
      · exact checkRange_at step13169 (by omega) (by omega)
      · exact checkRange_at step13213 (by omega) (by omega)
    · by_cases cut13269 : i < 13269
      · exact checkRange_at step13248 (by omega) (by omega)
      · by_cases cut13277 : i < 13277
        · exact checkRange_at step13269 (by omega) (by omega)
        · exact checkRange_at step13277 (by omega) (by omega)

end FreezeTag.Disk.Boundary.Certified.N13
