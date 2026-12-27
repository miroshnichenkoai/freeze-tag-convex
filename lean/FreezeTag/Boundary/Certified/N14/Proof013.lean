import FreezeTag.Boundary.RelayModel
import FreezeTag.Boundary.Certified.N14.Program

namespace FreezeTag.Disk.Boundary.Certified.N14
open FreezeTag.Disk.Boundary.Certificate

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

private theorem step19510 : checkRange pool (compiledRelays 14) program 19510 1 = true := by
  decide +kernel

private theorem step19511 : checkRange pool (compiledRelays 14) program 19511 1 = true := by
  decide +kernel

private theorem step19512 : checkRange pool (compiledRelays 14) program 19512 1 = true := by
  decide +kernel

private theorem step19513 : checkRange pool (compiledRelays 14) program 19513 1 = true := by
  decide +kernel

private theorem step19514 : checkRange pool (compiledRelays 14) program 19514 1 = true := by
  decide +kernel

private theorem step19515 : checkRange pool (compiledRelays 14) program 19515 1 = true := by
  decide +kernel

private theorem step19516 : checkRange pool (compiledRelays 14) program 19516 1 = true := by
  decide +kernel

private theorem step19517 : checkRange pool (compiledRelays 14) program 19517 1 = true := by
  decide +kernel

private theorem step19518 : checkRange pool (compiledRelays 14) program 19518 1 = true := by
  decide +kernel

private theorem step19519 : checkRange pool (compiledRelays 14) program 19519 1 = true := by
  decide +kernel

private theorem step19520 : checkRange pool (compiledRelays 14) program 19520 38 = true := by
  decide +kernel

private theorem step19558 : checkRange pool (compiledRelays 14) program 19558 14 = true := by
  decide +kernel

theorem valid19510 (i : ℕ) (lo : 19510 ≤ i) (hi : i < 19572) :
    valid pool (compiledRelays 14) program i = true := by
  by_cases cut19516 : i < 19516
  · by_cases cut19513 : i < 19513
    · by_cases cut19511 : i < 19511
      · exact checkRange_at step19510 (by omega) (by omega)
      · by_cases cut19512 : i < 19512
        · exact checkRange_at step19511 (by omega) (by omega)
        · exact checkRange_at step19512 (by omega) (by omega)
    · by_cases cut19514 : i < 19514
      · exact checkRange_at step19513 (by omega) (by omega)
      · by_cases cut19515 : i < 19515
        · exact checkRange_at step19514 (by omega) (by omega)
        · exact checkRange_at step19515 (by omega) (by omega)
  · by_cases cut19519 : i < 19519
    · by_cases cut19517 : i < 19517
      · exact checkRange_at step19516 (by omega) (by omega)
      · by_cases cut19518 : i < 19518
        · exact checkRange_at step19517 (by omega) (by omega)
        · exact checkRange_at step19518 (by omega) (by omega)
    · by_cases cut19520 : i < 19520
      · exact checkRange_at step19519 (by omega) (by omega)
      · by_cases cut19558 : i < 19558
        · exact checkRange_at step19520 (by omega) (by omega)
        · exact checkRange_at step19558 (by omega) (by omega)

end FreezeTag.Disk.Boundary.Certified.N14
