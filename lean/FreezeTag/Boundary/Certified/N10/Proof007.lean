import FreezeTag.Boundary.Certificate
import FreezeTag.Boundary.Certified.N10.Program

namespace FreezeTag.Disk.Boundary.Certified.N10
open FreezeTag.Disk.Boundary.Certificate

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

private theorem step7263 : checkRange pool (compiled 10) program 7263 1 = true := by
  decide +kernel

private theorem step7264 : checkRange pool (compiled 10) program 7264 1 = true := by
  decide +kernel

private theorem step7265 : checkRange pool (compiled 10) program 7265 1 = true := by
  decide +kernel

private theorem step7266 : checkRange pool (compiled 10) program 7266 2 = true := by
  decide +kernel

private theorem step7268 : checkRange pool (compiled 10) program 7268 1 = true := by
  decide +kernel

private theorem step7269 : checkRange pool (compiled 10) program 7269 3 = true := by
  decide +kernel

private theorem step7272 : checkRange pool (compiled 10) program 7272 1 = true := by
  decide +kernel

private theorem step7273 : checkRange pool (compiled 10) program 7273 1 = true := by
  decide +kernel

private theorem step7274 : checkRange pool (compiled 10) program 7274 48 = true := by
  decide +kernel

private theorem step7322 : checkRange pool (compiled 10) program 7322 48 = true := by
  decide +kernel

private theorem step7370 : checkRange pool (compiled 10) program 7370 42 = true := by
  decide +kernel

private theorem step7412 : checkRange pool (compiled 10) program 7412 1 = true := by
  decide +kernel

private theorem step7413 : checkRange pool (compiled 10) program 7413 1 = true := by
  decide +kernel

private theorem step7414 : checkRange pool (compiled 10) program 7414 3 = true := by
  decide +kernel

private theorem step7417 : checkRange pool (compiled 10) program 7417 2 = true := by
  decide +kernel

private theorem step7419 : checkRange pool (compiled 10) program 7419 1 = true := by
  decide +kernel

private theorem step7420 : checkRange pool (compiled 10) program 7420 1 = true := by
  decide +kernel

private theorem step7421 : checkRange pool (compiled 10) program 7421 1 = true := by
  decide +kernel

private theorem step7422 : checkRange pool (compiled 10) program 7422 20 = true := by
  decide +kernel

theorem valid7263 (i : ℕ) (lo : 7263 ≤ i) (hi : i < 7442) :
    valid pool (compiled 10) program i = true := by
  by_cases cut7322 : i < 7322
  · by_cases cut7268 : i < 7268
    · by_cases cut7265 : i < 7265
      · by_cases cut7264 : i < 7264
        · exact checkRange_at step7263 (by omega) (by omega)
        · exact checkRange_at step7264 (by omega) (by omega)
      · by_cases cut7266 : i < 7266
        · exact checkRange_at step7265 (by omega) (by omega)
        · exact checkRange_at step7266 (by omega) (by omega)
    · by_cases cut7272 : i < 7272
      · by_cases cut7269 : i < 7269
        · exact checkRange_at step7268 (by omega) (by omega)
        · exact checkRange_at step7269 (by omega) (by omega)
      · by_cases cut7273 : i < 7273
        · exact checkRange_at step7272 (by omega) (by omega)
        · by_cases cut7274 : i < 7274
          · exact checkRange_at step7273 (by omega) (by omega)
          · exact checkRange_at step7274 (by omega) (by omega)
  · by_cases cut7417 : i < 7417
    · by_cases cut7412 : i < 7412
      · by_cases cut7370 : i < 7370
        · exact checkRange_at step7322 (by omega) (by omega)
        · exact checkRange_at step7370 (by omega) (by omega)
      · by_cases cut7413 : i < 7413
        · exact checkRange_at step7412 (by omega) (by omega)
        · by_cases cut7414 : i < 7414
          · exact checkRange_at step7413 (by omega) (by omega)
          · exact checkRange_at step7414 (by omega) (by omega)
    · by_cases cut7420 : i < 7420
      · by_cases cut7419 : i < 7419
        · exact checkRange_at step7417 (by omega) (by omega)
        · exact checkRange_at step7419 (by omega) (by omega)
      · by_cases cut7421 : i < 7421
        · exact checkRange_at step7420 (by omega) (by omega)
        · by_cases cut7422 : i < 7422
          · exact checkRange_at step7421 (by omega) (by omega)
          · exact checkRange_at step7422 (by omega) (by omega)

end FreezeTag.Disk.Boundary.Certified.N10
