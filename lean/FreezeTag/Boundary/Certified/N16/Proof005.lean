import FreezeTag.Boundary.RelayModel
import FreezeTag.Boundary.Certified.N16.Program

namespace FreezeTag.Disk.Boundary.Certified.N16
open FreezeTag.Disk.Boundary.Certificate

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

private theorem step11002 : checkRange pool (compiledRelays 16) program 11002 25 = true := by
  decide +kernel

private theorem step11027 : checkRange pool (compiledRelays 16) program 11027 1 = true := by
  decide +kernel

private theorem step11028 : checkRange pool (compiledRelays 16) program 11028 1 = true := by
  decide +kernel

private theorem step11029 : checkRange pool (compiledRelays 16) program 11029 1 = true := by
  decide +kernel

private theorem step11030 : checkRange pool (compiledRelays 16) program 11030 1 = true := by
  decide +kernel

private theorem step11031 : checkRange pool (compiledRelays 16) program 11031 1 = true := by
  decide +kernel

private theorem step11032 : checkRange pool (compiledRelays 16) program 11032 1 = true := by
  decide +kernel

private theorem step11033 : checkRange pool (compiledRelays 16) program 11033 1 = true := by
  decide +kernel

private theorem step11034 : checkRange pool (compiledRelays 16) program 11034 2 = true := by
  decide +kernel

private theorem step11036 : checkRange pool (compiledRelays 16) program 11036 2 = true := by
  decide +kernel

private theorem step11038 : checkRange pool (compiledRelays 16) program 11038 3 = true := by
  decide +kernel

private theorem step11041 : checkRange pool (compiledRelays 16) program 11041 22 = true := by
  decide +kernel

private theorem step11063 : checkRange pool (compiledRelays 16) program 11063 1 = true := by
  decide +kernel

private theorem step11064 : checkRange pool (compiledRelays 16) program 11064 2 = true := by
  decide +kernel

private theorem step11066 : checkRange pool (compiledRelays 16) program 11066 2 = true := by
  decide +kernel

private theorem step11068 : checkRange pool (compiledRelays 16) program 11068 3 = true := by
  decide +kernel

private theorem step11071 : checkRange pool (compiledRelays 16) program 11071 10 = true := by
  decide +kernel

private theorem step11081 : checkRange pool (compiledRelays 16) program 11081 1 = true := by
  decide +kernel

private theorem step11082 : checkRange pool (compiledRelays 16) program 11082 2 = true := by
  decide +kernel

private theorem step11084 : checkRange pool (compiledRelays 16) program 11084 2 = true := by
  decide +kernel

private theorem step11086 : checkRange pool (compiledRelays 16) program 11086 3 = true := by
  decide +kernel

private theorem step11089 : checkRange pool (compiledRelays 16) program 11089 16 = true := by
  decide +kernel

private theorem step11105 : checkRange pool (compiledRelays 16) program 11105 3 = true := by
  decide +kernel

private theorem step11108 : checkRange pool (compiledRelays 16) program 11108 8 = true := by
  decide +kernel

private theorem step11116 : checkRange pool (compiledRelays 16) program 11116 3 = true := by
  decide +kernel

private theorem step11119 : checkRange pool (compiledRelays 16) program 11119 47 = true := by
  decide +kernel

private theorem step11166 : checkRange pool (compiledRelays 16) program 11166 48 = true := by
  decide +kernel

private theorem step11214 : checkRange pool (compiledRelays 16) program 11214 17 = true := by
  decide +kernel

private theorem step11231 : checkRange pool (compiledRelays 16) program 11231 48 = true := by
  decide +kernel

private theorem step11279 : checkRange pool (compiledRelays 16) program 11279 10 = true := by
  decide +kernel

private theorem step11289 : checkRange pool (compiledRelays 16) program 11289 2 = true := by
  decide +kernel

private theorem step11291 : checkRange pool (compiledRelays 16) program 11291 2 = true := by
  decide +kernel

private theorem step11293 : checkRange pool (compiledRelays 16) program 11293 3 = true := by
  decide +kernel

private theorem step11296 : checkRange pool (compiledRelays 16) program 11296 9 = true := by
  decide +kernel

private theorem step11305 : checkRange pool (compiledRelays 16) program 11305 1 = true := by
  decide +kernel

private theorem step11306 : checkRange pool (compiledRelays 16) program 11306 2 = true := by
  decide +kernel

private theorem step11308 : checkRange pool (compiledRelays 16) program 11308 2 = true := by
  decide +kernel

private theorem step11310 : checkRange pool (compiledRelays 16) program 11310 3 = true := by
  decide +kernel

private theorem step11313 : checkRange pool (compiledRelays 16) program 11313 29 = true := by
  decide +kernel

private theorem step11342 : checkRange pool (compiledRelays 16) program 11342 27 = true := by
  decide +kernel

private theorem step11369 : checkRange pool (compiledRelays 16) program 11369 1 = true := by
  decide +kernel

private theorem step11370 : checkRange pool (compiledRelays 16) program 11370 1 = true := by
  decide +kernel

private theorem step11371 : checkRange pool (compiledRelays 16) program 11371 1 = true := by
  decide +kernel

private theorem step11372 : checkRange pool (compiledRelays 16) program 11372 1 = true := by
  decide +kernel

private theorem step11373 : checkRange pool (compiledRelays 16) program 11373 1 = true := by
  decide +kernel

private theorem step11374 : checkRange pool (compiledRelays 16) program 11374 1 = true := by
  decide +kernel

private theorem step11375 : checkRange pool (compiledRelays 16) program 11375 2 = true := by
  decide +kernel

private theorem step11377 : checkRange pool (compiledRelays 16) program 11377 2 = true := by
  decide +kernel

private theorem step11379 : checkRange pool (compiledRelays 16) program 11379 2 = true := by
  decide +kernel

private theorem step11381 : checkRange pool (compiledRelays 16) program 11381 3 = true := by
  decide +kernel

private theorem step11384 : checkRange pool (compiledRelays 16) program 11384 19 = true := by
  decide +kernel

private theorem step11403 : checkRange pool (compiledRelays 16) program 11403 3 = true := by
  decide +kernel

private theorem step11406 : checkRange pool (compiledRelays 16) program 11406 2 = true := by
  decide +kernel

private theorem step11408 : checkRange pool (compiledRelays 16) program 11408 3 = true := by
  decide +kernel

private theorem step11411 : checkRange pool (compiledRelays 16) program 11411 6 = true := by
  decide +kernel

theorem valid11002 (i : ℕ) (lo : 11002 ≤ i) (hi : i < 11417) :
    valid pool (compiledRelays 16) program i = true := by
  by_cases cut11214 : i < 11214
  · by_cases cut11064 : i < 11064
    · by_cases cut11032 : i < 11032
      · by_cases cut11029 : i < 11029
        · by_cases cut11027 : i < 11027
          · exact checkRange_at step11002 (by omega) (by omega)
          · by_cases cut11028 : i < 11028
            · exact checkRange_at step11027 (by omega) (by omega)
            · exact checkRange_at step11028 (by omega) (by omega)
        · by_cases cut11030 : i < 11030
          · exact checkRange_at step11029 (by omega) (by omega)
          · by_cases cut11031 : i < 11031
            · exact checkRange_at step11030 (by omega) (by omega)
            · exact checkRange_at step11031 (by omega) (by omega)
      · by_cases cut11036 : i < 11036
        · by_cases cut11033 : i < 11033
          · exact checkRange_at step11032 (by omega) (by omega)
          · by_cases cut11034 : i < 11034
            · exact checkRange_at step11033 (by omega) (by omega)
            · exact checkRange_at step11034 (by omega) (by omega)
        · by_cases cut11041 : i < 11041
          · by_cases cut11038 : i < 11038
            · exact checkRange_at step11036 (by omega) (by omega)
            · exact checkRange_at step11038 (by omega) (by omega)
          · by_cases cut11063 : i < 11063
            · exact checkRange_at step11041 (by omega) (by omega)
            · exact checkRange_at step11063 (by omega) (by omega)
    · by_cases cut11086 : i < 11086
      · by_cases cut11071 : i < 11071
        · by_cases cut11066 : i < 11066
          · exact checkRange_at step11064 (by omega) (by omega)
          · by_cases cut11068 : i < 11068
            · exact checkRange_at step11066 (by omega) (by omega)
            · exact checkRange_at step11068 (by omega) (by omega)
        · by_cases cut11082 : i < 11082
          · by_cases cut11081 : i < 11081
            · exact checkRange_at step11071 (by omega) (by omega)
            · exact checkRange_at step11081 (by omega) (by omega)
          · by_cases cut11084 : i < 11084
            · exact checkRange_at step11082 (by omega) (by omega)
            · exact checkRange_at step11084 (by omega) (by omega)
      · by_cases cut11108 : i < 11108
        · by_cases cut11089 : i < 11089
          · exact checkRange_at step11086 (by omega) (by omega)
          · by_cases cut11105 : i < 11105
            · exact checkRange_at step11089 (by omega) (by omega)
            · exact checkRange_at step11105 (by omega) (by omega)
        · by_cases cut11119 : i < 11119
          · by_cases cut11116 : i < 11116
            · exact checkRange_at step11108 (by omega) (by omega)
            · exact checkRange_at step11116 (by omega) (by omega)
          · by_cases cut11166 : i < 11166
            · exact checkRange_at step11119 (by omega) (by omega)
            · exact checkRange_at step11166 (by omega) (by omega)
  · by_cases cut11370 : i < 11370
    · by_cases cut11305 : i < 11305
      · by_cases cut11289 : i < 11289
        · by_cases cut11231 : i < 11231
          · exact checkRange_at step11214 (by omega) (by omega)
          · by_cases cut11279 : i < 11279
            · exact checkRange_at step11231 (by omega) (by omega)
            · exact checkRange_at step11279 (by omega) (by omega)
        · by_cases cut11293 : i < 11293
          · by_cases cut11291 : i < 11291
            · exact checkRange_at step11289 (by omega) (by omega)
            · exact checkRange_at step11291 (by omega) (by omega)
          · by_cases cut11296 : i < 11296
            · exact checkRange_at step11293 (by omega) (by omega)
            · exact checkRange_at step11296 (by omega) (by omega)
      · by_cases cut11310 : i < 11310
        · by_cases cut11306 : i < 11306
          · exact checkRange_at step11305 (by omega) (by omega)
          · by_cases cut11308 : i < 11308
            · exact checkRange_at step11306 (by omega) (by omega)
            · exact checkRange_at step11308 (by omega) (by omega)
        · by_cases cut11342 : i < 11342
          · by_cases cut11313 : i < 11313
            · exact checkRange_at step11310 (by omega) (by omega)
            · exact checkRange_at step11313 (by omega) (by omega)
          · by_cases cut11369 : i < 11369
            · exact checkRange_at step11342 (by omega) (by omega)
            · exact checkRange_at step11369 (by omega) (by omega)
    · by_cases cut11379 : i < 11379
      · by_cases cut11373 : i < 11373
        · by_cases cut11371 : i < 11371
          · exact checkRange_at step11370 (by omega) (by omega)
          · by_cases cut11372 : i < 11372
            · exact checkRange_at step11371 (by omega) (by omega)
            · exact checkRange_at step11372 (by omega) (by omega)
        · by_cases cut11375 : i < 11375
          · by_cases cut11374 : i < 11374
            · exact checkRange_at step11373 (by omega) (by omega)
            · exact checkRange_at step11374 (by omega) (by omega)
          · by_cases cut11377 : i < 11377
            · exact checkRange_at step11375 (by omega) (by omega)
            · exact checkRange_at step11377 (by omega) (by omega)
      · by_cases cut11403 : i < 11403
        · by_cases cut11381 : i < 11381
          · exact checkRange_at step11379 (by omega) (by omega)
          · by_cases cut11384 : i < 11384
            · exact checkRange_at step11381 (by omega) (by omega)
            · exact checkRange_at step11384 (by omega) (by omega)
        · by_cases cut11408 : i < 11408
          · by_cases cut11406 : i < 11406
            · exact checkRange_at step11403 (by omega) (by omega)
            · exact checkRange_at step11406 (by omega) (by omega)
          · by_cases cut11411 : i < 11411
            · exact checkRange_at step11408 (by omega) (by omega)
            · exact checkRange_at step11411 (by omega) (by omega)

end FreezeTag.Disk.Boundary.Certified.N16
