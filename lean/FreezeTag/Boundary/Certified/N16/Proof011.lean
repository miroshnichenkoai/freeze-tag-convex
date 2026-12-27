import FreezeTag.Boundary.RelayModel
import FreezeTag.Boundary.Certified.N16.Program

namespace FreezeTag.Disk.Boundary.Certified.N16
open FreezeTag.Disk.Boundary.Certificate

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

private theorem step15002 : checkRange pool (compiledRelays 16) program 15002 2 = true := by
  decide +kernel

private theorem step15004 : checkRange pool (compiledRelays 16) program 15004 3 = true := by
  decide +kernel

private theorem step15007 : checkRange pool (compiledRelays 16) program 15007 25 = true := by
  decide +kernel

private theorem step15032 : checkRange pool (compiledRelays 16) program 15032 48 = true := by
  decide +kernel

private theorem step15080 : checkRange pool (compiledRelays 16) program 15080 39 = true := by
  decide +kernel

private theorem step15119 : checkRange pool (compiledRelays 16) program 15119 1 = true := by
  decide +kernel

private theorem step15120 : checkRange pool (compiledRelays 16) program 15120 1 = true := by
  decide +kernel

private theorem step15121 : checkRange pool (compiledRelays 16) program 15121 1 = true := by
  decide +kernel

private theorem step15122 : checkRange pool (compiledRelays 16) program 15122 1 = true := by
  decide +kernel

private theorem step15123 : checkRange pool (compiledRelays 16) program 15123 1 = true := by
  decide +kernel

private theorem step15124 : checkRange pool (compiledRelays 16) program 15124 1 = true := by
  decide +kernel

private theorem step15125 : checkRange pool (compiledRelays 16) program 15125 1 = true := by
  decide +kernel

private theorem step15126 : checkRange pool (compiledRelays 16) program 15126 1 = true := by
  decide +kernel

private theorem step15127 : checkRange pool (compiledRelays 16) program 15127 2 = true := by
  decide +kernel

private theorem step15129 : checkRange pool (compiledRelays 16) program 15129 2 = true := by
  decide +kernel

private theorem step15131 : checkRange pool (compiledRelays 16) program 15131 3 = true := by
  decide +kernel

private theorem step15134 : checkRange pool (compiledRelays 16) program 15134 19 = true := by
  decide +kernel

private theorem step15153 : checkRange pool (compiledRelays 16) program 15153 48 = true := by
  decide +kernel

private theorem step15201 : checkRange pool (compiledRelays 16) program 15201 10 = true := by
  decide +kernel

private theorem step15211 : checkRange pool (compiledRelays 16) program 15211 3 = true := by
  decide +kernel

private theorem step15214 : checkRange pool (compiledRelays 16) program 15214 42 = true := by
  decide +kernel

private theorem step15256 : checkRange pool (compiledRelays 16) program 15256 48 = true := by
  decide +kernel

private theorem step15304 : checkRange pool (compiledRelays 16) program 15304 5 = true := by
  decide +kernel

private theorem step15309 : checkRange pool (compiledRelays 16) program 15309 1 = true := by
  decide +kernel

private theorem step15310 : checkRange pool (compiledRelays 16) program 15310 1 = true := by
  decide +kernel

private theorem step15311 : checkRange pool (compiledRelays 16) program 15311 1 = true := by
  decide +kernel

private theorem step15312 : checkRange pool (compiledRelays 16) program 15312 1 = true := by
  decide +kernel

private theorem step15313 : checkRange pool (compiledRelays 16) program 15313 1 = true := by
  decide +kernel

private theorem step15314 : checkRange pool (compiledRelays 16) program 15314 1 = true := by
  decide +kernel

private theorem step15315 : checkRange pool (compiledRelays 16) program 15315 1 = true := by
  decide +kernel

private theorem step15316 : checkRange pool (compiledRelays 16) program 15316 2 = true := by
  decide +kernel

private theorem step15318 : checkRange pool (compiledRelays 16) program 15318 2 = true := by
  decide +kernel

private theorem step15320 : checkRange pool (compiledRelays 16) program 15320 3 = true := by
  decide +kernel

private theorem step15323 : checkRange pool (compiledRelays 16) program 15323 5 = true := by
  decide +kernel

private theorem step15328 : checkRange pool (compiledRelays 16) program 15328 2 = true := by
  decide +kernel

private theorem step15330 : checkRange pool (compiledRelays 16) program 15330 3 = true := by
  decide +kernel

private theorem step15333 : checkRange pool (compiledRelays 16) program 15333 24 = true := by
  decide +kernel

private theorem step15357 : checkRange pool (compiledRelays 16) program 15357 22 = true := by
  decide +kernel

private theorem step15379 : checkRange pool (compiledRelays 16) program 15379 1 = true := by
  decide +kernel

private theorem step15380 : checkRange pool (compiledRelays 16) program 15380 1 = true := by
  decide +kernel

private theorem step15381 : checkRange pool (compiledRelays 16) program 15381 1 = true := by
  decide +kernel

private theorem step15382 : checkRange pool (compiledRelays 16) program 15382 1 = true := by
  decide +kernel

private theorem step15383 : checkRange pool (compiledRelays 16) program 15383 1 = true := by
  decide +kernel

private theorem step15384 : checkRange pool (compiledRelays 16) program 15384 1 = true := by
  decide +kernel

private theorem step15385 : checkRange pool (compiledRelays 16) program 15385 1 = true := by
  decide +kernel

private theorem step15386 : checkRange pool (compiledRelays 16) program 15386 2 = true := by
  decide +kernel

private theorem step15388 : checkRange pool (compiledRelays 16) program 15388 2 = true := by
  decide +kernel

private theorem step15390 : checkRange pool (compiledRelays 16) program 15390 2 = true := by
  decide +kernel

private theorem step15392 : checkRange pool (compiledRelays 16) program 15392 3 = true := by
  decide +kernel

private theorem step15395 : checkRange pool (compiledRelays 16) program 15395 48 = true := by
  decide +kernel

private theorem step15443 : checkRange pool (compiledRelays 16) program 15443 39 = true := by
  decide +kernel

private theorem step15482 : checkRange pool (compiledRelays 16) program 15482 2 = true := by
  decide +kernel

private theorem step15484 : checkRange pool (compiledRelays 16) program 15484 4 = true := by
  decide +kernel

private theorem step15488 : checkRange pool (compiledRelays 16) program 15488 28 = true := by
  decide +kernel

private theorem step15516 : checkRange pool (compiledRelays 16) program 15516 2 = true := by
  decide +kernel

theorem valid15002 (i : ℕ) (lo : 15002 ≤ i) (hi : i < 15518) :
    valid pool (compiledRelays 16) program i = true := by
  by_cases cut15313 : i < 15313
  · by_cases cut15127 : i < 15127
    · by_cases cut15120 : i < 15120
      · by_cases cut15032 : i < 15032
        · by_cases cut15004 : i < 15004
          · exact checkRange_at step15002 (by omega) (by omega)
          · by_cases cut15007 : i < 15007
            · exact checkRange_at step15004 (by omega) (by omega)
            · exact checkRange_at step15007 (by omega) (by omega)
        · by_cases cut15080 : i < 15080
          · exact checkRange_at step15032 (by omega) (by omega)
          · by_cases cut15119 : i < 15119
            · exact checkRange_at step15080 (by omega) (by omega)
            · exact checkRange_at step15119 (by omega) (by omega)
      · by_cases cut15123 : i < 15123
        · by_cases cut15121 : i < 15121
          · exact checkRange_at step15120 (by omega) (by omega)
          · by_cases cut15122 : i < 15122
            · exact checkRange_at step15121 (by omega) (by omega)
            · exact checkRange_at step15122 (by omega) (by omega)
        · by_cases cut15125 : i < 15125
          · by_cases cut15124 : i < 15124
            · exact checkRange_at step15123 (by omega) (by omega)
            · exact checkRange_at step15124 (by omega) (by omega)
          · by_cases cut15126 : i < 15126
            · exact checkRange_at step15125 (by omega) (by omega)
            · exact checkRange_at step15126 (by omega) (by omega)
    · by_cases cut15214 : i < 15214
      · by_cases cut15134 : i < 15134
        · by_cases cut15129 : i < 15129
          · exact checkRange_at step15127 (by omega) (by omega)
          · by_cases cut15131 : i < 15131
            · exact checkRange_at step15129 (by omega) (by omega)
            · exact checkRange_at step15131 (by omega) (by omega)
        · by_cases cut15201 : i < 15201
          · by_cases cut15153 : i < 15153
            · exact checkRange_at step15134 (by omega) (by omega)
            · exact checkRange_at step15153 (by omega) (by omega)
          · by_cases cut15211 : i < 15211
            · exact checkRange_at step15201 (by omega) (by omega)
            · exact checkRange_at step15211 (by omega) (by omega)
      · by_cases cut15309 : i < 15309
        · by_cases cut15256 : i < 15256
          · exact checkRange_at step15214 (by omega) (by omega)
          · by_cases cut15304 : i < 15304
            · exact checkRange_at step15256 (by omega) (by omega)
            · exact checkRange_at step15304 (by omega) (by omega)
        · by_cases cut15311 : i < 15311
          · by_cases cut15310 : i < 15310
            · exact checkRange_at step15309 (by omega) (by omega)
            · exact checkRange_at step15310 (by omega) (by omega)
          · by_cases cut15312 : i < 15312
            · exact checkRange_at step15311 (by omega) (by omega)
            · exact checkRange_at step15312 (by omega) (by omega)
  · by_cases cut15382 : i < 15382
    · by_cases cut15328 : i < 15328
      · by_cases cut15316 : i < 15316
        · by_cases cut15314 : i < 15314
          · exact checkRange_at step15313 (by omega) (by omega)
          · by_cases cut15315 : i < 15315
            · exact checkRange_at step15314 (by omega) (by omega)
            · exact checkRange_at step15315 (by omega) (by omega)
        · by_cases cut15320 : i < 15320
          · by_cases cut15318 : i < 15318
            · exact checkRange_at step15316 (by omega) (by omega)
            · exact checkRange_at step15318 (by omega) (by omega)
          · by_cases cut15323 : i < 15323
            · exact checkRange_at step15320 (by omega) (by omega)
            · exact checkRange_at step15323 (by omega) (by omega)
      · by_cases cut15357 : i < 15357
        · by_cases cut15330 : i < 15330
          · exact checkRange_at step15328 (by omega) (by omega)
          · by_cases cut15333 : i < 15333
            · exact checkRange_at step15330 (by omega) (by omega)
            · exact checkRange_at step15333 (by omega) (by omega)
        · by_cases cut15380 : i < 15380
          · by_cases cut15379 : i < 15379
            · exact checkRange_at step15357 (by omega) (by omega)
            · exact checkRange_at step15379 (by omega) (by omega)
          · by_cases cut15381 : i < 15381
            · exact checkRange_at step15380 (by omega) (by omega)
            · exact checkRange_at step15381 (by omega) (by omega)
    · by_cases cut15392 : i < 15392
      · by_cases cut15385 : i < 15385
        · by_cases cut15383 : i < 15383
          · exact checkRange_at step15382 (by omega) (by omega)
          · by_cases cut15384 : i < 15384
            · exact checkRange_at step15383 (by omega) (by omega)
            · exact checkRange_at step15384 (by omega) (by omega)
        · by_cases cut15388 : i < 15388
          · by_cases cut15386 : i < 15386
            · exact checkRange_at step15385 (by omega) (by omega)
            · exact checkRange_at step15386 (by omega) (by omega)
          · by_cases cut15390 : i < 15390
            · exact checkRange_at step15388 (by omega) (by omega)
            · exact checkRange_at step15390 (by omega) (by omega)
      · by_cases cut15482 : i < 15482
        · by_cases cut15395 : i < 15395
          · exact checkRange_at step15392 (by omega) (by omega)
          · by_cases cut15443 : i < 15443
            · exact checkRange_at step15395 (by omega) (by omega)
            · exact checkRange_at step15443 (by omega) (by omega)
        · by_cases cut15488 : i < 15488
          · by_cases cut15484 : i < 15484
            · exact checkRange_at step15482 (by omega) (by omega)
            · exact checkRange_at step15484 (by omega) (by omega)
          · by_cases cut15516 : i < 15516
            · exact checkRange_at step15488 (by omega) (by omega)
            · exact checkRange_at step15516 (by omega) (by omega)

end FreezeTag.Disk.Boundary.Certified.N16
