import FreezeTag.Boundary.Certificate
import FreezeTag.Boundary.Certified.N12.Program

namespace FreezeTag.Disk.Boundary.Certified.N12
open FreezeTag.Disk.Boundary.Certificate

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

private theorem step10560 : checkRange pool (compiled 12) program 10560 48 = true := by
  decide +kernel

private theorem step10608 : checkRange pool (compiled 12) program 10608 48 = true := by
  decide +kernel

private theorem step10656 : checkRange pool (compiled 12) program 10656 48 = true := by
  decide +kernel

private theorem step10704 : checkRange pool (compiled 12) program 10704 48 = true := by
  decide +kernel

private theorem step10752 : checkRange pool (compiled 12) program 10752 48 = true := by
  decide +kernel

private theorem step10800 : checkRange pool (compiled 12) program 10800 48 = true := by
  decide +kernel

private theorem step10848 : checkRange pool (compiled 12) program 10848 48 = true := by
  decide +kernel

private theorem step10896 : checkRange pool (compiled 12) program 10896 48 = true := by
  decide +kernel

private theorem step10944 : checkRange pool (compiled 12) program 10944 48 = true := by
  decide +kernel

private theorem step10992 : checkRange pool (compiled 12) program 10992 48 = true := by
  decide +kernel

private theorem step11040 : checkRange pool (compiled 12) program 11040 48 = true := by
  decide +kernel

private theorem step11088 : checkRange pool (compiled 12) program 11088 48 = true := by
  decide +kernel

private theorem step11136 : checkRange pool (compiled 12) program 11136 48 = true := by
  decide +kernel

private theorem step11184 : checkRange pool (compiled 12) program 11184 48 = true := by
  decide +kernel

private theorem step11232 : checkRange pool (compiled 12) program 11232 48 = true := by
  decide +kernel

private theorem step11280 : checkRange pool (compiled 12) program 11280 48 = true := by
  decide +kernel

private theorem step11328 : checkRange pool (compiled 12) program 11328 48 = true := by
  decide +kernel

private theorem step11376 : checkRange pool (compiled 12) program 11376 21 = true := by
  decide +kernel

private theorem step11397 : checkRange pool (compiled 12) program 11397 1 = true := by
  decide +kernel

private theorem step11398 : checkRange pool (compiled 12) program 11398 1 = true := by
  decide +kernel

private theorem step11399 : checkRange pool (compiled 12) program 11399 1 = true := by
  decide +kernel

private theorem step11400 : checkRange pool (compiled 12) program 11400 1 = true := by
  decide +kernel

private theorem step11401 : checkRange pool (compiled 12) program 11401 1 = true := by
  decide +kernel

private theorem step11402 : checkRange pool (compiled 12) program 11402 6 = true := by
  decide +kernel

private theorem step11408 : checkRange pool (compiled 12) program 11408 4 = true := by
  decide +kernel

private theorem step11412 : checkRange pool (compiled 12) program 11412 1 = true := by
  decide +kernel

private theorem step11413 : checkRange pool (compiled 12) program 11413 2 = true := by
  decide +kernel

private theorem step11415 : checkRange pool (compiled 12) program 11415 1 = true := by
  decide +kernel

private theorem step11416 : checkRange pool (compiled 12) program 11416 1 = true := by
  decide +kernel

private theorem step11417 : checkRange pool (compiled 12) program 11417 2 = true := by
  decide +kernel

private theorem step11419 : checkRange pool (compiled 12) program 11419 1 = true := by
  decide +kernel

private theorem step11420 : checkRange pool (compiled 12) program 11420 5 = true := by
  decide +kernel

private theorem step11425 : checkRange pool (compiled 12) program 11425 1 = true := by
  decide +kernel

private theorem step11426 : checkRange pool (compiled 12) program 11426 1 = true := by
  decide +kernel

private theorem step11427 : checkRange pool (compiled 12) program 11427 1 = true := by
  decide +kernel

private theorem step11428 : checkRange pool (compiled 12) program 11428 1 = true := by
  decide +kernel

private theorem step11429 : checkRange pool (compiled 12) program 11429 1 = true := by
  decide +kernel

private theorem step11430 : checkRange pool (compiled 12) program 11430 1 = true := by
  decide +kernel

private theorem step11431 : checkRange pool (compiled 12) program 11431 1 = true := by
  decide +kernel

private theorem step11432 : checkRange pool (compiled 12) program 11432 1 = true := by
  decide +kernel

private theorem step11433 : checkRange pool (compiled 12) program 11433 4 = true := by
  decide +kernel

private theorem step11437 : checkRange pool (compiled 12) program 11437 1 = true := by
  decide +kernel

private theorem step11438 : checkRange pool (compiled 12) program 11438 1 = true := by
  decide +kernel

private theorem step11439 : checkRange pool (compiled 12) program 11439 1 = true := by
  decide +kernel

private theorem step11440 : checkRange pool (compiled 12) program 11440 1 = true := by
  decide +kernel

private theorem step11441 : checkRange pool (compiled 12) program 11441 1 = true := by
  decide +kernel

private theorem step11442 : checkRange pool (compiled 12) program 11442 1 = true := by
  decide +kernel

private theorem step11443 : checkRange pool (compiled 12) program 11443 14 = true := by
  decide +kernel

private theorem step11457 : checkRange pool (compiled 12) program 11457 2 = true := by
  decide +kernel

private theorem step11459 : checkRange pool (compiled 12) program 11459 1 = true := by
  decide +kernel

private theorem step11460 : checkRange pool (compiled 12) program 11460 5 = true := by
  decide +kernel

private theorem step11465 : checkRange pool (compiled 12) program 11465 1 = true := by
  decide +kernel

private theorem step11466 : checkRange pool (compiled 12) program 11466 1 = true := by
  decide +kernel

private theorem step11467 : checkRange pool (compiled 12) program 11467 8 = true := by
  decide +kernel

private theorem step11475 : checkRange pool (compiled 12) program 11475 5 = true := by
  decide +kernel

theorem valid10560 (i : ℕ) (lo : 10560 ≤ i) (hi : i < 11480) :
    valid pool (compiled 12) program i = true := by
  by_cases cut11415 : i < 11415
  · by_cases cut11184 : i < 11184
    · by_cases cut10848 : i < 10848
      · by_cases cut10704 : i < 10704
        · by_cases cut10608 : i < 10608
          · exact checkRange_at step10560 (by omega) (by omega)
          · by_cases cut10656 : i < 10656
            · exact checkRange_at step10608 (by omega) (by omega)
            · exact checkRange_at step10656 (by omega) (by omega)
        · by_cases cut10752 : i < 10752
          · exact checkRange_at step10704 (by omega) (by omega)
          · by_cases cut10800 : i < 10800
            · exact checkRange_at step10752 (by omega) (by omega)
            · exact checkRange_at step10800 (by omega) (by omega)
      · by_cases cut10992 : i < 10992
        · by_cases cut10896 : i < 10896
          · exact checkRange_at step10848 (by omega) (by omega)
          · by_cases cut10944 : i < 10944
            · exact checkRange_at step10896 (by omega) (by omega)
            · exact checkRange_at step10944 (by omega) (by omega)
        · by_cases cut11088 : i < 11088
          · by_cases cut11040 : i < 11040
            · exact checkRange_at step10992 (by omega) (by omega)
            · exact checkRange_at step11040 (by omega) (by omega)
          · by_cases cut11136 : i < 11136
            · exact checkRange_at step11088 (by omega) (by omega)
            · exact checkRange_at step11136 (by omega) (by omega)
    · by_cases cut11399 : i < 11399
      · by_cases cut11328 : i < 11328
        · by_cases cut11232 : i < 11232
          · exact checkRange_at step11184 (by omega) (by omega)
          · by_cases cut11280 : i < 11280
            · exact checkRange_at step11232 (by omega) (by omega)
            · exact checkRange_at step11280 (by omega) (by omega)
        · by_cases cut11397 : i < 11397
          · by_cases cut11376 : i < 11376
            · exact checkRange_at step11328 (by omega) (by omega)
            · exact checkRange_at step11376 (by omega) (by omega)
          · by_cases cut11398 : i < 11398
            · exact checkRange_at step11397 (by omega) (by omega)
            · exact checkRange_at step11398 (by omega) (by omega)
      · by_cases cut11402 : i < 11402
        · by_cases cut11400 : i < 11400
          · exact checkRange_at step11399 (by omega) (by omega)
          · by_cases cut11401 : i < 11401
            · exact checkRange_at step11400 (by omega) (by omega)
            · exact checkRange_at step11401 (by omega) (by omega)
        · by_cases cut11412 : i < 11412
          · by_cases cut11408 : i < 11408
            · exact checkRange_at step11402 (by omega) (by omega)
            · exact checkRange_at step11408 (by omega) (by omega)
          · by_cases cut11413 : i < 11413
            · exact checkRange_at step11412 (by omega) (by omega)
            · exact checkRange_at step11413 (by omega) (by omega)
  · by_cases cut11437 : i < 11437
    · by_cases cut11427 : i < 11427
      · by_cases cut11419 : i < 11419
        · by_cases cut11416 : i < 11416
          · exact checkRange_at step11415 (by omega) (by omega)
          · by_cases cut11417 : i < 11417
            · exact checkRange_at step11416 (by omega) (by omega)
            · exact checkRange_at step11417 (by omega) (by omega)
        · by_cases cut11425 : i < 11425
          · by_cases cut11420 : i < 11420
            · exact checkRange_at step11419 (by omega) (by omega)
            · exact checkRange_at step11420 (by omega) (by omega)
          · by_cases cut11426 : i < 11426
            · exact checkRange_at step11425 (by omega) (by omega)
            · exact checkRange_at step11426 (by omega) (by omega)
      · by_cases cut11430 : i < 11430
        · by_cases cut11428 : i < 11428
          · exact checkRange_at step11427 (by omega) (by omega)
          · by_cases cut11429 : i < 11429
            · exact checkRange_at step11428 (by omega) (by omega)
            · exact checkRange_at step11429 (by omega) (by omega)
        · by_cases cut11432 : i < 11432
          · by_cases cut11431 : i < 11431
            · exact checkRange_at step11430 (by omega) (by omega)
            · exact checkRange_at step11431 (by omega) (by omega)
          · by_cases cut11433 : i < 11433
            · exact checkRange_at step11432 (by omega) (by omega)
            · exact checkRange_at step11433 (by omega) (by omega)
    · by_cases cut11457 : i < 11457
      · by_cases cut11440 : i < 11440
        · by_cases cut11438 : i < 11438
          · exact checkRange_at step11437 (by omega) (by omega)
          · by_cases cut11439 : i < 11439
            · exact checkRange_at step11438 (by omega) (by omega)
            · exact checkRange_at step11439 (by omega) (by omega)
        · by_cases cut11442 : i < 11442
          · by_cases cut11441 : i < 11441
            · exact checkRange_at step11440 (by omega) (by omega)
            · exact checkRange_at step11441 (by omega) (by omega)
          · by_cases cut11443 : i < 11443
            · exact checkRange_at step11442 (by omega) (by omega)
            · exact checkRange_at step11443 (by omega) (by omega)
      · by_cases cut11465 : i < 11465
        · by_cases cut11459 : i < 11459
          · exact checkRange_at step11457 (by omega) (by omega)
          · by_cases cut11460 : i < 11460
            · exact checkRange_at step11459 (by omega) (by omega)
            · exact checkRange_at step11460 (by omega) (by omega)
        · by_cases cut11467 : i < 11467
          · by_cases cut11466 : i < 11466
            · exact checkRange_at step11465 (by omega) (by omega)
            · exact checkRange_at step11466 (by omega) (by omega)
          · by_cases cut11475 : i < 11475
            · exact checkRange_at step11467 (by omega) (by omega)
            · exact checkRange_at step11475 (by omega) (by omega)

end FreezeTag.Disk.Boundary.Certified.N12
