import FreezeTag.Boundary.Certificate
import FreezeTag.Boundary.Certified.N12.Program

namespace FreezeTag.Disk.Boundary.Certified.N12
open FreezeTag.Disk.Boundary.Certificate

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

private theorem step11480 : checkRange pool (compiled 12) program 11480 1 = true := by
  decide +kernel

private theorem step11481 : checkRange pool (compiled 12) program 11481 1 = true := by
  decide +kernel

private theorem step11482 : checkRange pool (compiled 12) program 11482 3 = true := by
  decide +kernel

private theorem step11485 : checkRange pool (compiled 12) program 11485 5 = true := by
  decide +kernel

private theorem step11490 : checkRange pool (compiled 12) program 11490 1 = true := by
  decide +kernel

private theorem step11491 : checkRange pool (compiled 12) program 11491 8 = true := by
  decide +kernel

private theorem step11499 : checkRange pool (compiled 12) program 11499 1 = true := by
  decide +kernel

private theorem step11500 : checkRange pool (compiled 12) program 11500 1 = true := by
  decide +kernel

private theorem step11501 : checkRange pool (compiled 12) program 11501 1 = true := by
  decide +kernel

private theorem step11502 : checkRange pool (compiled 12) program 11502 1 = true := by
  decide +kernel

private theorem step11503 : checkRange pool (compiled 12) program 11503 1 = true := by
  decide +kernel

private theorem step11504 : checkRange pool (compiled 12) program 11504 1 = true := by
  decide +kernel

private theorem step11505 : checkRange pool (compiled 12) program 11505 3 = true := by
  decide +kernel

private theorem step11508 : checkRange pool (compiled 12) program 11508 2 = true := by
  decide +kernel

private theorem step11510 : checkRange pool (compiled 12) program 11510 1 = true := by
  decide +kernel

private theorem step11511 : checkRange pool (compiled 12) program 11511 1 = true := by
  decide +kernel

private theorem step11512 : checkRange pool (compiled 12) program 11512 1 = true := by
  decide +kernel

private theorem step11513 : checkRange pool (compiled 12) program 11513 1 = true := by
  decide +kernel

private theorem step11514 : checkRange pool (compiled 12) program 11514 1 = true := by
  decide +kernel

private theorem step11515 : checkRange pool (compiled 12) program 11515 1 = true := by
  decide +kernel

private theorem step11516 : checkRange pool (compiled 12) program 11516 1 = true := by
  decide +kernel

private theorem step11517 : checkRange pool (compiled 12) program 11517 2 = true := by
  decide +kernel

private theorem step11519 : checkRange pool (compiled 12) program 11519 1 = true := by
  decide +kernel

private theorem step11520 : checkRange pool (compiled 12) program 11520 4 = true := by
  decide +kernel

private theorem step11524 : checkRange pool (compiled 12) program 11524 1 = true := by
  decide +kernel

private theorem step11525 : checkRange pool (compiled 12) program 11525 1 = true := by
  decide +kernel

private theorem step11526 : checkRange pool (compiled 12) program 11526 1 = true := by
  decide +kernel

private theorem step11527 : checkRange pool (compiled 12) program 11527 1 = true := by
  decide +kernel

private theorem step11528 : checkRange pool (compiled 12) program 11528 1 = true := by
  decide +kernel

private theorem step11529 : checkRange pool (compiled 12) program 11529 3 = true := by
  decide +kernel

private theorem step11532 : checkRange pool (compiled 12) program 11532 1 = true := by
  decide +kernel

private theorem step11533 : checkRange pool (compiled 12) program 11533 1 = true := by
  decide +kernel

private theorem step11534 : checkRange pool (compiled 12) program 11534 2 = true := by
  decide +kernel

private theorem step11536 : checkRange pool (compiled 12) program 11536 1 = true := by
  decide +kernel

private theorem step11537 : checkRange pool (compiled 12) program 11537 1 = true := by
  decide +kernel

private theorem step11538 : checkRange pool (compiled 12) program 11538 1 = true := by
  decide +kernel

private theorem step11539 : checkRange pool (compiled 12) program 11539 1 = true := by
  decide +kernel

private theorem step11540 : checkRange pool (compiled 12) program 11540 1 = true := by
  decide +kernel

private theorem step11541 : checkRange pool (compiled 12) program 11541 1 = true := by
  decide +kernel

private theorem step11542 : checkRange pool (compiled 12) program 11542 9 = true := by
  decide +kernel

private theorem step11551 : checkRange pool (compiled 12) program 11551 1 = true := by
  decide +kernel

private theorem step11552 : checkRange pool (compiled 12) program 11552 1 = true := by
  decide +kernel

private theorem step11553 : checkRange pool (compiled 12) program 11553 1 = true := by
  decide +kernel

private theorem step11554 : checkRange pool (compiled 12) program 11554 2 = true := by
  decide +kernel

private theorem step11556 : checkRange pool (compiled 12) program 11556 2 = true := by
  decide +kernel

private theorem step11558 : checkRange pool (compiled 12) program 11558 1 = true := by
  decide +kernel

private theorem step11559 : checkRange pool (compiled 12) program 11559 1 = true := by
  decide +kernel

private theorem step11560 : checkRange pool (compiled 12) program 11560 1 = true := by
  decide +kernel

private theorem step11561 : checkRange pool (compiled 12) program 11561 1 = true := by
  decide +kernel

private theorem step11562 : checkRange pool (compiled 12) program 11562 1 = true := by
  decide +kernel

private theorem step11563 : checkRange pool (compiled 12) program 11563 2 = true := by
  decide +kernel

private theorem step11565 : checkRange pool (compiled 12) program 11565 1 = true := by
  decide +kernel

private theorem step11566 : checkRange pool (compiled 12) program 11566 3 = true := by
  decide +kernel

private theorem step11569 : checkRange pool (compiled 12) program 11569 1 = true := by
  decide +kernel

private theorem step11570 : checkRange pool (compiled 12) program 11570 1 = true := by
  decide +kernel

theorem valid11480 (i : ℕ) (lo : 11480 ≤ i) (hi : i < 11571) :
    valid pool (compiled 12) program i = true := by
  by_cases cut11527 : i < 11527
  · by_cases cut11508 : i < 11508
    · by_cases cut11499 : i < 11499
      · by_cases cut11485 : i < 11485
        · by_cases cut11481 : i < 11481
          · exact checkRange_at step11480 (by omega) (by omega)
          · by_cases cut11482 : i < 11482
            · exact checkRange_at step11481 (by omega) (by omega)
            · exact checkRange_at step11482 (by omega) (by omega)
        · by_cases cut11490 : i < 11490
          · exact checkRange_at step11485 (by omega) (by omega)
          · by_cases cut11491 : i < 11491
            · exact checkRange_at step11490 (by omega) (by omega)
            · exact checkRange_at step11491 (by omega) (by omega)
      · by_cases cut11502 : i < 11502
        · by_cases cut11500 : i < 11500
          · exact checkRange_at step11499 (by omega) (by omega)
          · by_cases cut11501 : i < 11501
            · exact checkRange_at step11500 (by omega) (by omega)
            · exact checkRange_at step11501 (by omega) (by omega)
        · by_cases cut11504 : i < 11504
          · by_cases cut11503 : i < 11503
            · exact checkRange_at step11502 (by omega) (by omega)
            · exact checkRange_at step11503 (by omega) (by omega)
          · by_cases cut11505 : i < 11505
            · exact checkRange_at step11504 (by omega) (by omega)
            · exact checkRange_at step11505 (by omega) (by omega)
    · by_cases cut11516 : i < 11516
      · by_cases cut11512 : i < 11512
        · by_cases cut11510 : i < 11510
          · exact checkRange_at step11508 (by omega) (by omega)
          · by_cases cut11511 : i < 11511
            · exact checkRange_at step11510 (by omega) (by omega)
            · exact checkRange_at step11511 (by omega) (by omega)
        · by_cases cut11514 : i < 11514
          · by_cases cut11513 : i < 11513
            · exact checkRange_at step11512 (by omega) (by omega)
            · exact checkRange_at step11513 (by omega) (by omega)
          · by_cases cut11515 : i < 11515
            · exact checkRange_at step11514 (by omega) (by omega)
            · exact checkRange_at step11515 (by omega) (by omega)
      · by_cases cut11520 : i < 11520
        · by_cases cut11517 : i < 11517
          · exact checkRange_at step11516 (by omega) (by omega)
          · by_cases cut11519 : i < 11519
            · exact checkRange_at step11517 (by omega) (by omega)
            · exact checkRange_at step11519 (by omega) (by omega)
        · by_cases cut11525 : i < 11525
          · by_cases cut11524 : i < 11524
            · exact checkRange_at step11520 (by omega) (by omega)
            · exact checkRange_at step11524 (by omega) (by omega)
          · by_cases cut11526 : i < 11526
            · exact checkRange_at step11525 (by omega) (by omega)
            · exact checkRange_at step11526 (by omega) (by omega)
  · by_cases cut11552 : i < 11552
    · by_cases cut11537 : i < 11537
      · by_cases cut11532 : i < 11532
        · by_cases cut11528 : i < 11528
          · exact checkRange_at step11527 (by omega) (by omega)
          · by_cases cut11529 : i < 11529
            · exact checkRange_at step11528 (by omega) (by omega)
            · exact checkRange_at step11529 (by omega) (by omega)
        · by_cases cut11534 : i < 11534
          · by_cases cut11533 : i < 11533
            · exact checkRange_at step11532 (by omega) (by omega)
            · exact checkRange_at step11533 (by omega) (by omega)
          · by_cases cut11536 : i < 11536
            · exact checkRange_at step11534 (by omega) (by omega)
            · exact checkRange_at step11536 (by omega) (by omega)
      · by_cases cut11540 : i < 11540
        · by_cases cut11538 : i < 11538
          · exact checkRange_at step11537 (by omega) (by omega)
          · by_cases cut11539 : i < 11539
            · exact checkRange_at step11538 (by omega) (by omega)
            · exact checkRange_at step11539 (by omega) (by omega)
        · by_cases cut11542 : i < 11542
          · by_cases cut11541 : i < 11541
            · exact checkRange_at step11540 (by omega) (by omega)
            · exact checkRange_at step11541 (by omega) (by omega)
          · by_cases cut11551 : i < 11551
            · exact checkRange_at step11542 (by omega) (by omega)
            · exact checkRange_at step11551 (by omega) (by omega)
    · by_cases cut11561 : i < 11561
      · by_cases cut11556 : i < 11556
        · by_cases cut11553 : i < 11553
          · exact checkRange_at step11552 (by omega) (by omega)
          · by_cases cut11554 : i < 11554
            · exact checkRange_at step11553 (by omega) (by omega)
            · exact checkRange_at step11554 (by omega) (by omega)
        · by_cases cut11559 : i < 11559
          · by_cases cut11558 : i < 11558
            · exact checkRange_at step11556 (by omega) (by omega)
            · exact checkRange_at step11558 (by omega) (by omega)
          · by_cases cut11560 : i < 11560
            · exact checkRange_at step11559 (by omega) (by omega)
            · exact checkRange_at step11560 (by omega) (by omega)
      · by_cases cut11565 : i < 11565
        · by_cases cut11562 : i < 11562
          · exact checkRange_at step11561 (by omega) (by omega)
          · by_cases cut11563 : i < 11563
            · exact checkRange_at step11562 (by omega) (by omega)
            · exact checkRange_at step11563 (by omega) (by omega)
        · by_cases cut11569 : i < 11569
          · by_cases cut11566 : i < 11566
            · exact checkRange_at step11565 (by omega) (by omega)
            · exact checkRange_at step11566 (by omega) (by omega)
          · by_cases cut11570 : i < 11570
            · exact checkRange_at step11569 (by omega) (by omega)
            · exact checkRange_at step11570 (by omega) (by omega)

end FreezeTag.Disk.Boundary.Certified.N12
