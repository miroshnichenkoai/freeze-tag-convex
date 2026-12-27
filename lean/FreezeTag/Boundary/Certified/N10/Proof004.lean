import FreezeTag.Boundary.Certificate
import FreezeTag.Boundary.Certified.N10.Program

namespace FreezeTag.Disk.Boundary.Certified.N10
open FreezeTag.Disk.Boundary.Certificate

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

private theorem step6186 : checkRange pool (compiled 10) program 6186 48 = true := by
  decide +kernel

private theorem step6234 : checkRange pool (compiled 10) program 6234 48 = true := by
  decide +kernel

private theorem step6282 : checkRange pool (compiled 10) program 6282 48 = true := by
  decide +kernel

private theorem step6330 : checkRange pool (compiled 10) program 6330 48 = true := by
  decide +kernel

private theorem step6378 : checkRange pool (compiled 10) program 6378 48 = true := by
  decide +kernel

private theorem step6426 : checkRange pool (compiled 10) program 6426 48 = true := by
  decide +kernel

private theorem step6474 : checkRange pool (compiled 10) program 6474 25 = true := by
  decide +kernel

private theorem step6499 : checkRange pool (compiled 10) program 6499 2 = true := by
  decide +kernel

private theorem step6501 : checkRange pool (compiled 10) program 6501 1 = true := by
  decide +kernel

private theorem step6502 : checkRange pool (compiled 10) program 6502 2 = true := by
  decide +kernel

private theorem step6504 : checkRange pool (compiled 10) program 6504 1 = true := by
  decide +kernel

private theorem step6505 : checkRange pool (compiled 10) program 6505 1 = true := by
  decide +kernel

private theorem step6506 : checkRange pool (compiled 10) program 6506 1 = true := by
  decide +kernel

private theorem step6507 : checkRange pool (compiled 10) program 6507 1 = true := by
  decide +kernel

private theorem step6508 : checkRange pool (compiled 10) program 6508 1 = true := by
  decide +kernel

private theorem step6509 : checkRange pool (compiled 10) program 6509 1 = true := by
  decide +kernel

private theorem step6510 : checkRange pool (compiled 10) program 6510 1 = true := by
  decide +kernel

private theorem step6511 : checkRange pool (compiled 10) program 6511 1 = true := by
  decide +kernel

private theorem step6512 : checkRange pool (compiled 10) program 6512 1 = true := by
  decide +kernel

private theorem step6513 : checkRange pool (compiled 10) program 6513 1 = true := by
  decide +kernel

private theorem step6514 : checkRange pool (compiled 10) program 6514 2 = true := by
  decide +kernel

private theorem step6516 : checkRange pool (compiled 10) program 6516 1 = true := by
  decide +kernel

private theorem step6517 : checkRange pool (compiled 10) program 6517 1 = true := by
  decide +kernel

private theorem step6518 : checkRange pool (compiled 10) program 6518 1 = true := by
  decide +kernel

private theorem step6519 : checkRange pool (compiled 10) program 6519 5 = true := by
  decide +kernel

private theorem step6524 : checkRange pool (compiled 10) program 6524 1 = true := by
  decide +kernel

private theorem step6525 : checkRange pool (compiled 10) program 6525 1 = true := by
  decide +kernel

private theorem step6526 : checkRange pool (compiled 10) program 6526 1 = true := by
  decide +kernel

private theorem step6527 : checkRange pool (compiled 10) program 6527 1 = true := by
  decide +kernel

private theorem step6528 : checkRange pool (compiled 10) program 6528 1 = true := by
  decide +kernel

private theorem step6529 : checkRange pool (compiled 10) program 6529 2 = true := by
  decide +kernel

private theorem step6531 : checkRange pool (compiled 10) program 6531 1 = true := by
  decide +kernel

private theorem step6532 : checkRange pool (compiled 10) program 6532 3 = true := by
  decide +kernel

private theorem step6535 : checkRange pool (compiled 10) program 6535 1 = true := by
  decide +kernel

private theorem step6536 : checkRange pool (compiled 10) program 6536 1 = true := by
  decide +kernel

private theorem step6537 : checkRange pool (compiled 10) program 6537 1 = true := by
  decide +kernel

private theorem step6538 : checkRange pool (compiled 10) program 6538 1 = true := by
  decide +kernel

private theorem step6539 : checkRange pool (compiled 10) program 6539 2 = true := by
  decide +kernel

private theorem step6541 : checkRange pool (compiled 10) program 6541 1 = true := by
  decide +kernel

private theorem step6542 : checkRange pool (compiled 10) program 6542 2 = true := by
  decide +kernel

private theorem step6544 : checkRange pool (compiled 10) program 6544 1 = true := by
  decide +kernel

private theorem step6545 : checkRange pool (compiled 10) program 6545 1 = true := by
  decide +kernel

private theorem step6546 : checkRange pool (compiled 10) program 6546 2 = true := by
  decide +kernel

private theorem step6548 : checkRange pool (compiled 10) program 6548 1 = true := by
  decide +kernel

private theorem step6549 : checkRange pool (compiled 10) program 6549 1 = true := by
  decide +kernel

private theorem step6550 : checkRange pool (compiled 10) program 6550 1 = true := by
  decide +kernel

private theorem step6551 : checkRange pool (compiled 10) program 6551 1 = true := by
  decide +kernel

private theorem step6552 : checkRange pool (compiled 10) program 6552 3 = true := by
  decide +kernel

private theorem step6555 : checkRange pool (compiled 10) program 6555 2 = true := by
  decide +kernel

private theorem step6557 : checkRange pool (compiled 10) program 6557 3 = true := by
  decide +kernel

private theorem step6560 : checkRange pool (compiled 10) program 6560 2 = true := by
  decide +kernel

private theorem step6562 : checkRange pool (compiled 10) program 6562 12 = true := by
  decide +kernel

private theorem step6574 : checkRange pool (compiled 10) program 6574 3 = true := by
  decide +kernel

private theorem step6577 : checkRange pool (compiled 10) program 6577 1 = true := by
  decide +kernel

private theorem step6578 : checkRange pool (compiled 10) program 6578 1 = true := by
  decide +kernel

theorem valid6186 (i : ℕ) (lo : 6186 ≤ i) (hi : i < 6579) :
    valid pool (compiled 10) program i = true := by
  by_cases cut6526 : i < 6526
  · by_cases cut6507 : i < 6507
    · by_cases cut6474 : i < 6474
      · by_cases cut6330 : i < 6330
        · by_cases cut6234 : i < 6234
          · exact checkRange_at step6186 (by omega) (by omega)
          · by_cases cut6282 : i < 6282
            · exact checkRange_at step6234 (by omega) (by omega)
            · exact checkRange_at step6282 (by omega) (by omega)
        · by_cases cut6378 : i < 6378
          · exact checkRange_at step6330 (by omega) (by omega)
          · by_cases cut6426 : i < 6426
            · exact checkRange_at step6378 (by omega) (by omega)
            · exact checkRange_at step6426 (by omega) (by omega)
      · by_cases cut6502 : i < 6502
        · by_cases cut6499 : i < 6499
          · exact checkRange_at step6474 (by omega) (by omega)
          · by_cases cut6501 : i < 6501
            · exact checkRange_at step6499 (by omega) (by omega)
            · exact checkRange_at step6501 (by omega) (by omega)
        · by_cases cut6505 : i < 6505
          · by_cases cut6504 : i < 6504
            · exact checkRange_at step6502 (by omega) (by omega)
            · exact checkRange_at step6504 (by omega) (by omega)
          · by_cases cut6506 : i < 6506
            · exact checkRange_at step6505 (by omega) (by omega)
            · exact checkRange_at step6506 (by omega) (by omega)
    · by_cases cut6514 : i < 6514
      · by_cases cut6510 : i < 6510
        · by_cases cut6508 : i < 6508
          · exact checkRange_at step6507 (by omega) (by omega)
          · by_cases cut6509 : i < 6509
            · exact checkRange_at step6508 (by omega) (by omega)
            · exact checkRange_at step6509 (by omega) (by omega)
        · by_cases cut6512 : i < 6512
          · by_cases cut6511 : i < 6511
            · exact checkRange_at step6510 (by omega) (by omega)
            · exact checkRange_at step6511 (by omega) (by omega)
          · by_cases cut6513 : i < 6513
            · exact checkRange_at step6512 (by omega) (by omega)
            · exact checkRange_at step6513 (by omega) (by omega)
      · by_cases cut6518 : i < 6518
        · by_cases cut6516 : i < 6516
          · exact checkRange_at step6514 (by omega) (by omega)
          · by_cases cut6517 : i < 6517
            · exact checkRange_at step6516 (by omega) (by omega)
            · exact checkRange_at step6517 (by omega) (by omega)
        · by_cases cut6524 : i < 6524
          · by_cases cut6519 : i < 6519
            · exact checkRange_at step6518 (by omega) (by omega)
            · exact checkRange_at step6519 (by omega) (by omega)
          · by_cases cut6525 : i < 6525
            · exact checkRange_at step6524 (by omega) (by omega)
            · exact checkRange_at step6525 (by omega) (by omega)
  · by_cases cut6545 : i < 6545
    · by_cases cut6536 : i < 6536
      · by_cases cut6529 : i < 6529
        · by_cases cut6527 : i < 6527
          · exact checkRange_at step6526 (by omega) (by omega)
          · by_cases cut6528 : i < 6528
            · exact checkRange_at step6527 (by omega) (by omega)
            · exact checkRange_at step6528 (by omega) (by omega)
        · by_cases cut6532 : i < 6532
          · by_cases cut6531 : i < 6531
            · exact checkRange_at step6529 (by omega) (by omega)
            · exact checkRange_at step6531 (by omega) (by omega)
          · by_cases cut6535 : i < 6535
            · exact checkRange_at step6532 (by omega) (by omega)
            · exact checkRange_at step6535 (by omega) (by omega)
      · by_cases cut6539 : i < 6539
        · by_cases cut6537 : i < 6537
          · exact checkRange_at step6536 (by omega) (by omega)
          · by_cases cut6538 : i < 6538
            · exact checkRange_at step6537 (by omega) (by omega)
            · exact checkRange_at step6538 (by omega) (by omega)
        · by_cases cut6542 : i < 6542
          · by_cases cut6541 : i < 6541
            · exact checkRange_at step6539 (by omega) (by omega)
            · exact checkRange_at step6541 (by omega) (by omega)
          · by_cases cut6544 : i < 6544
            · exact checkRange_at step6542 (by omega) (by omega)
            · exact checkRange_at step6544 (by omega) (by omega)
    · by_cases cut6555 : i < 6555
      · by_cases cut6549 : i < 6549
        · by_cases cut6546 : i < 6546
          · exact checkRange_at step6545 (by omega) (by omega)
          · by_cases cut6548 : i < 6548
            · exact checkRange_at step6546 (by omega) (by omega)
            · exact checkRange_at step6548 (by omega) (by omega)
        · by_cases cut6551 : i < 6551
          · by_cases cut6550 : i < 6550
            · exact checkRange_at step6549 (by omega) (by omega)
            · exact checkRange_at step6550 (by omega) (by omega)
          · by_cases cut6552 : i < 6552
            · exact checkRange_at step6551 (by omega) (by omega)
            · exact checkRange_at step6552 (by omega) (by omega)
      · by_cases cut6562 : i < 6562
        · by_cases cut6557 : i < 6557
          · exact checkRange_at step6555 (by omega) (by omega)
          · by_cases cut6560 : i < 6560
            · exact checkRange_at step6557 (by omega) (by omega)
            · exact checkRange_at step6560 (by omega) (by omega)
        · by_cases cut6577 : i < 6577
          · by_cases cut6574 : i < 6574
            · exact checkRange_at step6562 (by omega) (by omega)
            · exact checkRange_at step6574 (by omega) (by omega)
          · by_cases cut6578 : i < 6578
            · exact checkRange_at step6577 (by omega) (by omega)
            · exact checkRange_at step6578 (by omega) (by omega)

end FreezeTag.Disk.Boundary.Certified.N10
