import FreezeTag.Boundary.Certificate
import FreezeTag.Boundary.Certified.N12.Program

namespace FreezeTag.Disk.Boundary.Certified.N12
open FreezeTag.Disk.Boundary.Certificate

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

private theorem step11571 : checkRange pool (compiled 12) program 11571 1 = true := by
  decide +kernel

private theorem step11572 : checkRange pool (compiled 12) program 11572 2 = true := by
  decide +kernel

private theorem step11574 : checkRange pool (compiled 12) program 11574 3 = true := by
  decide +kernel

private theorem step11577 : checkRange pool (compiled 12) program 11577 3 = true := by
  decide +kernel

private theorem step11580 : checkRange pool (compiled 12) program 11580 1 = true := by
  decide +kernel

private theorem step11581 : checkRange pool (compiled 12) program 11581 1 = true := by
  decide +kernel

private theorem step11582 : checkRange pool (compiled 12) program 11582 1 = true := by
  decide +kernel

private theorem step11583 : checkRange pool (compiled 12) program 11583 1 = true := by
  decide +kernel

private theorem step11584 : checkRange pool (compiled 12) program 11584 1 = true := by
  decide +kernel

private theorem step11585 : checkRange pool (compiled 12) program 11585 2 = true := by
  decide +kernel

private theorem step11587 : checkRange pool (compiled 12) program 11587 1 = true := by
  decide +kernel

private theorem step11588 : checkRange pool (compiled 12) program 11588 2 = true := by
  decide +kernel

private theorem step11590 : checkRange pool (compiled 12) program 11590 2 = true := by
  decide +kernel

private theorem step11592 : checkRange pool (compiled 12) program 11592 1 = true := by
  decide +kernel

private theorem step11593 : checkRange pool (compiled 12) program 11593 1 = true := by
  decide +kernel

private theorem step11594 : checkRange pool (compiled 12) program 11594 1 = true := by
  decide +kernel

private theorem step11595 : checkRange pool (compiled 12) program 11595 1 = true := by
  decide +kernel

private theorem step11596 : checkRange pool (compiled 12) program 11596 1 = true := by
  decide +kernel

private theorem step11597 : checkRange pool (compiled 12) program 11597 1 = true := by
  decide +kernel

private theorem step11598 : checkRange pool (compiled 12) program 11598 1 = true := by
  decide +kernel

private theorem step11599 : checkRange pool (compiled 12) program 11599 1 = true := by
  decide +kernel

private theorem step11600 : checkRange pool (compiled 12) program 11600 1 = true := by
  decide +kernel

private theorem step11601 : checkRange pool (compiled 12) program 11601 1 = true := by
  decide +kernel

private theorem step11602 : checkRange pool (compiled 12) program 11602 1 = true := by
  decide +kernel

private theorem step11603 : checkRange pool (compiled 12) program 11603 1 = true := by
  decide +kernel

private theorem step11604 : checkRange pool (compiled 12) program 11604 1 = true := by
  decide +kernel

private theorem step11605 : checkRange pool (compiled 12) program 11605 1 = true := by
  decide +kernel

private theorem step11606 : checkRange pool (compiled 12) program 11606 1 = true := by
  decide +kernel

private theorem step11607 : checkRange pool (compiled 12) program 11607 2 = true := by
  decide +kernel

private theorem step11609 : checkRange pool (compiled 12) program 11609 1 = true := by
  decide +kernel

private theorem step11610 : checkRange pool (compiled 12) program 11610 1 = true := by
  decide +kernel

private theorem step11611 : checkRange pool (compiled 12) program 11611 1 = true := by
  decide +kernel

private theorem step11612 : checkRange pool (compiled 12) program 11612 1 = true := by
  decide +kernel

private theorem step11613 : checkRange pool (compiled 12) program 11613 1 = true := by
  decide +kernel

private theorem step11614 : checkRange pool (compiled 12) program 11614 1 = true := by
  decide +kernel

private theorem step11615 : checkRange pool (compiled 12) program 11615 1 = true := by
  decide +kernel

private theorem step11616 : checkRange pool (compiled 12) program 11616 1 = true := by
  decide +kernel

private theorem step11617 : checkRange pool (compiled 12) program 11617 1 = true := by
  decide +kernel

private theorem step11618 : checkRange pool (compiled 12) program 11618 1 = true := by
  decide +kernel

private theorem step11619 : checkRange pool (compiled 12) program 11619 2 = true := by
  decide +kernel

private theorem step11621 : checkRange pool (compiled 12) program 11621 1 = true := by
  decide +kernel

private theorem step11622 : checkRange pool (compiled 12) program 11622 1 = true := by
  decide +kernel

private theorem step11623 : checkRange pool (compiled 12) program 11623 1 = true := by
  decide +kernel

private theorem step11624 : checkRange pool (compiled 12) program 11624 1 = true := by
  decide +kernel

private theorem step11625 : checkRange pool (compiled 12) program 11625 2 = true := by
  decide +kernel

private theorem step11627 : checkRange pool (compiled 12) program 11627 1 = true := by
  decide +kernel

private theorem step11628 : checkRange pool (compiled 12) program 11628 1 = true := by
  decide +kernel

private theorem step11629 : checkRange pool (compiled 12) program 11629 1 = true := by
  decide +kernel

private theorem step11630 : checkRange pool (compiled 12) program 11630 1 = true := by
  decide +kernel

private theorem step11631 : checkRange pool (compiled 12) program 11631 2 = true := by
  decide +kernel

private theorem step11633 : checkRange pool (compiled 12) program 11633 1 = true := by
  decide +kernel

private theorem step11634 : checkRange pool (compiled 12) program 11634 1 = true := by
  decide +kernel

private theorem step11635 : checkRange pool (compiled 12) program 11635 1 = true := by
  decide +kernel

private theorem step11636 : checkRange pool (compiled 12) program 11636 2 = true := by
  decide +kernel

private theorem step11638 : checkRange pool (compiled 12) program 11638 1 = true := by
  decide +kernel

theorem valid11571 (i : ℕ) (lo : 11571 ≤ i) (hi : i < 11639) :
    valid pool (compiled 12) program i = true := by
  by_cases cut11606 : i < 11606
  · by_cases cut11592 : i < 11592
    · by_cases cut11582 : i < 11582
      · by_cases cut11577 : i < 11577
        · by_cases cut11572 : i < 11572
          · exact checkRange_at step11571 (by omega) (by omega)
          · by_cases cut11574 : i < 11574
            · exact checkRange_at step11572 (by omega) (by omega)
            · exact checkRange_at step11574 (by omega) (by omega)
        · by_cases cut11580 : i < 11580
          · exact checkRange_at step11577 (by omega) (by omega)
          · by_cases cut11581 : i < 11581
            · exact checkRange_at step11580 (by omega) (by omega)
            · exact checkRange_at step11581 (by omega) (by omega)
      · by_cases cut11585 : i < 11585
        · by_cases cut11583 : i < 11583
          · exact checkRange_at step11582 (by omega) (by omega)
          · by_cases cut11584 : i < 11584
            · exact checkRange_at step11583 (by omega) (by omega)
            · exact checkRange_at step11584 (by omega) (by omega)
        · by_cases cut11588 : i < 11588
          · by_cases cut11587 : i < 11587
            · exact checkRange_at step11585 (by omega) (by omega)
            · exact checkRange_at step11587 (by omega) (by omega)
          · by_cases cut11590 : i < 11590
            · exact checkRange_at step11588 (by omega) (by omega)
            · exact checkRange_at step11590 (by omega) (by omega)
    · by_cases cut11599 : i < 11599
      · by_cases cut11595 : i < 11595
        · by_cases cut11593 : i < 11593
          · exact checkRange_at step11592 (by omega) (by omega)
          · by_cases cut11594 : i < 11594
            · exact checkRange_at step11593 (by omega) (by omega)
            · exact checkRange_at step11594 (by omega) (by omega)
        · by_cases cut11597 : i < 11597
          · by_cases cut11596 : i < 11596
            · exact checkRange_at step11595 (by omega) (by omega)
            · exact checkRange_at step11596 (by omega) (by omega)
          · by_cases cut11598 : i < 11598
            · exact checkRange_at step11597 (by omega) (by omega)
            · exact checkRange_at step11598 (by omega) (by omega)
      · by_cases cut11602 : i < 11602
        · by_cases cut11600 : i < 11600
          · exact checkRange_at step11599 (by omega) (by omega)
          · by_cases cut11601 : i < 11601
            · exact checkRange_at step11600 (by omega) (by omega)
            · exact checkRange_at step11601 (by omega) (by omega)
        · by_cases cut11604 : i < 11604
          · by_cases cut11603 : i < 11603
            · exact checkRange_at step11602 (by omega) (by omega)
            · exact checkRange_at step11603 (by omega) (by omega)
          · by_cases cut11605 : i < 11605
            · exact checkRange_at step11604 (by omega) (by omega)
            · exact checkRange_at step11605 (by omega) (by omega)
  · by_cases cut11622 : i < 11622
    · by_cases cut11614 : i < 11614
      · by_cases cut11610 : i < 11610
        · by_cases cut11607 : i < 11607
          · exact checkRange_at step11606 (by omega) (by omega)
          · by_cases cut11609 : i < 11609
            · exact checkRange_at step11607 (by omega) (by omega)
            · exact checkRange_at step11609 (by omega) (by omega)
        · by_cases cut11612 : i < 11612
          · by_cases cut11611 : i < 11611
            · exact checkRange_at step11610 (by omega) (by omega)
            · exact checkRange_at step11611 (by omega) (by omega)
          · by_cases cut11613 : i < 11613
            · exact checkRange_at step11612 (by omega) (by omega)
            · exact checkRange_at step11613 (by omega) (by omega)
      · by_cases cut11617 : i < 11617
        · by_cases cut11615 : i < 11615
          · exact checkRange_at step11614 (by omega) (by omega)
          · by_cases cut11616 : i < 11616
            · exact checkRange_at step11615 (by omega) (by omega)
            · exact checkRange_at step11616 (by omega) (by omega)
        · by_cases cut11619 : i < 11619
          · by_cases cut11618 : i < 11618
            · exact checkRange_at step11617 (by omega) (by omega)
            · exact checkRange_at step11618 (by omega) (by omega)
          · by_cases cut11621 : i < 11621
            · exact checkRange_at step11619 (by omega) (by omega)
            · exact checkRange_at step11621 (by omega) (by omega)
    · by_cases cut11630 : i < 11630
      · by_cases cut11625 : i < 11625
        · by_cases cut11623 : i < 11623
          · exact checkRange_at step11622 (by omega) (by omega)
          · by_cases cut11624 : i < 11624
            · exact checkRange_at step11623 (by omega) (by omega)
            · exact checkRange_at step11624 (by omega) (by omega)
        · by_cases cut11628 : i < 11628
          · by_cases cut11627 : i < 11627
            · exact checkRange_at step11625 (by omega) (by omega)
            · exact checkRange_at step11627 (by omega) (by omega)
          · by_cases cut11629 : i < 11629
            · exact checkRange_at step11628 (by omega) (by omega)
            · exact checkRange_at step11629 (by omega) (by omega)
      · by_cases cut11634 : i < 11634
        · by_cases cut11631 : i < 11631
          · exact checkRange_at step11630 (by omega) (by omega)
          · by_cases cut11633 : i < 11633
            · exact checkRange_at step11631 (by omega) (by omega)
            · exact checkRange_at step11633 (by omega) (by omega)
        · by_cases cut11636 : i < 11636
          · by_cases cut11635 : i < 11635
            · exact checkRange_at step11634 (by omega) (by omega)
            · exact checkRange_at step11635 (by omega) (by omega)
          · by_cases cut11638 : i < 11638
            · exact checkRange_at step11636 (by omega) (by omega)
            · exact checkRange_at step11638 (by omega) (by omega)

end FreezeTag.Disk.Boundary.Certified.N12
