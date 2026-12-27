import FreezeTag.Boundary.Certificate
import FreezeTag.Boundary.Certified.N10.Program

namespace FreezeTag.Disk.Boundary.Certified.N10
open FreezeTag.Disk.Boundary.Certificate

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

private theorem step6579 : checkRange pool (compiled 10) program 6579 1 = true := by
  decide +kernel

private theorem step6580 : checkRange pool (compiled 10) program 6580 6 = true := by
  decide +kernel

private theorem step6586 : checkRange pool (compiled 10) program 6586 9 = true := by
  decide +kernel

private theorem step6595 : checkRange pool (compiled 10) program 6595 1 = true := by
  decide +kernel

private theorem step6596 : checkRange pool (compiled 10) program 6596 2 = true := by
  decide +kernel

private theorem step6598 : checkRange pool (compiled 10) program 6598 1 = true := by
  decide +kernel

private theorem step6599 : checkRange pool (compiled 10) program 6599 1 = true := by
  decide +kernel

private theorem step6600 : checkRange pool (compiled 10) program 6600 1 = true := by
  decide +kernel

private theorem step6601 : checkRange pool (compiled 10) program 6601 1 = true := by
  decide +kernel

private theorem step6602 : checkRange pool (compiled 10) program 6602 1 = true := by
  decide +kernel

private theorem step6603 : checkRange pool (compiled 10) program 6603 5 = true := by
  decide +kernel

private theorem step6608 : checkRange pool (compiled 10) program 6608 1 = true := by
  decide +kernel

private theorem step6609 : checkRange pool (compiled 10) program 6609 2 = true := by
  decide +kernel

private theorem step6611 : checkRange pool (compiled 10) program 6611 1 = true := by
  decide +kernel

private theorem step6612 : checkRange pool (compiled 10) program 6612 1 = true := by
  decide +kernel

private theorem step6613 : checkRange pool (compiled 10) program 6613 1 = true := by
  decide +kernel

private theorem step6614 : checkRange pool (compiled 10) program 6614 1 = true := by
  decide +kernel

private theorem step6615 : checkRange pool (compiled 10) program 6615 2 = true := by
  decide +kernel

private theorem step6617 : checkRange pool (compiled 10) program 6617 1 = true := by
  decide +kernel

private theorem step6618 : checkRange pool (compiled 10) program 6618 1 = true := by
  decide +kernel

private theorem step6619 : checkRange pool (compiled 10) program 6619 1 = true := by
  decide +kernel

private theorem step6620 : checkRange pool (compiled 10) program 6620 1 = true := by
  decide +kernel

private theorem step6621 : checkRange pool (compiled 10) program 6621 1 = true := by
  decide +kernel

private theorem step6622 : checkRange pool (compiled 10) program 6622 1 = true := by
  decide +kernel

private theorem step6623 : checkRange pool (compiled 10) program 6623 1 = true := by
  decide +kernel

private theorem step6624 : checkRange pool (compiled 10) program 6624 2 = true := by
  decide +kernel

private theorem step6626 : checkRange pool (compiled 10) program 6626 1 = true := by
  decide +kernel

private theorem step6627 : checkRange pool (compiled 10) program 6627 2 = true := by
  decide +kernel

private theorem step6629 : checkRange pool (compiled 10) program 6629 2 = true := by
  decide +kernel

private theorem step6631 : checkRange pool (compiled 10) program 6631 4 = true := by
  decide +kernel

private theorem step6635 : checkRange pool (compiled 10) program 6635 2 = true := by
  decide +kernel

private theorem step6637 : checkRange pool (compiled 10) program 6637 1 = true := by
  decide +kernel

private theorem step6638 : checkRange pool (compiled 10) program 6638 1 = true := by
  decide +kernel

private theorem step6639 : checkRange pool (compiled 10) program 6639 1 = true := by
  decide +kernel

private theorem step6640 : checkRange pool (compiled 10) program 6640 1 = true := by
  decide +kernel

private theorem step6641 : checkRange pool (compiled 10) program 6641 6 = true := by
  decide +kernel

private theorem step6647 : checkRange pool (compiled 10) program 6647 1 = true := by
  decide +kernel

private theorem step6648 : checkRange pool (compiled 10) program 6648 1 = true := by
  decide +kernel

private theorem step6649 : checkRange pool (compiled 10) program 6649 2 = true := by
  decide +kernel

private theorem step6651 : checkRange pool (compiled 10) program 6651 2 = true := by
  decide +kernel

private theorem step6653 : checkRange pool (compiled 10) program 6653 1 = true := by
  decide +kernel

private theorem step6654 : checkRange pool (compiled 10) program 6654 1 = true := by
  decide +kernel

private theorem step6655 : checkRange pool (compiled 10) program 6655 1 = true := by
  decide +kernel

private theorem step6656 : checkRange pool (compiled 10) program 6656 1 = true := by
  decide +kernel

private theorem step6657 : checkRange pool (compiled 10) program 6657 1 = true := by
  decide +kernel

private theorem step6658 : checkRange pool (compiled 10) program 6658 1 = true := by
  decide +kernel

private theorem step6659 : checkRange pool (compiled 10) program 6659 1 = true := by
  decide +kernel

private theorem step6660 : checkRange pool (compiled 10) program 6660 2 = true := by
  decide +kernel

private theorem step6662 : checkRange pool (compiled 10) program 6662 1 = true := by
  decide +kernel

private theorem step6663 : checkRange pool (compiled 10) program 6663 1 = true := by
  decide +kernel

private theorem step6664 : checkRange pool (compiled 10) program 6664 1 = true := by
  decide +kernel

private theorem step6665 : checkRange pool (compiled 10) program 6665 1 = true := by
  decide +kernel

private theorem step6666 : checkRange pool (compiled 10) program 6666 1 = true := by
  decide +kernel

private theorem step6667 : checkRange pool (compiled 10) program 6667 2 = true := by
  decide +kernel

private theorem step6669 : checkRange pool (compiled 10) program 6669 2 = true := by
  decide +kernel

theorem valid6579 (i : ℕ) (lo : 6579 ≤ i) (hi : i < 6671) :
    valid pool (compiled 10) program i = true := by
  by_cases cut6627 : i < 6627
  · by_cases cut6611 : i < 6611
    · by_cases cut6599 : i < 6599
      · by_cases cut6595 : i < 6595
        · by_cases cut6580 : i < 6580
          · exact checkRange_at step6579 (by omega) (by omega)
          · by_cases cut6586 : i < 6586
            · exact checkRange_at step6580 (by omega) (by omega)
            · exact checkRange_at step6586 (by omega) (by omega)
        · by_cases cut6596 : i < 6596
          · exact checkRange_at step6595 (by omega) (by omega)
          · by_cases cut6598 : i < 6598
            · exact checkRange_at step6596 (by omega) (by omega)
            · exact checkRange_at step6598 (by omega) (by omega)
      · by_cases cut6602 : i < 6602
        · by_cases cut6600 : i < 6600
          · exact checkRange_at step6599 (by omega) (by omega)
          · by_cases cut6601 : i < 6601
            · exact checkRange_at step6600 (by omega) (by omega)
            · exact checkRange_at step6601 (by omega) (by omega)
        · by_cases cut6608 : i < 6608
          · by_cases cut6603 : i < 6603
            · exact checkRange_at step6602 (by omega) (by omega)
            · exact checkRange_at step6603 (by omega) (by omega)
          · by_cases cut6609 : i < 6609
            · exact checkRange_at step6608 (by omega) (by omega)
            · exact checkRange_at step6609 (by omega) (by omega)
    · by_cases cut6619 : i < 6619
      · by_cases cut6614 : i < 6614
        · by_cases cut6612 : i < 6612
          · exact checkRange_at step6611 (by omega) (by omega)
          · by_cases cut6613 : i < 6613
            · exact checkRange_at step6612 (by omega) (by omega)
            · exact checkRange_at step6613 (by omega) (by omega)
        · by_cases cut6617 : i < 6617
          · by_cases cut6615 : i < 6615
            · exact checkRange_at step6614 (by omega) (by omega)
            · exact checkRange_at step6615 (by omega) (by omega)
          · by_cases cut6618 : i < 6618
            · exact checkRange_at step6617 (by omega) (by omega)
            · exact checkRange_at step6618 (by omega) (by omega)
      · by_cases cut6622 : i < 6622
        · by_cases cut6620 : i < 6620
          · exact checkRange_at step6619 (by omega) (by omega)
          · by_cases cut6621 : i < 6621
            · exact checkRange_at step6620 (by omega) (by omega)
            · exact checkRange_at step6621 (by omega) (by omega)
        · by_cases cut6624 : i < 6624
          · by_cases cut6623 : i < 6623
            · exact checkRange_at step6622 (by omega) (by omega)
            · exact checkRange_at step6623 (by omega) (by omega)
          · by_cases cut6626 : i < 6626
            · exact checkRange_at step6624 (by omega) (by omega)
            · exact checkRange_at step6626 (by omega) (by omega)
  · by_cases cut6654 : i < 6654
    · by_cases cut6640 : i < 6640
      · by_cases cut6635 : i < 6635
        · by_cases cut6629 : i < 6629
          · exact checkRange_at step6627 (by omega) (by omega)
          · by_cases cut6631 : i < 6631
            · exact checkRange_at step6629 (by omega) (by omega)
            · exact checkRange_at step6631 (by omega) (by omega)
        · by_cases cut6638 : i < 6638
          · by_cases cut6637 : i < 6637
            · exact checkRange_at step6635 (by omega) (by omega)
            · exact checkRange_at step6637 (by omega) (by omega)
          · by_cases cut6639 : i < 6639
            · exact checkRange_at step6638 (by omega) (by omega)
            · exact checkRange_at step6639 (by omega) (by omega)
      · by_cases cut6648 : i < 6648
        · by_cases cut6641 : i < 6641
          · exact checkRange_at step6640 (by omega) (by omega)
          · by_cases cut6647 : i < 6647
            · exact checkRange_at step6641 (by omega) (by omega)
            · exact checkRange_at step6647 (by omega) (by omega)
        · by_cases cut6651 : i < 6651
          · by_cases cut6649 : i < 6649
            · exact checkRange_at step6648 (by omega) (by omega)
            · exact checkRange_at step6649 (by omega) (by omega)
          · by_cases cut6653 : i < 6653
            · exact checkRange_at step6651 (by omega) (by omega)
            · exact checkRange_at step6653 (by omega) (by omega)
    · by_cases cut6662 : i < 6662
      · by_cases cut6657 : i < 6657
        · by_cases cut6655 : i < 6655
          · exact checkRange_at step6654 (by omega) (by omega)
          · by_cases cut6656 : i < 6656
            · exact checkRange_at step6655 (by omega) (by omega)
            · exact checkRange_at step6656 (by omega) (by omega)
        · by_cases cut6659 : i < 6659
          · by_cases cut6658 : i < 6658
            · exact checkRange_at step6657 (by omega) (by omega)
            · exact checkRange_at step6658 (by omega) (by omega)
          · by_cases cut6660 : i < 6660
            · exact checkRange_at step6659 (by omega) (by omega)
            · exact checkRange_at step6660 (by omega) (by omega)
      · by_cases cut6665 : i < 6665
        · by_cases cut6663 : i < 6663
          · exact checkRange_at step6662 (by omega) (by omega)
          · by_cases cut6664 : i < 6664
            · exact checkRange_at step6663 (by omega) (by omega)
            · exact checkRange_at step6664 (by omega) (by omega)
        · by_cases cut6667 : i < 6667
          · by_cases cut6666 : i < 6666
            · exact checkRange_at step6665 (by omega) (by omega)
            · exact checkRange_at step6666 (by omega) (by omega)
          · by_cases cut6669 : i < 6669
            · exact checkRange_at step6667 (by omega) (by omega)
            · exact checkRange_at step6669 (by omega) (by omega)

end FreezeTag.Disk.Boundary.Certified.N10
