import FreezeTag.Boundary.Certificate
import FreezeTag.Boundary.Certified.N12.Program

namespace FreezeTag.Disk.Boundary.Certified.N12
open FreezeTag.Disk.Boundary.Certificate

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

private theorem step11639 : checkRange pool (compiled 12) program 11639 1 = true := by
  decide +kernel

private theorem step11640 : checkRange pool (compiled 12) program 11640 1 = true := by
  decide +kernel

private theorem step11641 : checkRange pool (compiled 12) program 11641 1 = true := by
  decide +kernel

private theorem step11642 : checkRange pool (compiled 12) program 11642 1 = true := by
  decide +kernel

private theorem step11643 : checkRange pool (compiled 12) program 11643 1 = true := by
  decide +kernel

private theorem step11644 : checkRange pool (compiled 12) program 11644 1 = true := by
  decide +kernel

private theorem step11645 : checkRange pool (compiled 12) program 11645 1 = true := by
  decide +kernel

private theorem step11646 : checkRange pool (compiled 12) program 11646 1 = true := by
  decide +kernel

private theorem step11647 : checkRange pool (compiled 12) program 11647 1 = true := by
  decide +kernel

private theorem step11648 : checkRange pool (compiled 12) program 11648 1 = true := by
  decide +kernel

private theorem step11649 : checkRange pool (compiled 12) program 11649 1 = true := by
  decide +kernel

private theorem step11650 : checkRange pool (compiled 12) program 11650 1 = true := by
  decide +kernel

private theorem step11651 : checkRange pool (compiled 12) program 11651 1 = true := by
  decide +kernel

private theorem step11652 : checkRange pool (compiled 12) program 11652 1 = true := by
  decide +kernel

private theorem step11653 : checkRange pool (compiled 12) program 11653 1 = true := by
  decide +kernel

private theorem step11654 : checkRange pool (compiled 12) program 11654 1 = true := by
  decide +kernel

private theorem step11655 : checkRange pool (compiled 12) program 11655 1 = true := by
  decide +kernel

private theorem step11656 : checkRange pool (compiled 12) program 11656 1 = true := by
  decide +kernel

private theorem step11657 : checkRange pool (compiled 12) program 11657 1 = true := by
  decide +kernel

private theorem step11658 : checkRange pool (compiled 12) program 11658 1 = true := by
  decide +kernel

private theorem step11659 : checkRange pool (compiled 12) program 11659 1 = true := by
  decide +kernel

private theorem step11660 : checkRange pool (compiled 12) program 11660 1 = true := by
  decide +kernel

private theorem step11661 : checkRange pool (compiled 12) program 11661 1 = true := by
  decide +kernel

private theorem step11662 : checkRange pool (compiled 12) program 11662 1 = true := by
  decide +kernel

private theorem step11663 : checkRange pool (compiled 12) program 11663 3 = true := by
  decide +kernel

private theorem step11666 : checkRange pool (compiled 12) program 11666 1 = true := by
  decide +kernel

private theorem step11667 : checkRange pool (compiled 12) program 11667 1 = true := by
  decide +kernel

private theorem step11668 : checkRange pool (compiled 12) program 11668 1 = true := by
  decide +kernel

private theorem step11669 : checkRange pool (compiled 12) program 11669 1 = true := by
  decide +kernel

private theorem step11670 : checkRange pool (compiled 12) program 11670 1 = true := by
  decide +kernel

private theorem step11671 : checkRange pool (compiled 12) program 11671 1 = true := by
  decide +kernel

private theorem step11672 : checkRange pool (compiled 12) program 11672 1 = true := by
  decide +kernel

private theorem step11673 : checkRange pool (compiled 12) program 11673 2 = true := by
  decide +kernel

private theorem step11675 : checkRange pool (compiled 12) program 11675 1 = true := by
  decide +kernel

private theorem step11676 : checkRange pool (compiled 12) program 11676 1 = true := by
  decide +kernel

private theorem step11677 : checkRange pool (compiled 12) program 11677 1 = true := by
  decide +kernel

private theorem step11678 : checkRange pool (compiled 12) program 11678 1 = true := by
  decide +kernel

private theorem step11679 : checkRange pool (compiled 12) program 11679 1 = true := by
  decide +kernel

private theorem step11680 : checkRange pool (compiled 12) program 11680 1 = true := by
  decide +kernel

private theorem step11681 : checkRange pool (compiled 12) program 11681 1 = true := by
  decide +kernel

private theorem step11682 : checkRange pool (compiled 12) program 11682 1 = true := by
  decide +kernel

private theorem step11683 : checkRange pool (compiled 12) program 11683 1 = true := by
  decide +kernel

private theorem step11684 : checkRange pool (compiled 12) program 11684 1 = true := by
  decide +kernel

private theorem step11685 : checkRange pool (compiled 12) program 11685 1 = true := by
  decide +kernel

private theorem step11686 : checkRange pool (compiled 12) program 11686 1 = true := by
  decide +kernel

private theorem step11687 : checkRange pool (compiled 12) program 11687 1 = true := by
  decide +kernel

private theorem step11688 : checkRange pool (compiled 12) program 11688 2 = true := by
  decide +kernel

private theorem step11690 : checkRange pool (compiled 12) program 11690 1 = true := by
  decide +kernel

private theorem step11691 : checkRange pool (compiled 12) program 11691 5 = true := by
  decide +kernel

private theorem step11696 : checkRange pool (compiled 12) program 11696 1 = true := by
  decide +kernel

private theorem step11697 : checkRange pool (compiled 12) program 11697 1 = true := by
  decide +kernel

private theorem step11698 : checkRange pool (compiled 12) program 11698 1 = true := by
  decide +kernel

private theorem step11699 : checkRange pool (compiled 12) program 11699 1 = true := by
  decide +kernel

private theorem step11700 : checkRange pool (compiled 12) program 11700 1 = true := by
  decide +kernel

private theorem step11701 : checkRange pool (compiled 12) program 11701 1 = true := by
  decide +kernel

theorem valid11639 (i : ℕ) (lo : 11639 ≤ i) (hi : i < 11702) :
    valid pool (compiled 12) program i = true := by
  by_cases cut11668 : i < 11668
  · by_cases cut11652 : i < 11652
    · by_cases cut11645 : i < 11645
      · by_cases cut11642 : i < 11642
        · by_cases cut11640 : i < 11640
          · exact checkRange_at step11639 (by omega) (by omega)
          · by_cases cut11641 : i < 11641
            · exact checkRange_at step11640 (by omega) (by omega)
            · exact checkRange_at step11641 (by omega) (by omega)
        · by_cases cut11643 : i < 11643
          · exact checkRange_at step11642 (by omega) (by omega)
          · by_cases cut11644 : i < 11644
            · exact checkRange_at step11643 (by omega) (by omega)
            · exact checkRange_at step11644 (by omega) (by omega)
      · by_cases cut11648 : i < 11648
        · by_cases cut11646 : i < 11646
          · exact checkRange_at step11645 (by omega) (by omega)
          · by_cases cut11647 : i < 11647
            · exact checkRange_at step11646 (by omega) (by omega)
            · exact checkRange_at step11647 (by omega) (by omega)
        · by_cases cut11650 : i < 11650
          · by_cases cut11649 : i < 11649
            · exact checkRange_at step11648 (by omega) (by omega)
            · exact checkRange_at step11649 (by omega) (by omega)
          · by_cases cut11651 : i < 11651
            · exact checkRange_at step11650 (by omega) (by omega)
            · exact checkRange_at step11651 (by omega) (by omega)
    · by_cases cut11659 : i < 11659
      · by_cases cut11655 : i < 11655
        · by_cases cut11653 : i < 11653
          · exact checkRange_at step11652 (by omega) (by omega)
          · by_cases cut11654 : i < 11654
            · exact checkRange_at step11653 (by omega) (by omega)
            · exact checkRange_at step11654 (by omega) (by omega)
        · by_cases cut11657 : i < 11657
          · by_cases cut11656 : i < 11656
            · exact checkRange_at step11655 (by omega) (by omega)
            · exact checkRange_at step11656 (by omega) (by omega)
          · by_cases cut11658 : i < 11658
            · exact checkRange_at step11657 (by omega) (by omega)
            · exact checkRange_at step11658 (by omega) (by omega)
      · by_cases cut11662 : i < 11662
        · by_cases cut11660 : i < 11660
          · exact checkRange_at step11659 (by omega) (by omega)
          · by_cases cut11661 : i < 11661
            · exact checkRange_at step11660 (by omega) (by omega)
            · exact checkRange_at step11661 (by omega) (by omega)
        · by_cases cut11666 : i < 11666
          · by_cases cut11663 : i < 11663
            · exact checkRange_at step11662 (by omega) (by omega)
            · exact checkRange_at step11663 (by omega) (by omega)
          · by_cases cut11667 : i < 11667
            · exact checkRange_at step11666 (by omega) (by omega)
            · exact checkRange_at step11667 (by omega) (by omega)
  · by_cases cut11683 : i < 11683
    · by_cases cut11676 : i < 11676
      · by_cases cut11671 : i < 11671
        · by_cases cut11669 : i < 11669
          · exact checkRange_at step11668 (by omega) (by omega)
          · by_cases cut11670 : i < 11670
            · exact checkRange_at step11669 (by omega) (by omega)
            · exact checkRange_at step11670 (by omega) (by omega)
        · by_cases cut11673 : i < 11673
          · by_cases cut11672 : i < 11672
            · exact checkRange_at step11671 (by omega) (by omega)
            · exact checkRange_at step11672 (by omega) (by omega)
          · by_cases cut11675 : i < 11675
            · exact checkRange_at step11673 (by omega) (by omega)
            · exact checkRange_at step11675 (by omega) (by omega)
      · by_cases cut11679 : i < 11679
        · by_cases cut11677 : i < 11677
          · exact checkRange_at step11676 (by omega) (by omega)
          · by_cases cut11678 : i < 11678
            · exact checkRange_at step11677 (by omega) (by omega)
            · exact checkRange_at step11678 (by omega) (by omega)
        · by_cases cut11681 : i < 11681
          · by_cases cut11680 : i < 11680
            · exact checkRange_at step11679 (by omega) (by omega)
            · exact checkRange_at step11680 (by omega) (by omega)
          · by_cases cut11682 : i < 11682
            · exact checkRange_at step11681 (by omega) (by omega)
            · exact checkRange_at step11682 (by omega) (by omega)
    · by_cases cut11691 : i < 11691
      · by_cases cut11686 : i < 11686
        · by_cases cut11684 : i < 11684
          · exact checkRange_at step11683 (by omega) (by omega)
          · by_cases cut11685 : i < 11685
            · exact checkRange_at step11684 (by omega) (by omega)
            · exact checkRange_at step11685 (by omega) (by omega)
        · by_cases cut11688 : i < 11688
          · by_cases cut11687 : i < 11687
            · exact checkRange_at step11686 (by omega) (by omega)
            · exact checkRange_at step11687 (by omega) (by omega)
          · by_cases cut11690 : i < 11690
            · exact checkRange_at step11688 (by omega) (by omega)
            · exact checkRange_at step11690 (by omega) (by omega)
      · by_cases cut11698 : i < 11698
        · by_cases cut11696 : i < 11696
          · exact checkRange_at step11691 (by omega) (by omega)
          · by_cases cut11697 : i < 11697
            · exact checkRange_at step11696 (by omega) (by omega)
            · exact checkRange_at step11697 (by omega) (by omega)
        · by_cases cut11700 : i < 11700
          · by_cases cut11699 : i < 11699
            · exact checkRange_at step11698 (by omega) (by omega)
            · exact checkRange_at step11699 (by omega) (by omega)
          · by_cases cut11701 : i < 11701
            · exact checkRange_at step11700 (by omega) (by omega)
            · exact checkRange_at step11701 (by omega) (by omega)

end FreezeTag.Disk.Boundary.Certified.N12
