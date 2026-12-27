import FreezeTag.Boundary.Certificate
import FreezeTag.Boundary.Certified.N12.Program

namespace FreezeTag.Disk.Boundary.Certified.N12
open FreezeTag.Disk.Boundary.Certificate

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

private theorem step11702 : checkRange pool (compiled 12) program 11702 1 = true := by
  decide +kernel

private theorem step11703 : checkRange pool (compiled 12) program 11703 4 = true := by
  decide +kernel

private theorem step11707 : checkRange pool (compiled 12) program 11707 3 = true := by
  decide +kernel

private theorem step11710 : checkRange pool (compiled 12) program 11710 1 = true := by
  decide +kernel

private theorem step11711 : checkRange pool (compiled 12) program 11711 1 = true := by
  decide +kernel

private theorem step11712 : checkRange pool (compiled 12) program 11712 20 = true := by
  decide +kernel

private theorem step11732 : checkRange pool (compiled 12) program 11732 1 = true := by
  decide +kernel

private theorem step11733 : checkRange pool (compiled 12) program 11733 1 = true := by
  decide +kernel

private theorem step11734 : checkRange pool (compiled 12) program 11734 1 = true := by
  decide +kernel

private theorem step11735 : checkRange pool (compiled 12) program 11735 1 = true := by
  decide +kernel

private theorem step11736 : checkRange pool (compiled 12) program 11736 1 = true := by
  decide +kernel

private theorem step11737 : checkRange pool (compiled 12) program 11737 1 = true := by
  decide +kernel

private theorem step11738 : checkRange pool (compiled 12) program 11738 1 = true := by
  decide +kernel

private theorem step11739 : checkRange pool (compiled 12) program 11739 1 = true := by
  decide +kernel

private theorem step11740 : checkRange pool (compiled 12) program 11740 1 = true := by
  decide +kernel

private theorem step11741 : checkRange pool (compiled 12) program 11741 1 = true := by
  decide +kernel

private theorem step11742 : checkRange pool (compiled 12) program 11742 1 = true := by
  decide +kernel

private theorem step11743 : checkRange pool (compiled 12) program 11743 1 = true := by
  decide +kernel

private theorem step11744 : checkRange pool (compiled 12) program 11744 1 = true := by
  decide +kernel

private theorem step11745 : checkRange pool (compiled 12) program 11745 1 = true := by
  decide +kernel

private theorem step11746 : checkRange pool (compiled 12) program 11746 2 = true := by
  decide +kernel

private theorem step11748 : checkRange pool (compiled 12) program 11748 1 = true := by
  decide +kernel

private theorem step11749 : checkRange pool (compiled 12) program 11749 1 = true := by
  decide +kernel

private theorem step11750 : checkRange pool (compiled 12) program 11750 1 = true := by
  decide +kernel

private theorem step11751 : checkRange pool (compiled 12) program 11751 3 = true := by
  decide +kernel

private theorem step11754 : checkRange pool (compiled 12) program 11754 1 = true := by
  decide +kernel

private theorem step11755 : checkRange pool (compiled 12) program 11755 1 = true := by
  decide +kernel

private theorem step11756 : checkRange pool (compiled 12) program 11756 2 = true := by
  decide +kernel

private theorem step11758 : checkRange pool (compiled 12) program 11758 1 = true := by
  decide +kernel

private theorem step11759 : checkRange pool (compiled 12) program 11759 1 = true := by
  decide +kernel

private theorem step11760 : checkRange pool (compiled 12) program 11760 1 = true := by
  decide +kernel

private theorem step11761 : checkRange pool (compiled 12) program 11761 3 = true := by
  decide +kernel

private theorem step11764 : checkRange pool (compiled 12) program 11764 1 = true := by
  decide +kernel

private theorem step11765 : checkRange pool (compiled 12) program 11765 1 = true := by
  decide +kernel

private theorem step11766 : checkRange pool (compiled 12) program 11766 1 = true := by
  decide +kernel

private theorem step11767 : checkRange pool (compiled 12) program 11767 2 = true := by
  decide +kernel

private theorem step11769 : checkRange pool (compiled 12) program 11769 1 = true := by
  decide +kernel

private theorem step11770 : checkRange pool (compiled 12) program 11770 1 = true := by
  decide +kernel

private theorem step11771 : checkRange pool (compiled 12) program 11771 1 = true := by
  decide +kernel

private theorem step11772 : checkRange pool (compiled 12) program 11772 1 = true := by
  decide +kernel

private theorem step11773 : checkRange pool (compiled 12) program 11773 2 = true := by
  decide +kernel

private theorem step11775 : checkRange pool (compiled 12) program 11775 1 = true := by
  decide +kernel

private theorem step11776 : checkRange pool (compiled 12) program 11776 1 = true := by
  decide +kernel

private theorem step11777 : checkRange pool (compiled 12) program 11777 1 = true := by
  decide +kernel

private theorem step11778 : checkRange pool (compiled 12) program 11778 1 = true := by
  decide +kernel

private theorem step11779 : checkRange pool (compiled 12) program 11779 6 = true := by
  decide +kernel

private theorem step11785 : checkRange pool (compiled 12) program 11785 2 = true := by
  decide +kernel

private theorem step11787 : checkRange pool (compiled 12) program 11787 1 = true := by
  decide +kernel

private theorem step11788 : checkRange pool (compiled 12) program 11788 1 = true := by
  decide +kernel

private theorem step11789 : checkRange pool (compiled 12) program 11789 1 = true := by
  decide +kernel

private theorem step11790 : checkRange pool (compiled 12) program 11790 4 = true := by
  decide +kernel

private theorem step11794 : checkRange pool (compiled 12) program 11794 1 = true := by
  decide +kernel

private theorem step11795 : checkRange pool (compiled 12) program 11795 1 = true := by
  decide +kernel

private theorem step11796 : checkRange pool (compiled 12) program 11796 1 = true := by
  decide +kernel

private theorem step11797 : checkRange pool (compiled 12) program 11797 1 = true := by
  decide +kernel

theorem valid11702 (i : ℕ) (lo : 11702 ≤ i) (hi : i < 11798) :
    valid pool (compiled 12) program i = true := by
  by_cases cut11756 : i < 11756
  · by_cases cut11739 : i < 11739
    · by_cases cut11732 : i < 11732
      · by_cases cut11710 : i < 11710
        · by_cases cut11703 : i < 11703
          · exact checkRange_at step11702 (by omega) (by omega)
          · by_cases cut11707 : i < 11707
            · exact checkRange_at step11703 (by omega) (by omega)
            · exact checkRange_at step11707 (by omega) (by omega)
        · by_cases cut11711 : i < 11711
          · exact checkRange_at step11710 (by omega) (by omega)
          · by_cases cut11712 : i < 11712
            · exact checkRange_at step11711 (by omega) (by omega)
            · exact checkRange_at step11712 (by omega) (by omega)
      · by_cases cut11735 : i < 11735
        · by_cases cut11733 : i < 11733
          · exact checkRange_at step11732 (by omega) (by omega)
          · by_cases cut11734 : i < 11734
            · exact checkRange_at step11733 (by omega) (by omega)
            · exact checkRange_at step11734 (by omega) (by omega)
        · by_cases cut11737 : i < 11737
          · by_cases cut11736 : i < 11736
            · exact checkRange_at step11735 (by omega) (by omega)
            · exact checkRange_at step11736 (by omega) (by omega)
          · by_cases cut11738 : i < 11738
            · exact checkRange_at step11737 (by omega) (by omega)
            · exact checkRange_at step11738 (by omega) (by omega)
    · by_cases cut11746 : i < 11746
      · by_cases cut11742 : i < 11742
        · by_cases cut11740 : i < 11740
          · exact checkRange_at step11739 (by omega) (by omega)
          · by_cases cut11741 : i < 11741
            · exact checkRange_at step11740 (by omega) (by omega)
            · exact checkRange_at step11741 (by omega) (by omega)
        · by_cases cut11744 : i < 11744
          · by_cases cut11743 : i < 11743
            · exact checkRange_at step11742 (by omega) (by omega)
            · exact checkRange_at step11743 (by omega) (by omega)
          · by_cases cut11745 : i < 11745
            · exact checkRange_at step11744 (by omega) (by omega)
            · exact checkRange_at step11745 (by omega) (by omega)
      · by_cases cut11750 : i < 11750
        · by_cases cut11748 : i < 11748
          · exact checkRange_at step11746 (by omega) (by omega)
          · by_cases cut11749 : i < 11749
            · exact checkRange_at step11748 (by omega) (by omega)
            · exact checkRange_at step11749 (by omega) (by omega)
        · by_cases cut11754 : i < 11754
          · by_cases cut11751 : i < 11751
            · exact checkRange_at step11750 (by omega) (by omega)
            · exact checkRange_at step11751 (by omega) (by omega)
          · by_cases cut11755 : i < 11755
            · exact checkRange_at step11754 (by omega) (by omega)
            · exact checkRange_at step11755 (by omega) (by omega)
  · by_cases cut11775 : i < 11775
    · by_cases cut11766 : i < 11766
      · by_cases cut11760 : i < 11760
        · by_cases cut11758 : i < 11758
          · exact checkRange_at step11756 (by omega) (by omega)
          · by_cases cut11759 : i < 11759
            · exact checkRange_at step11758 (by omega) (by omega)
            · exact checkRange_at step11759 (by omega) (by omega)
        · by_cases cut11764 : i < 11764
          · by_cases cut11761 : i < 11761
            · exact checkRange_at step11760 (by omega) (by omega)
            · exact checkRange_at step11761 (by omega) (by omega)
          · by_cases cut11765 : i < 11765
            · exact checkRange_at step11764 (by omega) (by omega)
            · exact checkRange_at step11765 (by omega) (by omega)
      · by_cases cut11770 : i < 11770
        · by_cases cut11767 : i < 11767
          · exact checkRange_at step11766 (by omega) (by omega)
          · by_cases cut11769 : i < 11769
            · exact checkRange_at step11767 (by omega) (by omega)
            · exact checkRange_at step11769 (by omega) (by omega)
        · by_cases cut11772 : i < 11772
          · by_cases cut11771 : i < 11771
            · exact checkRange_at step11770 (by omega) (by omega)
            · exact checkRange_at step11771 (by omega) (by omega)
          · by_cases cut11773 : i < 11773
            · exact checkRange_at step11772 (by omega) (by omega)
            · exact checkRange_at step11773 (by omega) (by omega)
    · by_cases cut11788 : i < 11788
      · by_cases cut11778 : i < 11778
        · by_cases cut11776 : i < 11776
          · exact checkRange_at step11775 (by omega) (by omega)
          · by_cases cut11777 : i < 11777
            · exact checkRange_at step11776 (by omega) (by omega)
            · exact checkRange_at step11777 (by omega) (by omega)
        · by_cases cut11785 : i < 11785
          · by_cases cut11779 : i < 11779
            · exact checkRange_at step11778 (by omega) (by omega)
            · exact checkRange_at step11779 (by omega) (by omega)
          · by_cases cut11787 : i < 11787
            · exact checkRange_at step11785 (by omega) (by omega)
            · exact checkRange_at step11787 (by omega) (by omega)
      · by_cases cut11794 : i < 11794
        · by_cases cut11789 : i < 11789
          · exact checkRange_at step11788 (by omega) (by omega)
          · by_cases cut11790 : i < 11790
            · exact checkRange_at step11789 (by omega) (by omega)
            · exact checkRange_at step11790 (by omega) (by omega)
        · by_cases cut11796 : i < 11796
          · by_cases cut11795 : i < 11795
            · exact checkRange_at step11794 (by omega) (by omega)
            · exact checkRange_at step11795 (by omega) (by omega)
          · by_cases cut11797 : i < 11797
            · exact checkRange_at step11796 (by omega) (by omega)
            · exact checkRange_at step11797 (by omega) (by omega)

end FreezeTag.Disk.Boundary.Certified.N12
