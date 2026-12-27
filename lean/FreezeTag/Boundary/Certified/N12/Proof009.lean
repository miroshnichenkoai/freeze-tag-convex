import FreezeTag.Boundary.Certificate
import FreezeTag.Boundary.Certified.N12.Program

namespace FreezeTag.Disk.Boundary.Certified.N12
open FreezeTag.Disk.Boundary.Certificate

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

private theorem step11798 : checkRange pool (compiled 12) program 11798 1 = true := by
  decide +kernel

private theorem step11799 : checkRange pool (compiled 12) program 11799 3 = true := by
  decide +kernel

private theorem step11802 : checkRange pool (compiled 12) program 11802 1 = true := by
  decide +kernel

private theorem step11803 : checkRange pool (compiled 12) program 11803 1 = true := by
  decide +kernel

private theorem step11804 : checkRange pool (compiled 12) program 11804 1 = true := by
  decide +kernel

private theorem step11805 : checkRange pool (compiled 12) program 11805 1 = true := by
  decide +kernel

private theorem step11806 : checkRange pool (compiled 12) program 11806 1 = true := by
  decide +kernel

private theorem step11807 : checkRange pool (compiled 12) program 11807 1 = true := by
  decide +kernel

private theorem step11808 : checkRange pool (compiled 12) program 11808 1 = true := by
  decide +kernel

private theorem step11809 : checkRange pool (compiled 12) program 11809 1 = true := by
  decide +kernel

private theorem step11810 : checkRange pool (compiled 12) program 11810 1 = true := by
  decide +kernel

private theorem step11811 : checkRange pool (compiled 12) program 11811 2 = true := by
  decide +kernel

private theorem step11813 : checkRange pool (compiled 12) program 11813 9 = true := by
  decide +kernel

private theorem step11822 : checkRange pool (compiled 12) program 11822 1 = true := by
  decide +kernel

private theorem step11823 : checkRange pool (compiled 12) program 11823 1 = true := by
  decide +kernel

private theorem step11824 : checkRange pool (compiled 12) program 11824 1 = true := by
  decide +kernel

private theorem step11825 : checkRange pool (compiled 12) program 11825 1 = true := by
  decide +kernel

private theorem step11826 : checkRange pool (compiled 12) program 11826 1 = true := by
  decide +kernel

private theorem step11827 : checkRange pool (compiled 12) program 11827 1 = true := by
  decide +kernel

private theorem step11828 : checkRange pool (compiled 12) program 11828 1 = true := by
  decide +kernel

private theorem step11829 : checkRange pool (compiled 12) program 11829 1 = true := by
  decide +kernel

private theorem step11830 : checkRange pool (compiled 12) program 11830 1 = true := by
  decide +kernel

private theorem step11831 : checkRange pool (compiled 12) program 11831 1 = true := by
  decide +kernel

private theorem step11832 : checkRange pool (compiled 12) program 11832 1 = true := by
  decide +kernel

private theorem step11833 : checkRange pool (compiled 12) program 11833 1 = true := by
  decide +kernel

private theorem step11834 : checkRange pool (compiled 12) program 11834 2 = true := by
  decide +kernel

private theorem step11836 : checkRange pool (compiled 12) program 11836 1 = true := by
  decide +kernel

private theorem step11837 : checkRange pool (compiled 12) program 11837 1 = true := by
  decide +kernel

private theorem step11838 : checkRange pool (compiled 12) program 11838 4 = true := by
  decide +kernel

private theorem step11842 : checkRange pool (compiled 12) program 11842 2 = true := by
  decide +kernel

private theorem step11844 : checkRange pool (compiled 12) program 11844 2 = true := by
  decide +kernel

private theorem step11846 : checkRange pool (compiled 12) program 11846 1 = true := by
  decide +kernel

private theorem step11847 : checkRange pool (compiled 12) program 11847 3 = true := by
  decide +kernel

private theorem step11850 : checkRange pool (compiled 12) program 11850 1 = true := by
  decide +kernel

private theorem step11851 : checkRange pool (compiled 12) program 11851 1 = true := by
  decide +kernel

private theorem step11852 : checkRange pool (compiled 12) program 11852 1 = true := by
  decide +kernel

private theorem step11853 : checkRange pool (compiled 12) program 11853 1 = true := by
  decide +kernel

private theorem step11854 : checkRange pool (compiled 12) program 11854 1 = true := by
  decide +kernel

private theorem step11855 : checkRange pool (compiled 12) program 11855 2 = true := by
  decide +kernel

private theorem step11857 : checkRange pool (compiled 12) program 11857 1 = true := by
  decide +kernel

private theorem step11858 : checkRange pool (compiled 12) program 11858 2 = true := by
  decide +kernel

private theorem step11860 : checkRange pool (compiled 12) program 11860 1 = true := by
  decide +kernel

private theorem step11861 : checkRange pool (compiled 12) program 11861 3 = true := by
  decide +kernel

private theorem step11864 : checkRange pool (compiled 12) program 11864 1 = true := by
  decide +kernel

private theorem step11865 : checkRange pool (compiled 12) program 11865 1 = true := by
  decide +kernel

private theorem step11866 : checkRange pool (compiled 12) program 11866 1 = true := by
  decide +kernel

private theorem step11867 : checkRange pool (compiled 12) program 11867 1 = true := by
  decide +kernel

private theorem step11868 : checkRange pool (compiled 12) program 11868 1 = true := by
  decide +kernel

private theorem step11869 : checkRange pool (compiled 12) program 11869 1 = true := by
  decide +kernel

private theorem step11870 : checkRange pool (compiled 12) program 11870 1 = true := by
  decide +kernel

private theorem step11871 : checkRange pool (compiled 12) program 11871 2 = true := by
  decide +kernel

private theorem step11873 : checkRange pool (compiled 12) program 11873 1 = true := by
  decide +kernel

private theorem step11874 : checkRange pool (compiled 12) program 11874 48 = true := by
  decide +kernel

private theorem step11922 : checkRange pool (compiled 12) program 11922 48 = true := by
  decide +kernel

private theorem step11970 : checkRange pool (compiled 12) program 11970 48 = true := by
  decide +kernel

theorem valid11798 (i : ℕ) (lo : 11798 ≤ i) (hi : i < 12018) :
    valid pool (compiled 12) program i = true := by
  by_cases cut11837 : i < 11837
  · by_cases cut11822 : i < 11822
    · by_cases cut11806 : i < 11806
      · by_cases cut11803 : i < 11803
        · by_cases cut11799 : i < 11799
          · exact checkRange_at step11798 (by omega) (by omega)
          · by_cases cut11802 : i < 11802
            · exact checkRange_at step11799 (by omega) (by omega)
            · exact checkRange_at step11802 (by omega) (by omega)
        · by_cases cut11804 : i < 11804
          · exact checkRange_at step11803 (by omega) (by omega)
          · by_cases cut11805 : i < 11805
            · exact checkRange_at step11804 (by omega) (by omega)
            · exact checkRange_at step11805 (by omega) (by omega)
      · by_cases cut11809 : i < 11809
        · by_cases cut11807 : i < 11807
          · exact checkRange_at step11806 (by omega) (by omega)
          · by_cases cut11808 : i < 11808
            · exact checkRange_at step11807 (by omega) (by omega)
            · exact checkRange_at step11808 (by omega) (by omega)
        · by_cases cut11811 : i < 11811
          · by_cases cut11810 : i < 11810
            · exact checkRange_at step11809 (by omega) (by omega)
            · exact checkRange_at step11810 (by omega) (by omega)
          · by_cases cut11813 : i < 11813
            · exact checkRange_at step11811 (by omega) (by omega)
            · exact checkRange_at step11813 (by omega) (by omega)
    · by_cases cut11829 : i < 11829
      · by_cases cut11825 : i < 11825
        · by_cases cut11823 : i < 11823
          · exact checkRange_at step11822 (by omega) (by omega)
          · by_cases cut11824 : i < 11824
            · exact checkRange_at step11823 (by omega) (by omega)
            · exact checkRange_at step11824 (by omega) (by omega)
        · by_cases cut11827 : i < 11827
          · by_cases cut11826 : i < 11826
            · exact checkRange_at step11825 (by omega) (by omega)
            · exact checkRange_at step11826 (by omega) (by omega)
          · by_cases cut11828 : i < 11828
            · exact checkRange_at step11827 (by omega) (by omega)
            · exact checkRange_at step11828 (by omega) (by omega)
      · by_cases cut11832 : i < 11832
        · by_cases cut11830 : i < 11830
          · exact checkRange_at step11829 (by omega) (by omega)
          · by_cases cut11831 : i < 11831
            · exact checkRange_at step11830 (by omega) (by omega)
            · exact checkRange_at step11831 (by omega) (by omega)
        · by_cases cut11834 : i < 11834
          · by_cases cut11833 : i < 11833
            · exact checkRange_at step11832 (by omega) (by omega)
            · exact checkRange_at step11833 (by omega) (by omega)
          · by_cases cut11836 : i < 11836
            · exact checkRange_at step11834 (by omega) (by omega)
            · exact checkRange_at step11836 (by omega) (by omega)
  · by_cases cut11860 : i < 11860
    · by_cases cut11851 : i < 11851
      · by_cases cut11844 : i < 11844
        · by_cases cut11838 : i < 11838
          · exact checkRange_at step11837 (by omega) (by omega)
          · by_cases cut11842 : i < 11842
            · exact checkRange_at step11838 (by omega) (by omega)
            · exact checkRange_at step11842 (by omega) (by omega)
        · by_cases cut11847 : i < 11847
          · by_cases cut11846 : i < 11846
            · exact checkRange_at step11844 (by omega) (by omega)
            · exact checkRange_at step11846 (by omega) (by omega)
          · by_cases cut11850 : i < 11850
            · exact checkRange_at step11847 (by omega) (by omega)
            · exact checkRange_at step11850 (by omega) (by omega)
      · by_cases cut11854 : i < 11854
        · by_cases cut11852 : i < 11852
          · exact checkRange_at step11851 (by omega) (by omega)
          · by_cases cut11853 : i < 11853
            · exact checkRange_at step11852 (by omega) (by omega)
            · exact checkRange_at step11853 (by omega) (by omega)
        · by_cases cut11857 : i < 11857
          · by_cases cut11855 : i < 11855
            · exact checkRange_at step11854 (by omega) (by omega)
            · exact checkRange_at step11855 (by omega) (by omega)
          · by_cases cut11858 : i < 11858
            · exact checkRange_at step11857 (by omega) (by omega)
            · exact checkRange_at step11858 (by omega) (by omega)
    · by_cases cut11869 : i < 11869
      · by_cases cut11865 : i < 11865
        · by_cases cut11861 : i < 11861
          · exact checkRange_at step11860 (by omega) (by omega)
          · by_cases cut11864 : i < 11864
            · exact checkRange_at step11861 (by omega) (by omega)
            · exact checkRange_at step11864 (by omega) (by omega)
        · by_cases cut11867 : i < 11867
          · by_cases cut11866 : i < 11866
            · exact checkRange_at step11865 (by omega) (by omega)
            · exact checkRange_at step11866 (by omega) (by omega)
          · by_cases cut11868 : i < 11868
            · exact checkRange_at step11867 (by omega) (by omega)
            · exact checkRange_at step11868 (by omega) (by omega)
      · by_cases cut11873 : i < 11873
        · by_cases cut11870 : i < 11870
          · exact checkRange_at step11869 (by omega) (by omega)
          · by_cases cut11871 : i < 11871
            · exact checkRange_at step11870 (by omega) (by omega)
            · exact checkRange_at step11871 (by omega) (by omega)
        · by_cases cut11922 : i < 11922
          · by_cases cut11874 : i < 11874
            · exact checkRange_at step11873 (by omega) (by omega)
            · exact checkRange_at step11874 (by omega) (by omega)
          · by_cases cut11970 : i < 11970
            · exact checkRange_at step11922 (by omega) (by omega)
            · exact checkRange_at step11970 (by omega) (by omega)

end FreezeTag.Disk.Boundary.Certified.N12
