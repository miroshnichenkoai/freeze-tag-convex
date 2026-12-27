import FreezeTag.Boundary.RelayModel
import FreezeTag.Boundary.Certified.N16.Program

namespace FreezeTag.Disk.Boundary.Certified.N16
open FreezeTag.Disk.Boundary.Certificate

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

private theorem step15518 : checkRange pool (compiledRelays 16) program 15518 3 = true := by
  decide +kernel

private theorem step15521 : checkRange pool (compiledRelays 16) program 15521 6 = true := by
  decide +kernel

private theorem step15527 : checkRange pool (compiledRelays 16) program 15527 30 = true := by
  decide +kernel

private theorem step15557 : checkRange pool (compiledRelays 16) program 15557 48 = true := by
  decide +kernel

private theorem step15605 : checkRange pool (compiledRelays 16) program 15605 37 = true := by
  decide +kernel

private theorem step15642 : checkRange pool (compiledRelays 16) program 15642 2 = true := by
  decide +kernel

private theorem step15644 : checkRange pool (compiledRelays 16) program 15644 2 = true := by
  decide +kernel

private theorem step15646 : checkRange pool (compiledRelays 16) program 15646 3 = true := by
  decide +kernel

private theorem step15649 : checkRange pool (compiledRelays 16) program 15649 11 = true := by
  decide +kernel

private theorem step15660 : checkRange pool (compiledRelays 16) program 15660 3 = true := by
  decide +kernel

private theorem step15663 : checkRange pool (compiledRelays 16) program 15663 11 = true := by
  decide +kernel

private theorem step15674 : checkRange pool (compiledRelays 16) program 15674 3 = true := by
  decide +kernel

private theorem step15677 : checkRange pool (compiledRelays 16) program 15677 4 = true := by
  decide +kernel

private theorem step15681 : checkRange pool (compiledRelays 16) program 15681 3 = true := by
  decide +kernel

private theorem step15684 : checkRange pool (compiledRelays 16) program 15684 4 = true := by
  decide +kernel

private theorem step15688 : checkRange pool (compiledRelays 16) program 15688 1 = true := by
  decide +kernel

private theorem step15689 : checkRange pool (compiledRelays 16) program 15689 2 = true := by
  decide +kernel

private theorem step15691 : checkRange pool (compiledRelays 16) program 15691 2 = true := by
  decide +kernel

private theorem step15693 : checkRange pool (compiledRelays 16) program 15693 2 = true := by
  decide +kernel

private theorem step15695 : checkRange pool (compiledRelays 16) program 15695 3 = true := by
  decide +kernel

private theorem step15698 : checkRange pool (compiledRelays 16) program 15698 15 = true := by
  decide +kernel

private theorem step15713 : checkRange pool (compiledRelays 16) program 15713 4 = true := by
  decide +kernel

private theorem step15717 : checkRange pool (compiledRelays 16) program 15717 48 = true := by
  decide +kernel

private theorem step15765 : checkRange pool (compiledRelays 16) program 15765 18 = true := by
  decide +kernel

private theorem step15783 : checkRange pool (compiledRelays 16) program 15783 3 = true := by
  decide +kernel

private theorem step15786 : checkRange pool (compiledRelays 16) program 15786 41 = true := by
  decide +kernel

private theorem step15827 : checkRange pool (compiledRelays 16) program 15827 5 = true := by
  decide +kernel

private theorem step15832 : checkRange pool (compiledRelays 16) program 15832 15 = true := by
  decide +kernel

private theorem step15847 : checkRange pool (compiledRelays 16) program 15847 48 = true := by
  decide +kernel

private theorem step15895 : checkRange pool (compiledRelays 16) program 15895 48 = true := by
  decide +kernel

private theorem step15943 : checkRange pool (compiledRelays 16) program 15943 15 = true := by
  decide +kernel

private theorem step15958 : checkRange pool (compiledRelays 16) program 15958 1 = true := by
  decide +kernel

private theorem step15959 : checkRange pool (compiledRelays 16) program 15959 1 = true := by
  decide +kernel

private theorem step15960 : checkRange pool (compiledRelays 16) program 15960 1 = true := by
  decide +kernel

private theorem step15961 : checkRange pool (compiledRelays 16) program 15961 1 = true := by
  decide +kernel

private theorem step15962 : checkRange pool (compiledRelays 16) program 15962 1 = true := by
  decide +kernel

private theorem step15963 : checkRange pool (compiledRelays 16) program 15963 1 = true := by
  decide +kernel

private theorem step15964 : checkRange pool (compiledRelays 16) program 15964 1 = true := by
  decide +kernel

private theorem step15965 : checkRange pool (compiledRelays 16) program 15965 2 = true := by
  decide +kernel

private theorem step15967 : checkRange pool (compiledRelays 16) program 15967 2 = true := by
  decide +kernel

private theorem step15969 : checkRange pool (compiledRelays 16) program 15969 3 = true := by
  decide +kernel

private theorem step15972 : checkRange pool (compiledRelays 16) program 15972 27 = true := by
  decide +kernel

private theorem step15999 : checkRange pool (compiledRelays 16) program 15999 7 = true := by
  decide +kernel

private theorem step16006 : checkRange pool (compiledRelays 16) program 16006 5 = true := by
  decide +kernel

private theorem step16011 : checkRange pool (compiledRelays 16) program 16011 47 = true := by
  decide +kernel

private theorem step16058 : checkRange pool (compiledRelays 16) program 16058 3 = true := by
  decide +kernel

private theorem step16061 : checkRange pool (compiledRelays 16) program 16061 29 = true := by
  decide +kernel

private theorem step16090 : checkRange pool (compiledRelays 16) program 16090 48 = true := by
  decide +kernel

private theorem step16138 : checkRange pool (compiledRelays 16) program 16138 48 = true := by
  decide +kernel

private theorem step16186 : checkRange pool (compiledRelays 16) program 16186 48 = true := by
  decide +kernel

private theorem step16234 : checkRange pool (compiledRelays 16) program 16234 45 = true := by
  decide +kernel

private theorem step16279 : checkRange pool (compiledRelays 16) program 16279 1 = true := by
  decide +kernel

private theorem step16280 : checkRange pool (compiledRelays 16) program 16280 1 = true := by
  decide +kernel

private theorem step16281 : checkRange pool (compiledRelays 16) program 16281 1 = true := by
  decide +kernel

private theorem step16282 : checkRange pool (compiledRelays 16) program 16282 1 = true := by
  decide +kernel

theorem valid15518 (i : ℕ) (lo : 15518 ≤ i) (hi : i < 16283) :
    valid pool (compiledRelays 16) program i = true := by
  by_cases cut15832 : i < 15832
  · by_cases cut15681 : i < 15681
    · by_cases cut15644 : i < 15644
      · by_cases cut15557 : i < 15557
        · by_cases cut15521 : i < 15521
          · exact checkRange_at step15518 (by omega) (by omega)
          · by_cases cut15527 : i < 15527
            · exact checkRange_at step15521 (by omega) (by omega)
            · exact checkRange_at step15527 (by omega) (by omega)
        · by_cases cut15605 : i < 15605
          · exact checkRange_at step15557 (by omega) (by omega)
          · by_cases cut15642 : i < 15642
            · exact checkRange_at step15605 (by omega) (by omega)
            · exact checkRange_at step15642 (by omega) (by omega)
      · by_cases cut15660 : i < 15660
        · by_cases cut15646 : i < 15646
          · exact checkRange_at step15644 (by omega) (by omega)
          · by_cases cut15649 : i < 15649
            · exact checkRange_at step15646 (by omega) (by omega)
            · exact checkRange_at step15649 (by omega) (by omega)
        · by_cases cut15674 : i < 15674
          · by_cases cut15663 : i < 15663
            · exact checkRange_at step15660 (by omega) (by omega)
            · exact checkRange_at step15663 (by omega) (by omega)
          · by_cases cut15677 : i < 15677
            · exact checkRange_at step15674 (by omega) (by omega)
            · exact checkRange_at step15677 (by omega) (by omega)
    · by_cases cut15698 : i < 15698
      · by_cases cut15689 : i < 15689
        · by_cases cut15684 : i < 15684
          · exact checkRange_at step15681 (by omega) (by omega)
          · by_cases cut15688 : i < 15688
            · exact checkRange_at step15684 (by omega) (by omega)
            · exact checkRange_at step15688 (by omega) (by omega)
        · by_cases cut15693 : i < 15693
          · by_cases cut15691 : i < 15691
            · exact checkRange_at step15689 (by omega) (by omega)
            · exact checkRange_at step15691 (by omega) (by omega)
          · by_cases cut15695 : i < 15695
            · exact checkRange_at step15693 (by omega) (by omega)
            · exact checkRange_at step15695 (by omega) (by omega)
      · by_cases cut15765 : i < 15765
        · by_cases cut15713 : i < 15713
          · exact checkRange_at step15698 (by omega) (by omega)
          · by_cases cut15717 : i < 15717
            · exact checkRange_at step15713 (by omega) (by omega)
            · exact checkRange_at step15717 (by omega) (by omega)
        · by_cases cut15786 : i < 15786
          · by_cases cut15783 : i < 15783
            · exact checkRange_at step15765 (by omega) (by omega)
            · exact checkRange_at step15783 (by omega) (by omega)
          · by_cases cut15827 : i < 15827
            · exact checkRange_at step15786 (by omega) (by omega)
            · exact checkRange_at step15827 (by omega) (by omega)
  · by_cases cut15972 : i < 15972
    · by_cases cut15961 : i < 15961
      · by_cases cut15943 : i < 15943
        · by_cases cut15847 : i < 15847
          · exact checkRange_at step15832 (by omega) (by omega)
          · by_cases cut15895 : i < 15895
            · exact checkRange_at step15847 (by omega) (by omega)
            · exact checkRange_at step15895 (by omega) (by omega)
        · by_cases cut15959 : i < 15959
          · by_cases cut15958 : i < 15958
            · exact checkRange_at step15943 (by omega) (by omega)
            · exact checkRange_at step15958 (by omega) (by omega)
          · by_cases cut15960 : i < 15960
            · exact checkRange_at step15959 (by omega) (by omega)
            · exact checkRange_at step15960 (by omega) (by omega)
      · by_cases cut15964 : i < 15964
        · by_cases cut15962 : i < 15962
          · exact checkRange_at step15961 (by omega) (by omega)
          · by_cases cut15963 : i < 15963
            · exact checkRange_at step15962 (by omega) (by omega)
            · exact checkRange_at step15963 (by omega) (by omega)
        · by_cases cut15967 : i < 15967
          · by_cases cut15965 : i < 15965
            · exact checkRange_at step15964 (by omega) (by omega)
            · exact checkRange_at step15965 (by omega) (by omega)
          · by_cases cut15969 : i < 15969
            · exact checkRange_at step15967 (by omega) (by omega)
            · exact checkRange_at step15969 (by omega) (by omega)
    · by_cases cut16138 : i < 16138
      · by_cases cut16011 : i < 16011
        · by_cases cut15999 : i < 15999
          · exact checkRange_at step15972 (by omega) (by omega)
          · by_cases cut16006 : i < 16006
            · exact checkRange_at step15999 (by omega) (by omega)
            · exact checkRange_at step16006 (by omega) (by omega)
        · by_cases cut16061 : i < 16061
          · by_cases cut16058 : i < 16058
            · exact checkRange_at step16011 (by omega) (by omega)
            · exact checkRange_at step16058 (by omega) (by omega)
          · by_cases cut16090 : i < 16090
            · exact checkRange_at step16061 (by omega) (by omega)
            · exact checkRange_at step16090 (by omega) (by omega)
      · by_cases cut16279 : i < 16279
        · by_cases cut16186 : i < 16186
          · exact checkRange_at step16138 (by omega) (by omega)
          · by_cases cut16234 : i < 16234
            · exact checkRange_at step16186 (by omega) (by omega)
            · exact checkRange_at step16234 (by omega) (by omega)
        · by_cases cut16281 : i < 16281
          · by_cases cut16280 : i < 16280
            · exact checkRange_at step16279 (by omega) (by omega)
            · exact checkRange_at step16280 (by omega) (by omega)
          · by_cases cut16282 : i < 16282
            · exact checkRange_at step16281 (by omega) (by omega)
            · exact checkRange_at step16282 (by omega) (by omega)

end FreezeTag.Disk.Boundary.Certified.N16
