import FreezeTag.Boundary.RelayModel
import FreezeTag.Boundary.Certified.N16.Program

namespace FreezeTag.Disk.Boundary.Certified.N16
open FreezeTag.Disk.Boundary.Certificate

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

private theorem step20865 : checkRange pool (compiledRelays 16) program 20865 48 = true := by
  decide +kernel

private theorem step20913 : checkRange pool (compiledRelays 16) program 20913 14 = true := by
  decide +kernel

private theorem step20927 : checkRange pool (compiledRelays 16) program 20927 4 = true := by
  decide +kernel

private theorem step20931 : checkRange pool (compiledRelays 16) program 20931 16 = true := by
  decide +kernel

private theorem step20947 : checkRange pool (compiledRelays 16) program 20947 14 = true := by
  decide +kernel

private theorem step20961 : checkRange pool (compiledRelays 16) program 20961 4 = true := by
  decide +kernel

private theorem step20965 : checkRange pool (compiledRelays 16) program 20965 6 = true := by
  decide +kernel

private theorem step20971 : checkRange pool (compiledRelays 16) program 20971 26 = true := by
  decide +kernel

private theorem step20997 : checkRange pool (compiledRelays 16) program 20997 48 = true := by
  decide +kernel

private theorem step21045 : checkRange pool (compiledRelays 16) program 21045 48 = true := by
  decide +kernel

private theorem step21093 : checkRange pool (compiledRelays 16) program 21093 48 = true := by
  decide +kernel

private theorem step21141 : checkRange pool (compiledRelays 16) program 21141 48 = true := by
  decide +kernel

private theorem step21189 : checkRange pool (compiledRelays 16) program 21189 48 = true := by
  decide +kernel

private theorem step21237 : checkRange pool (compiledRelays 16) program 21237 37 = true := by
  decide +kernel

private theorem step21274 : checkRange pool (compiledRelays 16) program 21274 3 = true := by
  decide +kernel

private theorem step21277 : checkRange pool (compiledRelays 16) program 21277 16 = true := by
  decide +kernel

private theorem step21293 : checkRange pool (compiledRelays 16) program 21293 28 = true := by
  decide +kernel

private theorem step21321 : checkRange pool (compiledRelays 16) program 21321 3 = true := by
  decide +kernel

private theorem step21324 : checkRange pool (compiledRelays 16) program 21324 13 = true := by
  decide +kernel

private theorem step21337 : checkRange pool (compiledRelays 16) program 21337 48 = true := by
  decide +kernel

private theorem step21385 : checkRange pool (compiledRelays 16) program 21385 48 = true := by
  decide +kernel

private theorem step21433 : checkRange pool (compiledRelays 16) program 21433 48 = true := by
  decide +kernel

private theorem step21481 : checkRange pool (compiledRelays 16) program 21481 48 = true := by
  decide +kernel

private theorem step21529 : checkRange pool (compiledRelays 16) program 21529 48 = true := by
  decide +kernel

private theorem step21577 : checkRange pool (compiledRelays 16) program 21577 13 = true := by
  decide +kernel

private theorem step21590 : checkRange pool (compiledRelays 16) program 21590 4 = true := by
  decide +kernel

private theorem step21594 : checkRange pool (compiledRelays 16) program 21594 41 = true := by
  decide +kernel

private theorem step21635 : checkRange pool (compiledRelays 16) program 21635 3 = true := by
  decide +kernel

private theorem step21638 : checkRange pool (compiledRelays 16) program 21638 15 = true := by
  decide +kernel

private theorem step21653 : checkRange pool (compiledRelays 16) program 21653 27 = true := by
  decide +kernel

private theorem step21680 : checkRange pool (compiledRelays 16) program 21680 25 = true := by
  decide +kernel

private theorem step21705 : checkRange pool (compiledRelays 16) program 21705 10 = true := by
  decide +kernel

private theorem step21715 : checkRange pool (compiledRelays 16) program 21715 2 = true := by
  decide +kernel

private theorem step21717 : checkRange pool (compiledRelays 16) program 21717 3 = true := by
  decide +kernel

private theorem step21720 : checkRange pool (compiledRelays 16) program 21720 48 = true := by
  decide +kernel

private theorem step21768 : checkRange pool (compiledRelays 16) program 21768 48 = true := by
  decide +kernel

private theorem step21816 : checkRange pool (compiledRelays 16) program 21816 39 = true := by
  decide +kernel

private theorem step21855 : checkRange pool (compiledRelays 16) program 21855 33 = true := by
  decide +kernel

private theorem step21888 : checkRange pool (compiledRelays 16) program 21888 10 = true := by
  decide +kernel

private theorem step21898 : checkRange pool (compiledRelays 16) program 21898 3 = true := by
  decide +kernel

private theorem step21901 : checkRange pool (compiledRelays 16) program 21901 1 = true := by
  decide +kernel

private theorem step21902 : checkRange pool (compiledRelays 16) program 21902 5 = true := by
  decide +kernel

private theorem step21907 : checkRange pool (compiledRelays 16) program 21907 48 = true := by
  decide +kernel

private theorem step21955 : checkRange pool (compiledRelays 16) program 21955 48 = true := by
  decide +kernel

private theorem step22003 : checkRange pool (compiledRelays 16) program 22003 48 = true := by
  decide +kernel

private theorem step22051 : checkRange pool (compiledRelays 16) program 22051 9 = true := by
  decide +kernel

private theorem step22060 : checkRange pool (compiledRelays 16) program 22060 11 = true := by
  decide +kernel

private theorem step22071 : checkRange pool (compiledRelays 16) program 22071 36 = true := by
  decide +kernel

private theorem step22107 : checkRange pool (compiledRelays 16) program 22107 48 = true := by
  decide +kernel

private theorem step22155 : checkRange pool (compiledRelays 16) program 22155 19 = true := by
  decide +kernel

theorem valid20865 (i : ℕ) (lo : 20865 ≤ i) (hi : i < 22174) :
    valid pool (compiledRelays 16) program i = true := by
  by_cases cut21590 : i < 21590
  · by_cases cut21189 : i < 21189
    · by_cases cut20965 : i < 20965
      · by_cases cut20931 : i < 20931
        · by_cases cut20913 : i < 20913
          · exact checkRange_at step20865 (by omega) (by omega)
          · by_cases cut20927 : i < 20927
            · exact checkRange_at step20913 (by omega) (by omega)
            · exact checkRange_at step20927 (by omega) (by omega)
        · by_cases cut20947 : i < 20947
          · exact checkRange_at step20931 (by omega) (by omega)
          · by_cases cut20961 : i < 20961
            · exact checkRange_at step20947 (by omega) (by omega)
            · exact checkRange_at step20961 (by omega) (by omega)
      · by_cases cut21045 : i < 21045
        · by_cases cut20971 : i < 20971
          · exact checkRange_at step20965 (by omega) (by omega)
          · by_cases cut20997 : i < 20997
            · exact checkRange_at step20971 (by omega) (by omega)
            · exact checkRange_at step20997 (by omega) (by omega)
        · by_cases cut21093 : i < 21093
          · exact checkRange_at step21045 (by omega) (by omega)
          · by_cases cut21141 : i < 21141
            · exact checkRange_at step21093 (by omega) (by omega)
            · exact checkRange_at step21141 (by omega) (by omega)
    · by_cases cut21324 : i < 21324
      · by_cases cut21277 : i < 21277
        · by_cases cut21237 : i < 21237
          · exact checkRange_at step21189 (by omega) (by omega)
          · by_cases cut21274 : i < 21274
            · exact checkRange_at step21237 (by omega) (by omega)
            · exact checkRange_at step21274 (by omega) (by omega)
        · by_cases cut21293 : i < 21293
          · exact checkRange_at step21277 (by omega) (by omega)
          · by_cases cut21321 : i < 21321
            · exact checkRange_at step21293 (by omega) (by omega)
            · exact checkRange_at step21321 (by omega) (by omega)
      · by_cases cut21433 : i < 21433
        · by_cases cut21337 : i < 21337
          · exact checkRange_at step21324 (by omega) (by omega)
          · by_cases cut21385 : i < 21385
            · exact checkRange_at step21337 (by omega) (by omega)
            · exact checkRange_at step21385 (by omega) (by omega)
        · by_cases cut21529 : i < 21529
          · by_cases cut21481 : i < 21481
            · exact checkRange_at step21433 (by omega) (by omega)
            · exact checkRange_at step21481 (by omega) (by omega)
          · by_cases cut21577 : i < 21577
            · exact checkRange_at step21529 (by omega) (by omega)
            · exact checkRange_at step21577 (by omega) (by omega)
  · by_cases cut21855 : i < 21855
    · by_cases cut21705 : i < 21705
      · by_cases cut21638 : i < 21638
        · by_cases cut21594 : i < 21594
          · exact checkRange_at step21590 (by omega) (by omega)
          · by_cases cut21635 : i < 21635
            · exact checkRange_at step21594 (by omega) (by omega)
            · exact checkRange_at step21635 (by omega) (by omega)
        · by_cases cut21653 : i < 21653
          · exact checkRange_at step21638 (by omega) (by omega)
          · by_cases cut21680 : i < 21680
            · exact checkRange_at step21653 (by omega) (by omega)
            · exact checkRange_at step21680 (by omega) (by omega)
      · by_cases cut21720 : i < 21720
        · by_cases cut21715 : i < 21715
          · exact checkRange_at step21705 (by omega) (by omega)
          · by_cases cut21717 : i < 21717
            · exact checkRange_at step21715 (by omega) (by omega)
            · exact checkRange_at step21717 (by omega) (by omega)
        · by_cases cut21768 : i < 21768
          · exact checkRange_at step21720 (by omega) (by omega)
          · by_cases cut21816 : i < 21816
            · exact checkRange_at step21768 (by omega) (by omega)
            · exact checkRange_at step21816 (by omega) (by omega)
    · by_cases cut21955 : i < 21955
      · by_cases cut21901 : i < 21901
        · by_cases cut21888 : i < 21888
          · exact checkRange_at step21855 (by omega) (by omega)
          · by_cases cut21898 : i < 21898
            · exact checkRange_at step21888 (by omega) (by omega)
            · exact checkRange_at step21898 (by omega) (by omega)
        · by_cases cut21902 : i < 21902
          · exact checkRange_at step21901 (by omega) (by omega)
          · by_cases cut21907 : i < 21907
            · exact checkRange_at step21902 (by omega) (by omega)
            · exact checkRange_at step21907 (by omega) (by omega)
      · by_cases cut22060 : i < 22060
        · by_cases cut22003 : i < 22003
          · exact checkRange_at step21955 (by omega) (by omega)
          · by_cases cut22051 : i < 22051
            · exact checkRange_at step22003 (by omega) (by omega)
            · exact checkRange_at step22051 (by omega) (by omega)
        · by_cases cut22107 : i < 22107
          · by_cases cut22071 : i < 22071
            · exact checkRange_at step22060 (by omega) (by omega)
            · exact checkRange_at step22071 (by omega) (by omega)
          · by_cases cut22155 : i < 22155
            · exact checkRange_at step22107 (by omega) (by omega)
            · exact checkRange_at step22155 (by omega) (by omega)

end FreezeTag.Disk.Boundary.Certified.N16
