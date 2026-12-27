import FreezeTag.Boundary.RelayModel
import FreezeTag.Boundary.Certified.N16.Program

namespace FreezeTag.Disk.Boundary.Certified.N16
open FreezeTag.Disk.Boundary.Certificate

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

private theorem step11417 : checkRange pool (compiledRelays 16) program 11417 3 = true := by
  decide +kernel

private theorem step11420 : checkRange pool (compiledRelays 16) program 11420 48 = true := by
  decide +kernel

private theorem step11468 : checkRange pool (compiledRelays 16) program 11468 40 = true := by
  decide +kernel

private theorem step11508 : checkRange pool (compiledRelays 16) program 11508 3 = true := by
  decide +kernel

private theorem step11511 : checkRange pool (compiledRelays 16) program 11511 5 = true := by
  decide +kernel

private theorem step11516 : checkRange pool (compiledRelays 16) program 11516 3 = true := by
  decide +kernel

private theorem step11519 : checkRange pool (compiledRelays 16) program 11519 28 = true := by
  decide +kernel

private theorem step11547 : checkRange pool (compiledRelays 16) program 11547 6 = true := by
  decide +kernel

private theorem step11553 : checkRange pool (compiledRelays 16) program 11553 17 = true := by
  decide +kernel

private theorem step11570 : checkRange pool (compiledRelays 16) program 11570 20 = true := by
  decide +kernel

private theorem step11590 : checkRange pool (compiledRelays 16) program 11590 45 = true := by
  decide +kernel

private theorem step11635 : checkRange pool (compiledRelays 16) program 11635 2 = true := by
  decide +kernel

private theorem step11637 : checkRange pool (compiledRelays 16) program 11637 2 = true := by
  decide +kernel

private theorem step11639 : checkRange pool (compiledRelays 16) program 11639 2 = true := by
  decide +kernel

private theorem step11641 : checkRange pool (compiledRelays 16) program 11641 4 = true := by
  decide +kernel

private theorem step11645 : checkRange pool (compiledRelays 16) program 11645 48 = true := by
  decide +kernel

private theorem step11693 : checkRange pool (compiledRelays 16) program 11693 4 = true := by
  decide +kernel

private theorem step11697 : checkRange pool (compiledRelays 16) program 11697 37 = true := by
  decide +kernel

private theorem step11734 : checkRange pool (compiledRelays 16) program 11734 39 = true := by
  decide +kernel

private theorem step11773 : checkRange pool (compiledRelays 16) program 11773 1 = true := by
  decide +kernel

private theorem step11774 : checkRange pool (compiledRelays 16) program 11774 2 = true := by
  decide +kernel

private theorem step11776 : checkRange pool (compiledRelays 16) program 11776 2 = true := by
  decide +kernel

private theorem step11778 : checkRange pool (compiledRelays 16) program 11778 3 = true := by
  decide +kernel

private theorem step11781 : checkRange pool (compiledRelays 16) program 11781 12 = true := by
  decide +kernel

private theorem step11793 : checkRange pool (compiledRelays 16) program 11793 45 = true := by
  decide +kernel

private theorem step11838 : checkRange pool (compiledRelays 16) program 11838 48 = true := by
  decide +kernel

private theorem step11886 : checkRange pool (compiledRelays 16) program 11886 48 = true := by
  decide +kernel

private theorem step11934 : checkRange pool (compiledRelays 16) program 11934 10 = true := by
  decide +kernel

private theorem step11944 : checkRange pool (compiledRelays 16) program 11944 2 = true := by
  decide +kernel

private theorem step11946 : checkRange pool (compiledRelays 16) program 11946 2 = true := by
  decide +kernel

private theorem step11948 : checkRange pool (compiledRelays 16) program 11948 2 = true := by
  decide +kernel

private theorem step11950 : checkRange pool (compiledRelays 16) program 11950 4 = true := by
  decide +kernel

private theorem step11954 : checkRange pool (compiledRelays 16) program 11954 27 = true := by
  decide +kernel

private theorem step11981 : checkRange pool (compiledRelays 16) program 11981 17 = true := by
  decide +kernel

private theorem step11998 : checkRange pool (compiledRelays 16) program 11998 4 = true := by
  decide +kernel

private theorem step12002 : checkRange pool (compiledRelays 16) program 12002 22 = true := by
  decide +kernel

private theorem step12024 : checkRange pool (compiledRelays 16) program 12024 4 = true := by
  decide +kernel

private theorem step12028 : checkRange pool (compiledRelays 16) program 12028 25 = true := by
  decide +kernel

private theorem step12053 : checkRange pool (compiledRelays 16) program 12053 22 = true := by
  decide +kernel

private theorem step12075 : checkRange pool (compiledRelays 16) program 12075 12 = true := by
  decide +kernel

private theorem step12087 : checkRange pool (compiledRelays 16) program 12087 6 = true := by
  decide +kernel

private theorem step12093 : checkRange pool (compiledRelays 16) program 12093 4 = true := by
  decide +kernel

private theorem step12097 : checkRange pool (compiledRelays 16) program 12097 32 = true := by
  decide +kernel

private theorem step12129 : checkRange pool (compiledRelays 16) program 12129 48 = true := by
  decide +kernel

private theorem step12177 : checkRange pool (compiledRelays 16) program 12177 29 = true := by
  decide +kernel

private theorem step12206 : checkRange pool (compiledRelays 16) program 12206 4 = true := by
  decide +kernel

private theorem step12210 : checkRange pool (compiledRelays 16) program 12210 6 = true := by
  decide +kernel

private theorem step12216 : checkRange pool (compiledRelays 16) program 12216 48 = true := by
  decide +kernel

private theorem step12264 : checkRange pool (compiledRelays 16) program 12264 48 = true := by
  decide +kernel

private theorem step12312 : checkRange pool (compiledRelays 16) program 12312 35 = true := by
  decide +kernel

private theorem step12347 : checkRange pool (compiledRelays 16) program 12347 1 = true := by
  decide +kernel

private theorem step12348 : checkRange pool (compiledRelays 16) program 12348 2 = true := by
  decide +kernel

private theorem step12350 : checkRange pool (compiledRelays 16) program 12350 2 = true := by
  decide +kernel

private theorem step12352 : checkRange pool (compiledRelays 16) program 12352 2 = true := by
  decide +kernel

private theorem step12354 : checkRange pool (compiledRelays 16) program 12354 4 = true := by
  decide +kernel

theorem valid11417 (i : ℕ) (lo : 11417 ≤ i) (hi : i < 12358) :
    valid pool (compiledRelays 16) program i = true := by
  by_cases cut11934 : i < 11934
  · by_cases cut11639 : i < 11639
    · by_cases cut11519 : i < 11519
      · by_cases cut11508 : i < 11508
        · by_cases cut11420 : i < 11420
          · exact checkRange_at step11417 (by omega) (by omega)
          · by_cases cut11468 : i < 11468
            · exact checkRange_at step11420 (by omega) (by omega)
            · exact checkRange_at step11468 (by omega) (by omega)
        · by_cases cut11511 : i < 11511
          · exact checkRange_at step11508 (by omega) (by omega)
          · by_cases cut11516 : i < 11516
            · exact checkRange_at step11511 (by omega) (by omega)
            · exact checkRange_at step11516 (by omega) (by omega)
      · by_cases cut11570 : i < 11570
        · by_cases cut11547 : i < 11547
          · exact checkRange_at step11519 (by omega) (by omega)
          · by_cases cut11553 : i < 11553
            · exact checkRange_at step11547 (by omega) (by omega)
            · exact checkRange_at step11553 (by omega) (by omega)
        · by_cases cut11635 : i < 11635
          · by_cases cut11590 : i < 11590
            · exact checkRange_at step11570 (by omega) (by omega)
            · exact checkRange_at step11590 (by omega) (by omega)
          · by_cases cut11637 : i < 11637
            · exact checkRange_at step11635 (by omega) (by omega)
            · exact checkRange_at step11637 (by omega) (by omega)
    · by_cases cut11774 : i < 11774
      · by_cases cut11693 : i < 11693
        · by_cases cut11641 : i < 11641
          · exact checkRange_at step11639 (by omega) (by omega)
          · by_cases cut11645 : i < 11645
            · exact checkRange_at step11641 (by omega) (by omega)
            · exact checkRange_at step11645 (by omega) (by omega)
        · by_cases cut11734 : i < 11734
          · by_cases cut11697 : i < 11697
            · exact checkRange_at step11693 (by omega) (by omega)
            · exact checkRange_at step11697 (by omega) (by omega)
          · by_cases cut11773 : i < 11773
            · exact checkRange_at step11734 (by omega) (by omega)
            · exact checkRange_at step11773 (by omega) (by omega)
      · by_cases cut11781 : i < 11781
        · by_cases cut11776 : i < 11776
          · exact checkRange_at step11774 (by omega) (by omega)
          · by_cases cut11778 : i < 11778
            · exact checkRange_at step11776 (by omega) (by omega)
            · exact checkRange_at step11778 (by omega) (by omega)
        · by_cases cut11838 : i < 11838
          · by_cases cut11793 : i < 11793
            · exact checkRange_at step11781 (by omega) (by omega)
            · exact checkRange_at step11793 (by omega) (by omega)
          · by_cases cut11886 : i < 11886
            · exact checkRange_at step11838 (by omega) (by omega)
            · exact checkRange_at step11886 (by omega) (by omega)
  · by_cases cut12093 : i < 12093
    · by_cases cut11998 : i < 11998
      · by_cases cut11948 : i < 11948
        · by_cases cut11944 : i < 11944
          · exact checkRange_at step11934 (by omega) (by omega)
          · by_cases cut11946 : i < 11946
            · exact checkRange_at step11944 (by omega) (by omega)
            · exact checkRange_at step11946 (by omega) (by omega)
        · by_cases cut11954 : i < 11954
          · by_cases cut11950 : i < 11950
            · exact checkRange_at step11948 (by omega) (by omega)
            · exact checkRange_at step11950 (by omega) (by omega)
          · by_cases cut11981 : i < 11981
            · exact checkRange_at step11954 (by omega) (by omega)
            · exact checkRange_at step11981 (by omega) (by omega)
      · by_cases cut12028 : i < 12028
        · by_cases cut12002 : i < 12002
          · exact checkRange_at step11998 (by omega) (by omega)
          · by_cases cut12024 : i < 12024
            · exact checkRange_at step12002 (by omega) (by omega)
            · exact checkRange_at step12024 (by omega) (by omega)
        · by_cases cut12075 : i < 12075
          · by_cases cut12053 : i < 12053
            · exact checkRange_at step12028 (by omega) (by omega)
            · exact checkRange_at step12053 (by omega) (by omega)
          · by_cases cut12087 : i < 12087
            · exact checkRange_at step12075 (by omega) (by omega)
            · exact checkRange_at step12087 (by omega) (by omega)
    · by_cases cut12264 : i < 12264
      · by_cases cut12177 : i < 12177
        · by_cases cut12097 : i < 12097
          · exact checkRange_at step12093 (by omega) (by omega)
          · by_cases cut12129 : i < 12129
            · exact checkRange_at step12097 (by omega) (by omega)
            · exact checkRange_at step12129 (by omega) (by omega)
        · by_cases cut12210 : i < 12210
          · by_cases cut12206 : i < 12206
            · exact checkRange_at step12177 (by omega) (by omega)
            · exact checkRange_at step12206 (by omega) (by omega)
          · by_cases cut12216 : i < 12216
            · exact checkRange_at step12210 (by omega) (by omega)
            · exact checkRange_at step12216 (by omega) (by omega)
      · by_cases cut12348 : i < 12348
        · by_cases cut12312 : i < 12312
          · exact checkRange_at step12264 (by omega) (by omega)
          · by_cases cut12347 : i < 12347
            · exact checkRange_at step12312 (by omega) (by omega)
            · exact checkRange_at step12347 (by omega) (by omega)
        · by_cases cut12352 : i < 12352
          · by_cases cut12350 : i < 12350
            · exact checkRange_at step12348 (by omega) (by omega)
            · exact checkRange_at step12350 (by omega) (by omega)
          · by_cases cut12354 : i < 12354
            · exact checkRange_at step12352 (by omega) (by omega)
            · exact checkRange_at step12354 (by omega) (by omega)

end FreezeTag.Disk.Boundary.Certified.N16
