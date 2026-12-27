import FreezeTag.Boundary.SourceLookup
import FreezeTag.Boundary.Certified.N14.Program

namespace FreezeTag.Disk.Boundary.Certified.N14
open FreezeTag.Disk.Boundary.Certificate

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

private theorem step10560 : sourceRange pool 14 program 10560 240 = true := by
  decide +kernel

private theorem step10800 : sourceRange pool 14 program 10800 240 = true := by
  decide +kernel

private theorem step11040 : sourceRange pool 14 program 11040 240 = true := by
  decide +kernel

private theorem step11280 : checkRange pool (compiledRelays 14) program 11280 48 = true := by
  decide +kernel

private theorem step11328 : checkRange pool (compiledRelays 14) program 11328 48 = true := by
  decide +kernel

private theorem step11376 : checkRange pool (compiledRelays 14) program 11376 48 = true := by
  decide +kernel

private theorem step11424 : checkRange pool (compiledRelays 14) program 11424 48 = true := by
  decide +kernel

private theorem step11472 : checkRange pool (compiledRelays 14) program 11472 48 = true := by
  decide +kernel

private theorem step11520 : checkRange pool (compiledRelays 14) program 11520 48 = true := by
  decide +kernel

private theorem step11568 : checkRange pool (compiledRelays 14) program 11568 48 = true := by
  decide +kernel

private theorem step11616 : checkRange pool (compiledRelays 14) program 11616 48 = true := by
  decide +kernel

private theorem step11664 : checkRange pool (compiledRelays 14) program 11664 48 = true := by
  decide +kernel

private theorem step11712 : checkRange pool (compiledRelays 14) program 11712 48 = true := by
  decide +kernel

private theorem step11760 : checkRange pool (compiledRelays 14) program 11760 48 = true := by
  decide +kernel

private theorem step11808 : checkRange pool (compiledRelays 14) program 11808 48 = true := by
  decide +kernel

private theorem step11856 : checkRange pool (compiledRelays 14) program 11856 48 = true := by
  decide +kernel

private theorem step11904 : checkRange pool (compiledRelays 14) program 11904 48 = true := by
  decide +kernel

private theorem step11952 : checkRange pool (compiledRelays 14) program 11952 48 = true := by
  decide +kernel

private theorem step12000 : checkRange pool (compiledRelays 14) program 12000 48 = true := by
  decide +kernel

private theorem step12048 : checkRange pool (compiledRelays 14) program 12048 48 = true := by
  decide +kernel

private theorem step12096 : checkRange pool (compiledRelays 14) program 12096 48 = true := by
  decide +kernel

private theorem step12144 : checkRange pool (compiledRelays 14) program 12144 48 = true := by
  decide +kernel

private theorem step12192 : checkRange pool (compiledRelays 14) program 12192 48 = true := by
  decide +kernel

private theorem step12240 : checkRange pool (compiledRelays 14) program 12240 48 = true := by
  decide +kernel

private theorem step12288 : checkRange pool (compiledRelays 14) program 12288 48 = true := by
  decide +kernel

private theorem step12336 : checkRange pool (compiledRelays 14) program 12336 48 = true := by
  decide +kernel

private theorem step12384 : checkRange pool (compiledRelays 14) program 12384 48 = true := by
  decide +kernel

private theorem step12432 : checkRange pool (compiledRelays 14) program 12432 48 = true := by
  decide +kernel

private theorem step12480 : checkRange pool (compiledRelays 14) program 12480 48 = true := by
  decide +kernel

private theorem step12528 : checkRange pool (compiledRelays 14) program 12528 48 = true := by
  decide +kernel

private theorem step12576 : checkRange pool (compiledRelays 14) program 12576 48 = true := by
  decide +kernel

private theorem step12624 : checkRange pool (compiledRelays 14) program 12624 48 = true := by
  decide +kernel

private theorem step12672 : checkRange pool (compiledRelays 14) program 12672 48 = true := by
  decide +kernel

private theorem step12720 : checkRange pool (compiledRelays 14) program 12720 48 = true := by
  decide +kernel

private theorem step12768 : checkRange pool (compiledRelays 14) program 12768 48 = true := by
  decide +kernel

private theorem step12816 : checkRange pool (compiledRelays 14) program 12816 48 = true := by
  decide +kernel

private theorem step12864 : checkRange pool (compiledRelays 14) program 12864 48 = true := by
  decide +kernel

private theorem step12912 : checkRange pool (compiledRelays 14) program 12912 48 = true := by
  decide +kernel

private theorem step12960 : checkRange pool (compiledRelays 14) program 12960 48 = true := by
  decide +kernel

private theorem step13008 : checkRange pool (compiledRelays 14) program 13008 48 = true := by
  decide +kernel

private theorem step13056 : checkRange pool (compiledRelays 14) program 13056 48 = true := by
  decide +kernel

private theorem step13104 : checkRange pool (compiledRelays 14) program 13104 48 = true := by
  decide +kernel

private theorem step13152 : checkRange pool (compiledRelays 14) program 13152 48 = true := by
  decide +kernel

theorem valid10560 (i : ℕ) (lo : 10560 ≤ i) (hi : i < 13200) :
    valid pool (compiledRelays 14) program i = true := by
  by_cases cut12144 : i < 12144
  · by_cases cut11616 : i < 11616
    · by_cases cut11376 : i < 11376
      · by_cases cut11040 : i < 11040
        · by_cases cut10800 : i < 10800
          · exact sourceRange_at step10560 (by omega) (by omega)
          · exact sourceRange_at step10800 (by omega) (by omega)
        · by_cases cut11280 : i < 11280
          · exact sourceRange_at step11040 (by omega) (by omega)
          · by_cases cut11328 : i < 11328
            · exact checkRange_at step11280 (by omega) (by omega)
            · exact checkRange_at step11328 (by omega) (by omega)
      · by_cases cut11472 : i < 11472
        · by_cases cut11424 : i < 11424
          · exact checkRange_at step11376 (by omega) (by omega)
          · exact checkRange_at step11424 (by omega) (by omega)
        · by_cases cut11520 : i < 11520
          · exact checkRange_at step11472 (by omega) (by omega)
          · by_cases cut11568 : i < 11568
            · exact checkRange_at step11520 (by omega) (by omega)
            · exact checkRange_at step11568 (by omega) (by omega)
    · by_cases cut11856 : i < 11856
      · by_cases cut11712 : i < 11712
        · by_cases cut11664 : i < 11664
          · exact checkRange_at step11616 (by omega) (by omega)
          · exact checkRange_at step11664 (by omega) (by omega)
        · by_cases cut11760 : i < 11760
          · exact checkRange_at step11712 (by omega) (by omega)
          · by_cases cut11808 : i < 11808
            · exact checkRange_at step11760 (by omega) (by omega)
            · exact checkRange_at step11808 (by omega) (by omega)
      · by_cases cut12000 : i < 12000
        · by_cases cut11904 : i < 11904
          · exact checkRange_at step11856 (by omega) (by omega)
          · by_cases cut11952 : i < 11952
            · exact checkRange_at step11904 (by omega) (by omega)
            · exact checkRange_at step11952 (by omega) (by omega)
        · by_cases cut12048 : i < 12048
          · exact checkRange_at step12000 (by omega) (by omega)
          · by_cases cut12096 : i < 12096
            · exact checkRange_at step12048 (by omega) (by omega)
            · exact checkRange_at step12096 (by omega) (by omega)
  · by_cases cut12672 : i < 12672
    · by_cases cut12384 : i < 12384
      · by_cases cut12240 : i < 12240
        · by_cases cut12192 : i < 12192
          · exact checkRange_at step12144 (by omega) (by omega)
          · exact checkRange_at step12192 (by omega) (by omega)
        · by_cases cut12288 : i < 12288
          · exact checkRange_at step12240 (by omega) (by omega)
          · by_cases cut12336 : i < 12336
            · exact checkRange_at step12288 (by omega) (by omega)
            · exact checkRange_at step12336 (by omega) (by omega)
      · by_cases cut12528 : i < 12528
        · by_cases cut12432 : i < 12432
          · exact checkRange_at step12384 (by omega) (by omega)
          · by_cases cut12480 : i < 12480
            · exact checkRange_at step12432 (by omega) (by omega)
            · exact checkRange_at step12480 (by omega) (by omega)
        · by_cases cut12576 : i < 12576
          · exact checkRange_at step12528 (by omega) (by omega)
          · by_cases cut12624 : i < 12624
            · exact checkRange_at step12576 (by omega) (by omega)
            · exact checkRange_at step12624 (by omega) (by omega)
    · by_cases cut12912 : i < 12912
      · by_cases cut12768 : i < 12768
        · by_cases cut12720 : i < 12720
          · exact checkRange_at step12672 (by omega) (by omega)
          · exact checkRange_at step12720 (by omega) (by omega)
        · by_cases cut12816 : i < 12816
          · exact checkRange_at step12768 (by omega) (by omega)
          · by_cases cut12864 : i < 12864
            · exact checkRange_at step12816 (by omega) (by omega)
            · exact checkRange_at step12864 (by omega) (by omega)
      · by_cases cut13056 : i < 13056
        · by_cases cut12960 : i < 12960
          · exact checkRange_at step12912 (by omega) (by omega)
          · by_cases cut13008 : i < 13008
            · exact checkRange_at step12960 (by omega) (by omega)
            · exact checkRange_at step13008 (by omega) (by omega)
        · by_cases cut13104 : i < 13104
          · exact checkRange_at step13056 (by omega) (by omega)
          · by_cases cut13152 : i < 13152
            · exact checkRange_at step13104 (by omega) (by omega)
            · exact checkRange_at step13152 (by omega) (by omega)

end FreezeTag.Disk.Boundary.Certified.N14
