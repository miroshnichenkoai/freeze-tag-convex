import FreezeTag.Boundary.SourceLookup
import FreezeTag.Boundary.Certified.N16.Program

namespace FreezeTag.Disk.Boundary.Certified.N16
open FreezeTag.Disk.Boundary.Certificate

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

private theorem step5280 : sourceRange pool 16 program 5280 240 = true := by
  decide +kernel

private theorem step5520 : sourceRange pool 16 program 5520 240 = true := by
  decide +kernel

private theorem step5760 : sourceRange pool 16 program 5760 240 = true := by
  decide +kernel

private theorem step6000 : sourceRange pool 16 program 6000 240 = true := by
  decide +kernel

private theorem step6240 : sourceRange pool 16 program 6240 144 = true := by
  decide +kernel

private theorem step6384 : checkRange pool (compiledRelays 16) program 6384 48 = true := by
  decide +kernel

private theorem step6432 : checkRange pool (compiledRelays 16) program 6432 48 = true := by
  decide +kernel

private theorem step6480 : checkRange pool (compiledRelays 16) program 6480 48 = true := by
  decide +kernel

private theorem step6528 : checkRange pool (compiledRelays 16) program 6528 48 = true := by
  decide +kernel

private theorem step6576 : checkRange pool (compiledRelays 16) program 6576 48 = true := by
  decide +kernel

private theorem step6624 : checkRange pool (compiledRelays 16) program 6624 48 = true := by
  decide +kernel

private theorem step6672 : checkRange pool (compiledRelays 16) program 6672 48 = true := by
  decide +kernel

private theorem step6720 : checkRange pool (compiledRelays 16) program 6720 48 = true := by
  decide +kernel

private theorem step6768 : checkRange pool (compiledRelays 16) program 6768 48 = true := by
  decide +kernel

private theorem step6816 : checkRange pool (compiledRelays 16) program 6816 48 = true := by
  decide +kernel

private theorem step6864 : checkRange pool (compiledRelays 16) program 6864 48 = true := by
  decide +kernel

private theorem step6912 : checkRange pool (compiledRelays 16) program 6912 48 = true := by
  decide +kernel

private theorem step6960 : checkRange pool (compiledRelays 16) program 6960 48 = true := by
  decide +kernel

private theorem step7008 : checkRange pool (compiledRelays 16) program 7008 48 = true := by
  decide +kernel

private theorem step7056 : checkRange pool (compiledRelays 16) program 7056 48 = true := by
  decide +kernel

private theorem step7104 : checkRange pool (compiledRelays 16) program 7104 48 = true := by
  decide +kernel

private theorem step7152 : checkRange pool (compiledRelays 16) program 7152 48 = true := by
  decide +kernel

private theorem step7200 : checkRange pool (compiledRelays 16) program 7200 48 = true := by
  decide +kernel

private theorem step7248 : checkRange pool (compiledRelays 16) program 7248 48 = true := by
  decide +kernel

private theorem step7296 : checkRange pool (compiledRelays 16) program 7296 48 = true := by
  decide +kernel

private theorem step7344 : checkRange pool (compiledRelays 16) program 7344 48 = true := by
  decide +kernel

private theorem step7392 : checkRange pool (compiledRelays 16) program 7392 48 = true := by
  decide +kernel

private theorem step7440 : checkRange pool (compiledRelays 16) program 7440 48 = true := by
  decide +kernel

private theorem step7488 : checkRange pool (compiledRelays 16) program 7488 48 = true := by
  decide +kernel

private theorem step7536 : checkRange pool (compiledRelays 16) program 7536 48 = true := by
  decide +kernel

private theorem step7584 : checkRange pool (compiledRelays 16) program 7584 48 = true := by
  decide +kernel

private theorem step7632 : checkRange pool (compiledRelays 16) program 7632 48 = true := by
  decide +kernel

private theorem step7680 : checkRange pool (compiledRelays 16) program 7680 48 = true := by
  decide +kernel

private theorem step7728 : checkRange pool (compiledRelays 16) program 7728 48 = true := by
  decide +kernel

private theorem step7776 : checkRange pool (compiledRelays 16) program 7776 48 = true := by
  decide +kernel

private theorem step7824 : checkRange pool (compiledRelays 16) program 7824 48 = true := by
  decide +kernel

private theorem step7872 : checkRange pool (compiledRelays 16) program 7872 48 = true := by
  decide +kernel

theorem valid5280 (i : ℕ) (lo : 5280 ≤ i) (hi : i < 7920) :
    valid pool (compiledRelays 16) program i = true := by
  by_cases cut7008 : i < 7008
  · by_cases cut6576 : i < 6576
    · by_cases cut6240 : i < 6240
      · by_cases cut5760 : i < 5760
        · by_cases cut5520 : i < 5520
          · exact sourceRange_at step5280 (by omega) (by omega)
          · exact sourceRange_at step5520 (by omega) (by omega)
        · by_cases cut6000 : i < 6000
          · exact sourceRange_at step5760 (by omega) (by omega)
          · exact sourceRange_at step6000 (by omega) (by omega)
      · by_cases cut6432 : i < 6432
        · by_cases cut6384 : i < 6384
          · exact sourceRange_at step6240 (by omega) (by omega)
          · exact checkRange_at step6384 (by omega) (by omega)
        · by_cases cut6480 : i < 6480
          · exact checkRange_at step6432 (by omega) (by omega)
          · by_cases cut6528 : i < 6528
            · exact checkRange_at step6480 (by omega) (by omega)
            · exact checkRange_at step6528 (by omega) (by omega)
    · by_cases cut6768 : i < 6768
      · by_cases cut6672 : i < 6672
        · by_cases cut6624 : i < 6624
          · exact checkRange_at step6576 (by omega) (by omega)
          · exact checkRange_at step6624 (by omega) (by omega)
        · by_cases cut6720 : i < 6720
          · exact checkRange_at step6672 (by omega) (by omega)
          · exact checkRange_at step6720 (by omega) (by omega)
      · by_cases cut6864 : i < 6864
        · by_cases cut6816 : i < 6816
          · exact checkRange_at step6768 (by omega) (by omega)
          · exact checkRange_at step6816 (by omega) (by omega)
        · by_cases cut6912 : i < 6912
          · exact checkRange_at step6864 (by omega) (by omega)
          · by_cases cut6960 : i < 6960
            · exact checkRange_at step6912 (by omega) (by omega)
            · exact checkRange_at step6960 (by omega) (by omega)
  · by_cases cut7440 : i < 7440
    · by_cases cut7200 : i < 7200
      · by_cases cut7104 : i < 7104
        · by_cases cut7056 : i < 7056
          · exact checkRange_at step7008 (by omega) (by omega)
          · exact checkRange_at step7056 (by omega) (by omega)
        · by_cases cut7152 : i < 7152
          · exact checkRange_at step7104 (by omega) (by omega)
          · exact checkRange_at step7152 (by omega) (by omega)
      · by_cases cut7296 : i < 7296
        · by_cases cut7248 : i < 7248
          · exact checkRange_at step7200 (by omega) (by omega)
          · exact checkRange_at step7248 (by omega) (by omega)
        · by_cases cut7344 : i < 7344
          · exact checkRange_at step7296 (by omega) (by omega)
          · by_cases cut7392 : i < 7392
            · exact checkRange_at step7344 (by omega) (by omega)
            · exact checkRange_at step7392 (by omega) (by omega)
    · by_cases cut7680 : i < 7680
      · by_cases cut7536 : i < 7536
        · by_cases cut7488 : i < 7488
          · exact checkRange_at step7440 (by omega) (by omega)
          · exact checkRange_at step7488 (by omega) (by omega)
        · by_cases cut7584 : i < 7584
          · exact checkRange_at step7536 (by omega) (by omega)
          · by_cases cut7632 : i < 7632
            · exact checkRange_at step7584 (by omega) (by omega)
            · exact checkRange_at step7632 (by omega) (by omega)
      · by_cases cut7776 : i < 7776
        · by_cases cut7728 : i < 7728
          · exact checkRange_at step7680 (by omega) (by omega)
          · exact checkRange_at step7728 (by omega) (by omega)
        · by_cases cut7824 : i < 7824
          · exact checkRange_at step7776 (by omega) (by omega)
          · by_cases cut7872 : i < 7872
            · exact checkRange_at step7824 (by omega) (by omega)
            · exact checkRange_at step7872 (by omega) (by omega)

end FreezeTag.Disk.Boundary.Certified.N16
