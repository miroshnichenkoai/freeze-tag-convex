import FreezeTag.Boundary.Certificate
import FreezeTag.Boundary.Certified.N12.Program

namespace FreezeTag.Disk.Boundary.Certified.N12
open FreezeTag.Disk.Boundary.Certificate

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

private theorem step5280 : checkRange pool (compiled 12) program 5280 48 = true := by
  decide +kernel

private theorem step5328 : checkRange pool (compiled 12) program 5328 48 = true := by
  decide +kernel

private theorem step5376 : checkRange pool (compiled 12) program 5376 48 = true := by
  decide +kernel

private theorem step5424 : checkRange pool (compiled 12) program 5424 48 = true := by
  decide +kernel

private theorem step5472 : checkRange pool (compiled 12) program 5472 48 = true := by
  decide +kernel

private theorem step5520 : checkRange pool (compiled 12) program 5520 48 = true := by
  decide +kernel

private theorem step5568 : checkRange pool (compiled 12) program 5568 48 = true := by
  decide +kernel

private theorem step5616 : checkRange pool (compiled 12) program 5616 48 = true := by
  decide +kernel

private theorem step5664 : checkRange pool (compiled 12) program 5664 48 = true := by
  decide +kernel

private theorem step5712 : checkRange pool (compiled 12) program 5712 48 = true := by
  decide +kernel

private theorem step5760 : checkRange pool (compiled 12) program 5760 48 = true := by
  decide +kernel

private theorem step5808 : checkRange pool (compiled 12) program 5808 48 = true := by
  decide +kernel

private theorem step5856 : checkRange pool (compiled 12) program 5856 48 = true := by
  decide +kernel

private theorem step5904 : checkRange pool (compiled 12) program 5904 48 = true := by
  decide +kernel

private theorem step5952 : checkRange pool (compiled 12) program 5952 48 = true := by
  decide +kernel

private theorem step6000 : checkRange pool (compiled 12) program 6000 48 = true := by
  decide +kernel

private theorem step6048 : checkRange pool (compiled 12) program 6048 48 = true := by
  decide +kernel

private theorem step6096 : checkRange pool (compiled 12) program 6096 48 = true := by
  decide +kernel

private theorem step6144 : checkRange pool (compiled 12) program 6144 48 = true := by
  decide +kernel

private theorem step6192 : checkRange pool (compiled 12) program 6192 48 = true := by
  decide +kernel

private theorem step6240 : checkRange pool (compiled 12) program 6240 48 = true := by
  decide +kernel

private theorem step6288 : checkRange pool (compiled 12) program 6288 48 = true := by
  decide +kernel

private theorem step6336 : checkRange pool (compiled 12) program 6336 48 = true := by
  decide +kernel

private theorem step6384 : checkRange pool (compiled 12) program 6384 48 = true := by
  decide +kernel

private theorem step6432 : checkRange pool (compiled 12) program 6432 48 = true := by
  decide +kernel

private theorem step6480 : checkRange pool (compiled 12) program 6480 48 = true := by
  decide +kernel

private theorem step6528 : checkRange pool (compiled 12) program 6528 48 = true := by
  decide +kernel

private theorem step6576 : checkRange pool (compiled 12) program 6576 48 = true := by
  decide +kernel

private theorem step6624 : checkRange pool (compiled 12) program 6624 48 = true := by
  decide +kernel

private theorem step6672 : checkRange pool (compiled 12) program 6672 48 = true := by
  decide +kernel

private theorem step6720 : checkRange pool (compiled 12) program 6720 48 = true := by
  decide +kernel

private theorem step6768 : checkRange pool (compiled 12) program 6768 48 = true := by
  decide +kernel

private theorem step6816 : checkRange pool (compiled 12) program 6816 48 = true := by
  decide +kernel

private theorem step6864 : checkRange pool (compiled 12) program 6864 48 = true := by
  decide +kernel

private theorem step6912 : checkRange pool (compiled 12) program 6912 48 = true := by
  decide +kernel

private theorem step6960 : checkRange pool (compiled 12) program 6960 48 = true := by
  decide +kernel

private theorem step7008 : checkRange pool (compiled 12) program 7008 48 = true := by
  decide +kernel

private theorem step7056 : checkRange pool (compiled 12) program 7056 48 = true := by
  decide +kernel

private theorem step7104 : checkRange pool (compiled 12) program 7104 48 = true := by
  decide +kernel

private theorem step7152 : checkRange pool (compiled 12) program 7152 48 = true := by
  decide +kernel

private theorem step7200 : checkRange pool (compiled 12) program 7200 48 = true := by
  decide +kernel

private theorem step7248 : checkRange pool (compiled 12) program 7248 48 = true := by
  decide +kernel

private theorem step7296 : checkRange pool (compiled 12) program 7296 48 = true := by
  decide +kernel

private theorem step7344 : checkRange pool (compiled 12) program 7344 48 = true := by
  decide +kernel

private theorem step7392 : checkRange pool (compiled 12) program 7392 48 = true := by
  decide +kernel

private theorem step7440 : checkRange pool (compiled 12) program 7440 48 = true := by
  decide +kernel

private theorem step7488 : checkRange pool (compiled 12) program 7488 48 = true := by
  decide +kernel

private theorem step7536 : checkRange pool (compiled 12) program 7536 48 = true := by
  decide +kernel

private theorem step7584 : checkRange pool (compiled 12) program 7584 48 = true := by
  decide +kernel

private theorem step7632 : checkRange pool (compiled 12) program 7632 48 = true := by
  decide +kernel

private theorem step7680 : checkRange pool (compiled 12) program 7680 48 = true := by
  decide +kernel

private theorem step7728 : checkRange pool (compiled 12) program 7728 48 = true := by
  decide +kernel

private theorem step7776 : checkRange pool (compiled 12) program 7776 48 = true := by
  decide +kernel

private theorem step7824 : checkRange pool (compiled 12) program 7824 48 = true := by
  decide +kernel

private theorem step7872 : checkRange pool (compiled 12) program 7872 48 = true := by
  decide +kernel

theorem valid5280 (i : ℕ) (lo : 5280 ≤ i) (hi : i < 7920) :
    valid pool (compiled 12) program i = true := by
  by_cases cut6576 : i < 6576
  · by_cases cut5904 : i < 5904
    · by_cases cut5568 : i < 5568
      · by_cases cut5424 : i < 5424
        · by_cases cut5328 : i < 5328
          · exact checkRange_at step5280 (by omega) (by omega)
          · by_cases cut5376 : i < 5376
            · exact checkRange_at step5328 (by omega) (by omega)
            · exact checkRange_at step5376 (by omega) (by omega)
        · by_cases cut5472 : i < 5472
          · exact checkRange_at step5424 (by omega) (by omega)
          · by_cases cut5520 : i < 5520
            · exact checkRange_at step5472 (by omega) (by omega)
            · exact checkRange_at step5520 (by omega) (by omega)
      · by_cases cut5712 : i < 5712
        · by_cases cut5616 : i < 5616
          · exact checkRange_at step5568 (by omega) (by omega)
          · by_cases cut5664 : i < 5664
            · exact checkRange_at step5616 (by omega) (by omega)
            · exact checkRange_at step5664 (by omega) (by omega)
        · by_cases cut5808 : i < 5808
          · by_cases cut5760 : i < 5760
            · exact checkRange_at step5712 (by omega) (by omega)
            · exact checkRange_at step5760 (by omega) (by omega)
          · by_cases cut5856 : i < 5856
            · exact checkRange_at step5808 (by omega) (by omega)
            · exact checkRange_at step5856 (by omega) (by omega)
    · by_cases cut6240 : i < 6240
      · by_cases cut6048 : i < 6048
        · by_cases cut5952 : i < 5952
          · exact checkRange_at step5904 (by omega) (by omega)
          · by_cases cut6000 : i < 6000
            · exact checkRange_at step5952 (by omega) (by omega)
            · exact checkRange_at step6000 (by omega) (by omega)
        · by_cases cut6144 : i < 6144
          · by_cases cut6096 : i < 6096
            · exact checkRange_at step6048 (by omega) (by omega)
            · exact checkRange_at step6096 (by omega) (by omega)
          · by_cases cut6192 : i < 6192
            · exact checkRange_at step6144 (by omega) (by omega)
            · exact checkRange_at step6192 (by omega) (by omega)
      · by_cases cut6384 : i < 6384
        · by_cases cut6288 : i < 6288
          · exact checkRange_at step6240 (by omega) (by omega)
          · by_cases cut6336 : i < 6336
            · exact checkRange_at step6288 (by omega) (by omega)
            · exact checkRange_at step6336 (by omega) (by omega)
        · by_cases cut6480 : i < 6480
          · by_cases cut6432 : i < 6432
            · exact checkRange_at step6384 (by omega) (by omega)
            · exact checkRange_at step6432 (by omega) (by omega)
          · by_cases cut6528 : i < 6528
            · exact checkRange_at step6480 (by omega) (by omega)
            · exact checkRange_at step6528 (by omega) (by omega)
  · by_cases cut7248 : i < 7248
    · by_cases cut6912 : i < 6912
      · by_cases cut6720 : i < 6720
        · by_cases cut6624 : i < 6624
          · exact checkRange_at step6576 (by omega) (by omega)
          · by_cases cut6672 : i < 6672
            · exact checkRange_at step6624 (by omega) (by omega)
            · exact checkRange_at step6672 (by omega) (by omega)
        · by_cases cut6816 : i < 6816
          · by_cases cut6768 : i < 6768
            · exact checkRange_at step6720 (by omega) (by omega)
            · exact checkRange_at step6768 (by omega) (by omega)
          · by_cases cut6864 : i < 6864
            · exact checkRange_at step6816 (by omega) (by omega)
            · exact checkRange_at step6864 (by omega) (by omega)
      · by_cases cut7056 : i < 7056
        · by_cases cut6960 : i < 6960
          · exact checkRange_at step6912 (by omega) (by omega)
          · by_cases cut7008 : i < 7008
            · exact checkRange_at step6960 (by omega) (by omega)
            · exact checkRange_at step7008 (by omega) (by omega)
        · by_cases cut7152 : i < 7152
          · by_cases cut7104 : i < 7104
            · exact checkRange_at step7056 (by omega) (by omega)
            · exact checkRange_at step7104 (by omega) (by omega)
          · by_cases cut7200 : i < 7200
            · exact checkRange_at step7152 (by omega) (by omega)
            · exact checkRange_at step7200 (by omega) (by omega)
    · by_cases cut7584 : i < 7584
      · by_cases cut7392 : i < 7392
        · by_cases cut7296 : i < 7296
          · exact checkRange_at step7248 (by omega) (by omega)
          · by_cases cut7344 : i < 7344
            · exact checkRange_at step7296 (by omega) (by omega)
            · exact checkRange_at step7344 (by omega) (by omega)
        · by_cases cut7488 : i < 7488
          · by_cases cut7440 : i < 7440
            · exact checkRange_at step7392 (by omega) (by omega)
            · exact checkRange_at step7440 (by omega) (by omega)
          · by_cases cut7536 : i < 7536
            · exact checkRange_at step7488 (by omega) (by omega)
            · exact checkRange_at step7536 (by omega) (by omega)
      · by_cases cut7728 : i < 7728
        · by_cases cut7632 : i < 7632
          · exact checkRange_at step7584 (by omega) (by omega)
          · by_cases cut7680 : i < 7680
            · exact checkRange_at step7632 (by omega) (by omega)
            · exact checkRange_at step7680 (by omega) (by omega)
        · by_cases cut7824 : i < 7824
          · by_cases cut7776 : i < 7776
            · exact checkRange_at step7728 (by omega) (by omega)
            · exact checkRange_at step7776 (by omega) (by omega)
          · by_cases cut7872 : i < 7872
            · exact checkRange_at step7824 (by omega) (by omega)
            · exact checkRange_at step7872 (by omega) (by omega)

end FreezeTag.Disk.Boundary.Certified.N12
