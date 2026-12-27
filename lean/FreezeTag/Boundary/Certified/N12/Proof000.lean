import FreezeTag.Boundary.Certificate
import FreezeTag.Boundary.Certified.N12.Program

namespace FreezeTag.Disk.Boundary.Certified.N12
open FreezeTag.Disk.Boundary.Certificate

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

private theorem step0 : checkRange pool (compiled 12) program 0 48 = true := by
  decide +kernel

private theorem step48 : checkRange pool (compiled 12) program 48 48 = true := by
  decide +kernel

private theorem step96 : checkRange pool (compiled 12) program 96 48 = true := by
  decide +kernel

private theorem step144 : checkRange pool (compiled 12) program 144 48 = true := by
  decide +kernel

private theorem step192 : checkRange pool (compiled 12) program 192 48 = true := by
  decide +kernel

private theorem step240 : checkRange pool (compiled 12) program 240 48 = true := by
  decide +kernel

private theorem step288 : checkRange pool (compiled 12) program 288 48 = true := by
  decide +kernel

private theorem step336 : checkRange pool (compiled 12) program 336 48 = true := by
  decide +kernel

private theorem step384 : checkRange pool (compiled 12) program 384 48 = true := by
  decide +kernel

private theorem step432 : checkRange pool (compiled 12) program 432 48 = true := by
  decide +kernel

private theorem step480 : checkRange pool (compiled 12) program 480 48 = true := by
  decide +kernel

private theorem step528 : checkRange pool (compiled 12) program 528 48 = true := by
  decide +kernel

private theorem step576 : checkRange pool (compiled 12) program 576 48 = true := by
  decide +kernel

private theorem step624 : checkRange pool (compiled 12) program 624 48 = true := by
  decide +kernel

private theorem step672 : checkRange pool (compiled 12) program 672 48 = true := by
  decide +kernel

private theorem step720 : checkRange pool (compiled 12) program 720 48 = true := by
  decide +kernel

private theorem step768 : checkRange pool (compiled 12) program 768 48 = true := by
  decide +kernel

private theorem step816 : checkRange pool (compiled 12) program 816 48 = true := by
  decide +kernel

private theorem step864 : checkRange pool (compiled 12) program 864 48 = true := by
  decide +kernel

private theorem step912 : checkRange pool (compiled 12) program 912 48 = true := by
  decide +kernel

private theorem step960 : checkRange pool (compiled 12) program 960 48 = true := by
  decide +kernel

private theorem step1008 : checkRange pool (compiled 12) program 1008 48 = true := by
  decide +kernel

private theorem step1056 : checkRange pool (compiled 12) program 1056 48 = true := by
  decide +kernel

private theorem step1104 : checkRange pool (compiled 12) program 1104 48 = true := by
  decide +kernel

private theorem step1152 : checkRange pool (compiled 12) program 1152 48 = true := by
  decide +kernel

private theorem step1200 : checkRange pool (compiled 12) program 1200 48 = true := by
  decide +kernel

private theorem step1248 : checkRange pool (compiled 12) program 1248 48 = true := by
  decide +kernel

private theorem step1296 : checkRange pool (compiled 12) program 1296 48 = true := by
  decide +kernel

private theorem step1344 : checkRange pool (compiled 12) program 1344 48 = true := by
  decide +kernel

private theorem step1392 : checkRange pool (compiled 12) program 1392 48 = true := by
  decide +kernel

private theorem step1440 : checkRange pool (compiled 12) program 1440 48 = true := by
  decide +kernel

private theorem step1488 : checkRange pool (compiled 12) program 1488 48 = true := by
  decide +kernel

private theorem step1536 : checkRange pool (compiled 12) program 1536 48 = true := by
  decide +kernel

private theorem step1584 : checkRange pool (compiled 12) program 1584 48 = true := by
  decide +kernel

private theorem step1632 : checkRange pool (compiled 12) program 1632 48 = true := by
  decide +kernel

private theorem step1680 : checkRange pool (compiled 12) program 1680 48 = true := by
  decide +kernel

private theorem step1728 : checkRange pool (compiled 12) program 1728 48 = true := by
  decide +kernel

private theorem step1776 : checkRange pool (compiled 12) program 1776 48 = true := by
  decide +kernel

private theorem step1824 : checkRange pool (compiled 12) program 1824 48 = true := by
  decide +kernel

private theorem step1872 : checkRange pool (compiled 12) program 1872 48 = true := by
  decide +kernel

private theorem step1920 : checkRange pool (compiled 12) program 1920 48 = true := by
  decide +kernel

private theorem step1968 : checkRange pool (compiled 12) program 1968 48 = true := by
  decide +kernel

private theorem step2016 : checkRange pool (compiled 12) program 2016 48 = true := by
  decide +kernel

private theorem step2064 : checkRange pool (compiled 12) program 2064 48 = true := by
  decide +kernel

private theorem step2112 : checkRange pool (compiled 12) program 2112 48 = true := by
  decide +kernel

private theorem step2160 : checkRange pool (compiled 12) program 2160 48 = true := by
  decide +kernel

private theorem step2208 : checkRange pool (compiled 12) program 2208 48 = true := by
  decide +kernel

private theorem step2256 : checkRange pool (compiled 12) program 2256 48 = true := by
  decide +kernel

private theorem step2304 : checkRange pool (compiled 12) program 2304 48 = true := by
  decide +kernel

private theorem step2352 : checkRange pool (compiled 12) program 2352 48 = true := by
  decide +kernel

private theorem step2400 : checkRange pool (compiled 12) program 2400 48 = true := by
  decide +kernel

private theorem step2448 : checkRange pool (compiled 12) program 2448 48 = true := by
  decide +kernel

private theorem step2496 : checkRange pool (compiled 12) program 2496 48 = true := by
  decide +kernel

private theorem step2544 : checkRange pool (compiled 12) program 2544 48 = true := by
  decide +kernel

private theorem step2592 : checkRange pool (compiled 12) program 2592 48 = true := by
  decide +kernel

theorem valid0 (i : ℕ) (lo : 0 ≤ i) (hi : i < 2640) :
    valid pool (compiled 12) program i = true := by
  by_cases cut1296 : i < 1296
  · by_cases cut624 : i < 624
    · by_cases cut288 : i < 288
      · by_cases cut144 : i < 144
        · by_cases cut48 : i < 48
          · exact checkRange_at step0 (by omega) (by omega)
          · by_cases cut96 : i < 96
            · exact checkRange_at step48 (by omega) (by omega)
            · exact checkRange_at step96 (by omega) (by omega)
        · by_cases cut192 : i < 192
          · exact checkRange_at step144 (by omega) (by omega)
          · by_cases cut240 : i < 240
            · exact checkRange_at step192 (by omega) (by omega)
            · exact checkRange_at step240 (by omega) (by omega)
      · by_cases cut432 : i < 432
        · by_cases cut336 : i < 336
          · exact checkRange_at step288 (by omega) (by omega)
          · by_cases cut384 : i < 384
            · exact checkRange_at step336 (by omega) (by omega)
            · exact checkRange_at step384 (by omega) (by omega)
        · by_cases cut528 : i < 528
          · by_cases cut480 : i < 480
            · exact checkRange_at step432 (by omega) (by omega)
            · exact checkRange_at step480 (by omega) (by omega)
          · by_cases cut576 : i < 576
            · exact checkRange_at step528 (by omega) (by omega)
            · exact checkRange_at step576 (by omega) (by omega)
    · by_cases cut960 : i < 960
      · by_cases cut768 : i < 768
        · by_cases cut672 : i < 672
          · exact checkRange_at step624 (by omega) (by omega)
          · by_cases cut720 : i < 720
            · exact checkRange_at step672 (by omega) (by omega)
            · exact checkRange_at step720 (by omega) (by omega)
        · by_cases cut864 : i < 864
          · by_cases cut816 : i < 816
            · exact checkRange_at step768 (by omega) (by omega)
            · exact checkRange_at step816 (by omega) (by omega)
          · by_cases cut912 : i < 912
            · exact checkRange_at step864 (by omega) (by omega)
            · exact checkRange_at step912 (by omega) (by omega)
      · by_cases cut1104 : i < 1104
        · by_cases cut1008 : i < 1008
          · exact checkRange_at step960 (by omega) (by omega)
          · by_cases cut1056 : i < 1056
            · exact checkRange_at step1008 (by omega) (by omega)
            · exact checkRange_at step1056 (by omega) (by omega)
        · by_cases cut1200 : i < 1200
          · by_cases cut1152 : i < 1152
            · exact checkRange_at step1104 (by omega) (by omega)
            · exact checkRange_at step1152 (by omega) (by omega)
          · by_cases cut1248 : i < 1248
            · exact checkRange_at step1200 (by omega) (by omega)
            · exact checkRange_at step1248 (by omega) (by omega)
  · by_cases cut1968 : i < 1968
    · by_cases cut1632 : i < 1632
      · by_cases cut1440 : i < 1440
        · by_cases cut1344 : i < 1344
          · exact checkRange_at step1296 (by omega) (by omega)
          · by_cases cut1392 : i < 1392
            · exact checkRange_at step1344 (by omega) (by omega)
            · exact checkRange_at step1392 (by omega) (by omega)
        · by_cases cut1536 : i < 1536
          · by_cases cut1488 : i < 1488
            · exact checkRange_at step1440 (by omega) (by omega)
            · exact checkRange_at step1488 (by omega) (by omega)
          · by_cases cut1584 : i < 1584
            · exact checkRange_at step1536 (by omega) (by omega)
            · exact checkRange_at step1584 (by omega) (by omega)
      · by_cases cut1776 : i < 1776
        · by_cases cut1680 : i < 1680
          · exact checkRange_at step1632 (by omega) (by omega)
          · by_cases cut1728 : i < 1728
            · exact checkRange_at step1680 (by omega) (by omega)
            · exact checkRange_at step1728 (by omega) (by omega)
        · by_cases cut1872 : i < 1872
          · by_cases cut1824 : i < 1824
            · exact checkRange_at step1776 (by omega) (by omega)
            · exact checkRange_at step1824 (by omega) (by omega)
          · by_cases cut1920 : i < 1920
            · exact checkRange_at step1872 (by omega) (by omega)
            · exact checkRange_at step1920 (by omega) (by omega)
    · by_cases cut2304 : i < 2304
      · by_cases cut2112 : i < 2112
        · by_cases cut2016 : i < 2016
          · exact checkRange_at step1968 (by omega) (by omega)
          · by_cases cut2064 : i < 2064
            · exact checkRange_at step2016 (by omega) (by omega)
            · exact checkRange_at step2064 (by omega) (by omega)
        · by_cases cut2208 : i < 2208
          · by_cases cut2160 : i < 2160
            · exact checkRange_at step2112 (by omega) (by omega)
            · exact checkRange_at step2160 (by omega) (by omega)
          · by_cases cut2256 : i < 2256
            · exact checkRange_at step2208 (by omega) (by omega)
            · exact checkRange_at step2256 (by omega) (by omega)
      · by_cases cut2448 : i < 2448
        · by_cases cut2352 : i < 2352
          · exact checkRange_at step2304 (by omega) (by omega)
          · by_cases cut2400 : i < 2400
            · exact checkRange_at step2352 (by omega) (by omega)
            · exact checkRange_at step2400 (by omega) (by omega)
        · by_cases cut2544 : i < 2544
          · by_cases cut2496 : i < 2496
            · exact checkRange_at step2448 (by omega) (by omega)
            · exact checkRange_at step2496 (by omega) (by omega)
          · by_cases cut2592 : i < 2592
            · exact checkRange_at step2544 (by omega) (by omega)
            · exact checkRange_at step2592 (by omega) (by omega)

end FreezeTag.Disk.Boundary.Certified.N12
