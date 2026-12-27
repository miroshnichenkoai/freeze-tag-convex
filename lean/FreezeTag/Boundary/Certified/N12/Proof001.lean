import FreezeTag.Boundary.Certificate
import FreezeTag.Boundary.Certified.N12.Program

namespace FreezeTag.Disk.Boundary.Certified.N12
open FreezeTag.Disk.Boundary.Certificate

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

private theorem step2640 : checkRange pool (compiled 12) program 2640 48 = true := by
  decide +kernel

private theorem step2688 : checkRange pool (compiled 12) program 2688 48 = true := by
  decide +kernel

private theorem step2736 : checkRange pool (compiled 12) program 2736 48 = true := by
  decide +kernel

private theorem step2784 : checkRange pool (compiled 12) program 2784 48 = true := by
  decide +kernel

private theorem step2832 : checkRange pool (compiled 12) program 2832 48 = true := by
  decide +kernel

private theorem step2880 : checkRange pool (compiled 12) program 2880 48 = true := by
  decide +kernel

private theorem step2928 : checkRange pool (compiled 12) program 2928 48 = true := by
  decide +kernel

private theorem step2976 : checkRange pool (compiled 12) program 2976 48 = true := by
  decide +kernel

private theorem step3024 : checkRange pool (compiled 12) program 3024 48 = true := by
  decide +kernel

private theorem step3072 : checkRange pool (compiled 12) program 3072 48 = true := by
  decide +kernel

private theorem step3120 : checkRange pool (compiled 12) program 3120 48 = true := by
  decide +kernel

private theorem step3168 : checkRange pool (compiled 12) program 3168 48 = true := by
  decide +kernel

private theorem step3216 : checkRange pool (compiled 12) program 3216 48 = true := by
  decide +kernel

private theorem step3264 : checkRange pool (compiled 12) program 3264 48 = true := by
  decide +kernel

private theorem step3312 : checkRange pool (compiled 12) program 3312 48 = true := by
  decide +kernel

private theorem step3360 : checkRange pool (compiled 12) program 3360 48 = true := by
  decide +kernel

private theorem step3408 : checkRange pool (compiled 12) program 3408 48 = true := by
  decide +kernel

private theorem step3456 : checkRange pool (compiled 12) program 3456 48 = true := by
  decide +kernel

private theorem step3504 : checkRange pool (compiled 12) program 3504 48 = true := by
  decide +kernel

private theorem step3552 : checkRange pool (compiled 12) program 3552 48 = true := by
  decide +kernel

private theorem step3600 : checkRange pool (compiled 12) program 3600 48 = true := by
  decide +kernel

private theorem step3648 : checkRange pool (compiled 12) program 3648 48 = true := by
  decide +kernel

private theorem step3696 : checkRange pool (compiled 12) program 3696 48 = true := by
  decide +kernel

private theorem step3744 : checkRange pool (compiled 12) program 3744 48 = true := by
  decide +kernel

private theorem step3792 : checkRange pool (compiled 12) program 3792 48 = true := by
  decide +kernel

private theorem step3840 : checkRange pool (compiled 12) program 3840 48 = true := by
  decide +kernel

private theorem step3888 : checkRange pool (compiled 12) program 3888 48 = true := by
  decide +kernel

private theorem step3936 : checkRange pool (compiled 12) program 3936 48 = true := by
  decide +kernel

private theorem step3984 : checkRange pool (compiled 12) program 3984 48 = true := by
  decide +kernel

private theorem step4032 : checkRange pool (compiled 12) program 4032 48 = true := by
  decide +kernel

private theorem step4080 : checkRange pool (compiled 12) program 4080 48 = true := by
  decide +kernel

private theorem step4128 : checkRange pool (compiled 12) program 4128 48 = true := by
  decide +kernel

private theorem step4176 : checkRange pool (compiled 12) program 4176 48 = true := by
  decide +kernel

private theorem step4224 : checkRange pool (compiled 12) program 4224 48 = true := by
  decide +kernel

private theorem step4272 : checkRange pool (compiled 12) program 4272 48 = true := by
  decide +kernel

private theorem step4320 : checkRange pool (compiled 12) program 4320 48 = true := by
  decide +kernel

private theorem step4368 : checkRange pool (compiled 12) program 4368 48 = true := by
  decide +kernel

private theorem step4416 : checkRange pool (compiled 12) program 4416 48 = true := by
  decide +kernel

private theorem step4464 : checkRange pool (compiled 12) program 4464 48 = true := by
  decide +kernel

private theorem step4512 : checkRange pool (compiled 12) program 4512 48 = true := by
  decide +kernel

private theorem step4560 : checkRange pool (compiled 12) program 4560 48 = true := by
  decide +kernel

private theorem step4608 : checkRange pool (compiled 12) program 4608 48 = true := by
  decide +kernel

private theorem step4656 : checkRange pool (compiled 12) program 4656 48 = true := by
  decide +kernel

private theorem step4704 : checkRange pool (compiled 12) program 4704 48 = true := by
  decide +kernel

private theorem step4752 : checkRange pool (compiled 12) program 4752 48 = true := by
  decide +kernel

private theorem step4800 : checkRange pool (compiled 12) program 4800 48 = true := by
  decide +kernel

private theorem step4848 : checkRange pool (compiled 12) program 4848 48 = true := by
  decide +kernel

private theorem step4896 : checkRange pool (compiled 12) program 4896 48 = true := by
  decide +kernel

private theorem step4944 : checkRange pool (compiled 12) program 4944 48 = true := by
  decide +kernel

private theorem step4992 : checkRange pool (compiled 12) program 4992 48 = true := by
  decide +kernel

private theorem step5040 : checkRange pool (compiled 12) program 5040 48 = true := by
  decide +kernel

private theorem step5088 : checkRange pool (compiled 12) program 5088 48 = true := by
  decide +kernel

private theorem step5136 : checkRange pool (compiled 12) program 5136 48 = true := by
  decide +kernel

private theorem step5184 : checkRange pool (compiled 12) program 5184 48 = true := by
  decide +kernel

private theorem step5232 : checkRange pool (compiled 12) program 5232 48 = true := by
  decide +kernel

theorem valid2640 (i : ℕ) (lo : 2640 ≤ i) (hi : i < 5280) :
    valid pool (compiled 12) program i = true := by
  by_cases cut3936 : i < 3936
  · by_cases cut3264 : i < 3264
    · by_cases cut2928 : i < 2928
      · by_cases cut2784 : i < 2784
        · by_cases cut2688 : i < 2688
          · exact checkRange_at step2640 (by omega) (by omega)
          · by_cases cut2736 : i < 2736
            · exact checkRange_at step2688 (by omega) (by omega)
            · exact checkRange_at step2736 (by omega) (by omega)
        · by_cases cut2832 : i < 2832
          · exact checkRange_at step2784 (by omega) (by omega)
          · by_cases cut2880 : i < 2880
            · exact checkRange_at step2832 (by omega) (by omega)
            · exact checkRange_at step2880 (by omega) (by omega)
      · by_cases cut3072 : i < 3072
        · by_cases cut2976 : i < 2976
          · exact checkRange_at step2928 (by omega) (by omega)
          · by_cases cut3024 : i < 3024
            · exact checkRange_at step2976 (by omega) (by omega)
            · exact checkRange_at step3024 (by omega) (by omega)
        · by_cases cut3168 : i < 3168
          · by_cases cut3120 : i < 3120
            · exact checkRange_at step3072 (by omega) (by omega)
            · exact checkRange_at step3120 (by omega) (by omega)
          · by_cases cut3216 : i < 3216
            · exact checkRange_at step3168 (by omega) (by omega)
            · exact checkRange_at step3216 (by omega) (by omega)
    · by_cases cut3600 : i < 3600
      · by_cases cut3408 : i < 3408
        · by_cases cut3312 : i < 3312
          · exact checkRange_at step3264 (by omega) (by omega)
          · by_cases cut3360 : i < 3360
            · exact checkRange_at step3312 (by omega) (by omega)
            · exact checkRange_at step3360 (by omega) (by omega)
        · by_cases cut3504 : i < 3504
          · by_cases cut3456 : i < 3456
            · exact checkRange_at step3408 (by omega) (by omega)
            · exact checkRange_at step3456 (by omega) (by omega)
          · by_cases cut3552 : i < 3552
            · exact checkRange_at step3504 (by omega) (by omega)
            · exact checkRange_at step3552 (by omega) (by omega)
      · by_cases cut3744 : i < 3744
        · by_cases cut3648 : i < 3648
          · exact checkRange_at step3600 (by omega) (by omega)
          · by_cases cut3696 : i < 3696
            · exact checkRange_at step3648 (by omega) (by omega)
            · exact checkRange_at step3696 (by omega) (by omega)
        · by_cases cut3840 : i < 3840
          · by_cases cut3792 : i < 3792
            · exact checkRange_at step3744 (by omega) (by omega)
            · exact checkRange_at step3792 (by omega) (by omega)
          · by_cases cut3888 : i < 3888
            · exact checkRange_at step3840 (by omega) (by omega)
            · exact checkRange_at step3888 (by omega) (by omega)
  · by_cases cut4608 : i < 4608
    · by_cases cut4272 : i < 4272
      · by_cases cut4080 : i < 4080
        · by_cases cut3984 : i < 3984
          · exact checkRange_at step3936 (by omega) (by omega)
          · by_cases cut4032 : i < 4032
            · exact checkRange_at step3984 (by omega) (by omega)
            · exact checkRange_at step4032 (by omega) (by omega)
        · by_cases cut4176 : i < 4176
          · by_cases cut4128 : i < 4128
            · exact checkRange_at step4080 (by omega) (by omega)
            · exact checkRange_at step4128 (by omega) (by omega)
          · by_cases cut4224 : i < 4224
            · exact checkRange_at step4176 (by omega) (by omega)
            · exact checkRange_at step4224 (by omega) (by omega)
      · by_cases cut4416 : i < 4416
        · by_cases cut4320 : i < 4320
          · exact checkRange_at step4272 (by omega) (by omega)
          · by_cases cut4368 : i < 4368
            · exact checkRange_at step4320 (by omega) (by omega)
            · exact checkRange_at step4368 (by omega) (by omega)
        · by_cases cut4512 : i < 4512
          · by_cases cut4464 : i < 4464
            · exact checkRange_at step4416 (by omega) (by omega)
            · exact checkRange_at step4464 (by omega) (by omega)
          · by_cases cut4560 : i < 4560
            · exact checkRange_at step4512 (by omega) (by omega)
            · exact checkRange_at step4560 (by omega) (by omega)
    · by_cases cut4944 : i < 4944
      · by_cases cut4752 : i < 4752
        · by_cases cut4656 : i < 4656
          · exact checkRange_at step4608 (by omega) (by omega)
          · by_cases cut4704 : i < 4704
            · exact checkRange_at step4656 (by omega) (by omega)
            · exact checkRange_at step4704 (by omega) (by omega)
        · by_cases cut4848 : i < 4848
          · by_cases cut4800 : i < 4800
            · exact checkRange_at step4752 (by omega) (by omega)
            · exact checkRange_at step4800 (by omega) (by omega)
          · by_cases cut4896 : i < 4896
            · exact checkRange_at step4848 (by omega) (by omega)
            · exact checkRange_at step4896 (by omega) (by omega)
      · by_cases cut5088 : i < 5088
        · by_cases cut4992 : i < 4992
          · exact checkRange_at step4944 (by omega) (by omega)
          · by_cases cut5040 : i < 5040
            · exact checkRange_at step4992 (by omega) (by omega)
            · exact checkRange_at step5040 (by omega) (by omega)
        · by_cases cut5184 : i < 5184
          · by_cases cut5136 : i < 5136
            · exact checkRange_at step5088 (by omega) (by omega)
            · exact checkRange_at step5136 (by omega) (by omega)
          · by_cases cut5232 : i < 5232
            · exact checkRange_at step5184 (by omega) (by omega)
            · exact checkRange_at step5232 (by omega) (by omega)

end FreezeTag.Disk.Boundary.Certified.N12
