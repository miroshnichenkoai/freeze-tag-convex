import FreezeTag.Boundary.Certificate
import FreezeTag.Boundary.Certified.N12.Program

namespace FreezeTag.Disk.Boundary.Certified.N12
open FreezeTag.Disk.Boundary.Certificate

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

private theorem step12301 : checkRange pool (compiled 12) program 12301 1 = true := by
  decide +kernel

private theorem step12302 : checkRange pool (compiled 12) program 12302 48 = true := by
  decide +kernel

private theorem step12350 : checkRange pool (compiled 12) program 12350 3 = true := by
  decide +kernel

private theorem step12353 : checkRange pool (compiled 12) program 12353 1 = true := by
  decide +kernel

private theorem step12354 : checkRange pool (compiled 12) program 12354 1 = true := by
  decide +kernel

private theorem step12355 : checkRange pool (compiled 12) program 12355 1 = true := by
  decide +kernel

private theorem step12356 : checkRange pool (compiled 12) program 12356 1 = true := by
  decide +kernel

private theorem step12357 : checkRange pool (compiled 12) program 12357 2 = true := by
  decide +kernel

private theorem step12359 : checkRange pool (compiled 12) program 12359 1 = true := by
  decide +kernel

private theorem step12360 : checkRange pool (compiled 12) program 12360 1 = true := by
  decide +kernel

private theorem step12361 : checkRange pool (compiled 12) program 12361 1 = true := by
  decide +kernel

private theorem step12362 : checkRange pool (compiled 12) program 12362 1 = true := by
  decide +kernel

private theorem step12363 : checkRange pool (compiled 12) program 12363 1 = true := by
  decide +kernel

private theorem step12364 : checkRange pool (compiled 12) program 12364 1 = true := by
  decide +kernel

private theorem step12365 : checkRange pool (compiled 12) program 12365 1 = true := by
  decide +kernel

private theorem step12366 : checkRange pool (compiled 12) program 12366 1 = true := by
  decide +kernel

private theorem step12367 : checkRange pool (compiled 12) program 12367 1 = true := by
  decide +kernel

private theorem step12368 : checkRange pool (compiled 12) program 12368 1 = true := by
  decide +kernel

private theorem step12369 : checkRange pool (compiled 12) program 12369 1 = true := by
  decide +kernel

private theorem step12370 : checkRange pool (compiled 12) program 12370 1 = true := by
  decide +kernel

private theorem step12371 : checkRange pool (compiled 12) program 12371 1 = true := by
  decide +kernel

private theorem step12372 : checkRange pool (compiled 12) program 12372 2 = true := by
  decide +kernel

private theorem step12374 : checkRange pool (compiled 12) program 12374 1 = true := by
  decide +kernel

private theorem step12375 : checkRange pool (compiled 12) program 12375 1 = true := by
  decide +kernel

private theorem step12376 : checkRange pool (compiled 12) program 12376 48 = true := by
  decide +kernel

private theorem step12424 : checkRange pool (compiled 12) program 12424 48 = true := by
  decide +kernel

private theorem step12472 : checkRange pool (compiled 12) program 12472 48 = true := by
  decide +kernel

private theorem step12520 : checkRange pool (compiled 12) program 12520 48 = true := by
  decide +kernel

private theorem step12568 : checkRange pool (compiled 12) program 12568 48 = true := by
  decide +kernel

private theorem step12616 : checkRange pool (compiled 12) program 12616 48 = true := by
  decide +kernel

private theorem step12664 : checkRange pool (compiled 12) program 12664 48 = true := by
  decide +kernel

private theorem step12712 : checkRange pool (compiled 12) program 12712 48 = true := by
  decide +kernel

private theorem step12760 : checkRange pool (compiled 12) program 12760 48 = true := by
  decide +kernel

private theorem step12808 : checkRange pool (compiled 12) program 12808 48 = true := by
  decide +kernel

private theorem step12856 : checkRange pool (compiled 12) program 12856 48 = true := by
  decide +kernel

private theorem step12904 : checkRange pool (compiled 12) program 12904 48 = true := by
  decide +kernel

private theorem step12952 : checkRange pool (compiled 12) program 12952 10 = true := by
  decide +kernel

private theorem step12962 : checkRange pool (compiled 12) program 12962 1 = true := by
  decide +kernel

private theorem step12963 : checkRange pool (compiled 12) program 12963 1 = true := by
  decide +kernel

private theorem step12964 : checkRange pool (compiled 12) program 12964 1 = true := by
  decide +kernel

private theorem step12965 : checkRange pool (compiled 12) program 12965 1 = true := by
  decide +kernel

private theorem step12966 : checkRange pool (compiled 12) program 12966 1 = true := by
  decide +kernel

private theorem step12967 : checkRange pool (compiled 12) program 12967 1 = true := by
  decide +kernel

private theorem step12968 : checkRange pool (compiled 12) program 12968 1 = true := by
  decide +kernel

private theorem step12969 : checkRange pool (compiled 12) program 12969 1 = true := by
  decide +kernel

private theorem step12970 : checkRange pool (compiled 12) program 12970 1 = true := by
  decide +kernel

private theorem step12971 : checkRange pool (compiled 12) program 12971 1 = true := by
  decide +kernel

private theorem step12972 : checkRange pool (compiled 12) program 12972 2 = true := by
  decide +kernel

private theorem step12974 : checkRange pool (compiled 12) program 12974 1 = true := by
  decide +kernel

private theorem step12975 : checkRange pool (compiled 12) program 12975 2 = true := by
  decide +kernel

private theorem step12977 : checkRange pool (compiled 12) program 12977 1 = true := by
  decide +kernel

private theorem step12978 : checkRange pool (compiled 12) program 12978 1 = true := by
  decide +kernel

private theorem step12979 : checkRange pool (compiled 12) program 12979 1 = true := by
  decide +kernel

private theorem step12980 : checkRange pool (compiled 12) program 12980 1 = true := by
  decide +kernel

private theorem step12981 : checkRange pool (compiled 12) program 12981 1 = true := by
  decide +kernel

theorem valid12301 (i : ℕ) (lo : 12301 ≤ i) (hi : i < 12982) :
    valid pool (compiled 12) program i = true := by
  by_cases cut12520 : i < 12520
  · by_cases cut12364 : i < 12364
    · by_cases cut12356 : i < 12356
      · by_cases cut12353 : i < 12353
        · by_cases cut12302 : i < 12302
          · exact checkRange_at step12301 (by omega) (by omega)
          · by_cases cut12350 : i < 12350
            · exact checkRange_at step12302 (by omega) (by omega)
            · exact checkRange_at step12350 (by omega) (by omega)
        · by_cases cut12354 : i < 12354
          · exact checkRange_at step12353 (by omega) (by omega)
          · by_cases cut12355 : i < 12355
            · exact checkRange_at step12354 (by omega) (by omega)
            · exact checkRange_at step12355 (by omega) (by omega)
      · by_cases cut12360 : i < 12360
        · by_cases cut12357 : i < 12357
          · exact checkRange_at step12356 (by omega) (by omega)
          · by_cases cut12359 : i < 12359
            · exact checkRange_at step12357 (by omega) (by omega)
            · exact checkRange_at step12359 (by omega) (by omega)
        · by_cases cut12362 : i < 12362
          · by_cases cut12361 : i < 12361
            · exact checkRange_at step12360 (by omega) (by omega)
            · exact checkRange_at step12361 (by omega) (by omega)
          · by_cases cut12363 : i < 12363
            · exact checkRange_at step12362 (by omega) (by omega)
            · exact checkRange_at step12363 (by omega) (by omega)
    · by_cases cut12371 : i < 12371
      · by_cases cut12367 : i < 12367
        · by_cases cut12365 : i < 12365
          · exact checkRange_at step12364 (by omega) (by omega)
          · by_cases cut12366 : i < 12366
            · exact checkRange_at step12365 (by omega) (by omega)
            · exact checkRange_at step12366 (by omega) (by omega)
        · by_cases cut12369 : i < 12369
          · by_cases cut12368 : i < 12368
            · exact checkRange_at step12367 (by omega) (by omega)
            · exact checkRange_at step12368 (by omega) (by omega)
          · by_cases cut12370 : i < 12370
            · exact checkRange_at step12369 (by omega) (by omega)
            · exact checkRange_at step12370 (by omega) (by omega)
      · by_cases cut12375 : i < 12375
        · by_cases cut12372 : i < 12372
          · exact checkRange_at step12371 (by omega) (by omega)
          · by_cases cut12374 : i < 12374
            · exact checkRange_at step12372 (by omega) (by omega)
            · exact checkRange_at step12374 (by omega) (by omega)
        · by_cases cut12424 : i < 12424
          · by_cases cut12376 : i < 12376
            · exact checkRange_at step12375 (by omega) (by omega)
            · exact checkRange_at step12376 (by omega) (by omega)
          · by_cases cut12472 : i < 12472
            · exact checkRange_at step12424 (by omega) (by omega)
            · exact checkRange_at step12472 (by omega) (by omega)
  · by_cases cut12966 : i < 12966
    · by_cases cut12856 : i < 12856
      · by_cases cut12664 : i < 12664
        · by_cases cut12568 : i < 12568
          · exact checkRange_at step12520 (by omega) (by omega)
          · by_cases cut12616 : i < 12616
            · exact checkRange_at step12568 (by omega) (by omega)
            · exact checkRange_at step12616 (by omega) (by omega)
        · by_cases cut12760 : i < 12760
          · by_cases cut12712 : i < 12712
            · exact checkRange_at step12664 (by omega) (by omega)
            · exact checkRange_at step12712 (by omega) (by omega)
          · by_cases cut12808 : i < 12808
            · exact checkRange_at step12760 (by omega) (by omega)
            · exact checkRange_at step12808 (by omega) (by omega)
      · by_cases cut12962 : i < 12962
        · by_cases cut12904 : i < 12904
          · exact checkRange_at step12856 (by omega) (by omega)
          · by_cases cut12952 : i < 12952
            · exact checkRange_at step12904 (by omega) (by omega)
            · exact checkRange_at step12952 (by omega) (by omega)
        · by_cases cut12964 : i < 12964
          · by_cases cut12963 : i < 12963
            · exact checkRange_at step12962 (by omega) (by omega)
            · exact checkRange_at step12963 (by omega) (by omega)
          · by_cases cut12965 : i < 12965
            · exact checkRange_at step12964 (by omega) (by omega)
            · exact checkRange_at step12965 (by omega) (by omega)
    · by_cases cut12974 : i < 12974
      · by_cases cut12969 : i < 12969
        · by_cases cut12967 : i < 12967
          · exact checkRange_at step12966 (by omega) (by omega)
          · by_cases cut12968 : i < 12968
            · exact checkRange_at step12967 (by omega) (by omega)
            · exact checkRange_at step12968 (by omega) (by omega)
        · by_cases cut12971 : i < 12971
          · by_cases cut12970 : i < 12970
            · exact checkRange_at step12969 (by omega) (by omega)
            · exact checkRange_at step12970 (by omega) (by omega)
          · by_cases cut12972 : i < 12972
            · exact checkRange_at step12971 (by omega) (by omega)
            · exact checkRange_at step12972 (by omega) (by omega)
      · by_cases cut12978 : i < 12978
        · by_cases cut12975 : i < 12975
          · exact checkRange_at step12974 (by omega) (by omega)
          · by_cases cut12977 : i < 12977
            · exact checkRange_at step12975 (by omega) (by omega)
            · exact checkRange_at step12977 (by omega) (by omega)
        · by_cases cut12980 : i < 12980
          · by_cases cut12979 : i < 12979
            · exact checkRange_at step12978 (by omega) (by omega)
            · exact checkRange_at step12979 (by omega) (by omega)
          · by_cases cut12981 : i < 12981
            · exact checkRange_at step12980 (by omega) (by omega)
            · exact checkRange_at step12981 (by omega) (by omega)

end FreezeTag.Disk.Boundary.Certified.N12
