import FreezeTag.Boundary.Certificate
import FreezeTag.Boundary.Certified.N11.Program

namespace FreezeTag.Disk.Boundary.Certified.N11
open FreezeTag.Disk.Boundary.Certificate

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

private theorem step8368 : checkRange pool (compiled 11) program 8368 1 = true := by
  decide +kernel

private theorem step8369 : checkRange pool (compiled 11) program 8369 1 = true := by
  decide +kernel

private theorem step8370 : checkRange pool (compiled 11) program 8370 1 = true := by
  decide +kernel

private theorem step8371 : checkRange pool (compiled 11) program 8371 3 = true := by
  decide +kernel

private theorem step8374 : checkRange pool (compiled 11) program 8374 1 = true := by
  decide +kernel

private theorem step8375 : checkRange pool (compiled 11) program 8375 1 = true := by
  decide +kernel

private theorem step8376 : checkRange pool (compiled 11) program 8376 3 = true := by
  decide +kernel

private theorem step8379 : checkRange pool (compiled 11) program 8379 1 = true := by
  decide +kernel

private theorem step8380 : checkRange pool (compiled 11) program 8380 1 = true := by
  decide +kernel

private theorem step8381 : checkRange pool (compiled 11) program 8381 1 = true := by
  decide +kernel

private theorem step8382 : checkRange pool (compiled 11) program 8382 1 = true := by
  decide +kernel

private theorem step8383 : checkRange pool (compiled 11) program 8383 1 = true := by
  decide +kernel

private theorem step8384 : checkRange pool (compiled 11) program 8384 1 = true := by
  decide +kernel

private theorem step8385 : checkRange pool (compiled 11) program 8385 1 = true := by
  decide +kernel

private theorem step8386 : checkRange pool (compiled 11) program 8386 4 = true := by
  decide +kernel

private theorem step8390 : checkRange pool (compiled 11) program 8390 1 = true := by
  decide +kernel

private theorem step8391 : checkRange pool (compiled 11) program 8391 1 = true := by
  decide +kernel

private theorem step8392 : checkRange pool (compiled 11) program 8392 1 = true := by
  decide +kernel

private theorem step8393 : checkRange pool (compiled 11) program 8393 1 = true := by
  decide +kernel

private theorem step8394 : checkRange pool (compiled 11) program 8394 1 = true := by
  decide +kernel

private theorem step8395 : checkRange pool (compiled 11) program 8395 1 = true := by
  decide +kernel

private theorem step8396 : checkRange pool (compiled 11) program 8396 1 = true := by
  decide +kernel

private theorem step8397 : checkRange pool (compiled 11) program 8397 1 = true := by
  decide +kernel

private theorem step8398 : checkRange pool (compiled 11) program 8398 1 = true := by
  decide +kernel

private theorem step8399 : checkRange pool (compiled 11) program 8399 1 = true := by
  decide +kernel

private theorem step8400 : checkRange pool (compiled 11) program 8400 1 = true := by
  decide +kernel

private theorem step8401 : checkRange pool (compiled 11) program 8401 1 = true := by
  decide +kernel

private theorem step8402 : checkRange pool (compiled 11) program 8402 1 = true := by
  decide +kernel

private theorem step8403 : checkRange pool (compiled 11) program 8403 1 = true := by
  decide +kernel

private theorem step8404 : checkRange pool (compiled 11) program 8404 4 = true := by
  decide +kernel

private theorem step8408 : checkRange pool (compiled 11) program 8408 6 = true := by
  decide +kernel

private theorem step8414 : checkRange pool (compiled 11) program 8414 1 = true := by
  decide +kernel

private theorem step8415 : checkRange pool (compiled 11) program 8415 1 = true := by
  decide +kernel

private theorem step8416 : checkRange pool (compiled 11) program 8416 48 = true := by
  decide +kernel

private theorem step8464 : checkRange pool (compiled 11) program 8464 48 = true := by
  decide +kernel

private theorem step8512 : checkRange pool (compiled 11) program 8512 48 = true := by
  decide +kernel

private theorem step8560 : checkRange pool (compiled 11) program 8560 48 = true := by
  decide +kernel

private theorem step8608 : checkRange pool (compiled 11) program 8608 48 = true := by
  decide +kernel

private theorem step8656 : checkRange pool (compiled 11) program 8656 48 = true := by
  decide +kernel

private theorem step8704 : checkRange pool (compiled 11) program 8704 48 = true := by
  decide +kernel

private theorem step8752 : checkRange pool (compiled 11) program 8752 48 = true := by
  decide +kernel

private theorem step8800 : checkRange pool (compiled 11) program 8800 48 = true := by
  decide +kernel

private theorem step8848 : checkRange pool (compiled 11) program 8848 48 = true := by
  decide +kernel

private theorem step8896 : checkRange pool (compiled 11) program 8896 48 = true := by
  decide +kernel

private theorem step8944 : checkRange pool (compiled 11) program 8944 48 = true := by
  decide +kernel

private theorem step8992 : checkRange pool (compiled 11) program 8992 48 = true := by
  decide +kernel

private theorem step9040 : checkRange pool (compiled 11) program 9040 48 = true := by
  decide +kernel

private theorem step9088 : checkRange pool (compiled 11) program 9088 48 = true := by
  decide +kernel

private theorem step9136 : checkRange pool (compiled 11) program 9136 48 = true := by
  decide +kernel

private theorem step9184 : checkRange pool (compiled 11) program 9184 48 = true := by
  decide +kernel

private theorem step9232 : checkRange pool (compiled 11) program 9232 18 = true := by
  decide +kernel

private theorem step9250 : checkRange pool (compiled 11) program 9250 2 = true := by
  decide +kernel

private theorem step9252 : checkRange pool (compiled 11) program 9252 2 = true := by
  decide +kernel

private theorem step9254 : checkRange pool (compiled 11) program 9254 1 = true := by
  decide +kernel

private theorem step9255 : checkRange pool (compiled 11) program 9255 3 = true := by
  decide +kernel

theorem valid8368 (i : ℕ) (lo : 8368 ≤ i) (hi : i < 9258) :
    valid pool (compiled 11) program i = true := by
  by_cases cut8402 : i < 8402
  · by_cases cut8385 : i < 8385
    · by_cases cut8376 : i < 8376
      · by_cases cut8371 : i < 8371
        · by_cases cut8369 : i < 8369
          · exact checkRange_at step8368 (by omega) (by omega)
          · by_cases cut8370 : i < 8370
            · exact checkRange_at step8369 (by omega) (by omega)
            · exact checkRange_at step8370 (by omega) (by omega)
        · by_cases cut8374 : i < 8374
          · exact checkRange_at step8371 (by omega) (by omega)
          · by_cases cut8375 : i < 8375
            · exact checkRange_at step8374 (by omega) (by omega)
            · exact checkRange_at step8375 (by omega) (by omega)
      · by_cases cut8381 : i < 8381
        · by_cases cut8379 : i < 8379
          · exact checkRange_at step8376 (by omega) (by omega)
          · by_cases cut8380 : i < 8380
            · exact checkRange_at step8379 (by omega) (by omega)
            · exact checkRange_at step8380 (by omega) (by omega)
        · by_cases cut8383 : i < 8383
          · by_cases cut8382 : i < 8382
            · exact checkRange_at step8381 (by omega) (by omega)
            · exact checkRange_at step8382 (by omega) (by omega)
          · by_cases cut8384 : i < 8384
            · exact checkRange_at step8383 (by omega) (by omega)
            · exact checkRange_at step8384 (by omega) (by omega)
    · by_cases cut8395 : i < 8395
      · by_cases cut8391 : i < 8391
        · by_cases cut8386 : i < 8386
          · exact checkRange_at step8385 (by omega) (by omega)
          · by_cases cut8390 : i < 8390
            · exact checkRange_at step8386 (by omega) (by omega)
            · exact checkRange_at step8390 (by omega) (by omega)
        · by_cases cut8393 : i < 8393
          · by_cases cut8392 : i < 8392
            · exact checkRange_at step8391 (by omega) (by omega)
            · exact checkRange_at step8392 (by omega) (by omega)
          · by_cases cut8394 : i < 8394
            · exact checkRange_at step8393 (by omega) (by omega)
            · exact checkRange_at step8394 (by omega) (by omega)
      · by_cases cut8398 : i < 8398
        · by_cases cut8396 : i < 8396
          · exact checkRange_at step8395 (by omega) (by omega)
          · by_cases cut8397 : i < 8397
            · exact checkRange_at step8396 (by omega) (by omega)
            · exact checkRange_at step8397 (by omega) (by omega)
        · by_cases cut8400 : i < 8400
          · by_cases cut8399 : i < 8399
            · exact checkRange_at step8398 (by omega) (by omega)
            · exact checkRange_at step8399 (by omega) (by omega)
          · by_cases cut8401 : i < 8401
            · exact checkRange_at step8400 (by omega) (by omega)
            · exact checkRange_at step8401 (by omega) (by omega)
  · by_cases cut8800 : i < 8800
    · by_cases cut8464 : i < 8464
      · by_cases cut8408 : i < 8408
        · by_cases cut8403 : i < 8403
          · exact checkRange_at step8402 (by omega) (by omega)
          · by_cases cut8404 : i < 8404
            · exact checkRange_at step8403 (by omega) (by omega)
            · exact checkRange_at step8404 (by omega) (by omega)
        · by_cases cut8415 : i < 8415
          · by_cases cut8414 : i < 8414
            · exact checkRange_at step8408 (by omega) (by omega)
            · exact checkRange_at step8414 (by omega) (by omega)
          · by_cases cut8416 : i < 8416
            · exact checkRange_at step8415 (by omega) (by omega)
            · exact checkRange_at step8416 (by omega) (by omega)
      · by_cases cut8608 : i < 8608
        · by_cases cut8512 : i < 8512
          · exact checkRange_at step8464 (by omega) (by omega)
          · by_cases cut8560 : i < 8560
            · exact checkRange_at step8512 (by omega) (by omega)
            · exact checkRange_at step8560 (by omega) (by omega)
        · by_cases cut8704 : i < 8704
          · by_cases cut8656 : i < 8656
            · exact checkRange_at step8608 (by omega) (by omega)
            · exact checkRange_at step8656 (by omega) (by omega)
          · by_cases cut8752 : i < 8752
            · exact checkRange_at step8704 (by omega) (by omega)
            · exact checkRange_at step8752 (by omega) (by omega)
    · by_cases cut9136 : i < 9136
      · by_cases cut8944 : i < 8944
        · by_cases cut8848 : i < 8848
          · exact checkRange_at step8800 (by omega) (by omega)
          · by_cases cut8896 : i < 8896
            · exact checkRange_at step8848 (by omega) (by omega)
            · exact checkRange_at step8896 (by omega) (by omega)
        · by_cases cut9040 : i < 9040
          · by_cases cut8992 : i < 8992
            · exact checkRange_at step8944 (by omega) (by omega)
            · exact checkRange_at step8992 (by omega) (by omega)
          · by_cases cut9088 : i < 9088
            · exact checkRange_at step9040 (by omega) (by omega)
            · exact checkRange_at step9088 (by omega) (by omega)
      · by_cases cut9250 : i < 9250
        · by_cases cut9184 : i < 9184
          · exact checkRange_at step9136 (by omega) (by omega)
          · by_cases cut9232 : i < 9232
            · exact checkRange_at step9184 (by omega) (by omega)
            · exact checkRange_at step9232 (by omega) (by omega)
        · by_cases cut9254 : i < 9254
          · by_cases cut9252 : i < 9252
            · exact checkRange_at step9250 (by omega) (by omega)
            · exact checkRange_at step9252 (by omega) (by omega)
          · by_cases cut9255 : i < 9255
            · exact checkRange_at step9254 (by omega) (by omega)
            · exact checkRange_at step9255 (by omega) (by omega)

end FreezeTag.Disk.Boundary.Certified.N11
