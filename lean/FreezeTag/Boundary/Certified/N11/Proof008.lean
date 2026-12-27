import FreezeTag.Boundary.Certificate
import FreezeTag.Boundary.Certified.N11.Program

namespace FreezeTag.Disk.Boundary.Certified.N11
open FreezeTag.Disk.Boundary.Certificate

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

private theorem step9258 : checkRange pool (compiled 11) program 9258 3 = true := by
  decide +kernel

private theorem step9261 : checkRange pool (compiled 11) program 9261 7 = true := by
  decide +kernel

private theorem step9268 : checkRange pool (compiled 11) program 9268 1 = true := by
  decide +kernel

private theorem step9269 : checkRange pool (compiled 11) program 9269 1 = true := by
  decide +kernel

private theorem step9270 : checkRange pool (compiled 11) program 9270 1 = true := by
  decide +kernel

private theorem step9271 : checkRange pool (compiled 11) program 9271 1 = true := by
  decide +kernel

private theorem step9272 : checkRange pool (compiled 11) program 9272 1 = true := by
  decide +kernel

private theorem step9273 : checkRange pool (compiled 11) program 9273 3 = true := by
  decide +kernel

private theorem step9276 : checkRange pool (compiled 11) program 9276 1 = true := by
  decide +kernel

private theorem step9277 : checkRange pool (compiled 11) program 9277 3 = true := by
  decide +kernel

private theorem step9280 : checkRange pool (compiled 11) program 9280 4 = true := by
  decide +kernel

private theorem step9284 : checkRange pool (compiled 11) program 9284 1 = true := by
  decide +kernel

private theorem step9285 : checkRange pool (compiled 11) program 9285 4 = true := by
  decide +kernel

private theorem step9289 : checkRange pool (compiled 11) program 9289 1 = true := by
  decide +kernel

private theorem step9290 : checkRange pool (compiled 11) program 9290 1 = true := by
  decide +kernel

private theorem step9291 : checkRange pool (compiled 11) program 9291 1 = true := by
  decide +kernel

private theorem step9292 : checkRange pool (compiled 11) program 9292 1 = true := by
  decide +kernel

private theorem step9293 : checkRange pool (compiled 11) program 9293 1 = true := by
  decide +kernel

private theorem step9294 : checkRange pool (compiled 11) program 9294 1 = true := by
  decide +kernel

private theorem step9295 : checkRange pool (compiled 11) program 9295 2 = true := by
  decide +kernel

private theorem step9297 : checkRange pool (compiled 11) program 9297 1 = true := by
  decide +kernel

private theorem step9298 : checkRange pool (compiled 11) program 9298 1 = true := by
  decide +kernel

private theorem step9299 : checkRange pool (compiled 11) program 9299 1 = true := by
  decide +kernel

private theorem step9300 : checkRange pool (compiled 11) program 9300 2 = true := by
  decide +kernel

private theorem step9302 : checkRange pool (compiled 11) program 9302 1 = true := by
  decide +kernel

private theorem step9303 : checkRange pool (compiled 11) program 9303 1 = true := by
  decide +kernel

private theorem step9304 : checkRange pool (compiled 11) program 9304 5 = true := by
  decide +kernel

private theorem step9309 : checkRange pool (compiled 11) program 9309 1 = true := by
  decide +kernel

private theorem step9310 : checkRange pool (compiled 11) program 9310 1 = true := by
  decide +kernel

private theorem step9311 : checkRange pool (compiled 11) program 9311 4 = true := by
  decide +kernel

private theorem step9315 : checkRange pool (compiled 11) program 9315 6 = true := by
  decide +kernel

private theorem step9321 : checkRange pool (compiled 11) program 9321 3 = true := by
  decide +kernel

private theorem step9324 : checkRange pool (compiled 11) program 9324 1 = true := by
  decide +kernel

private theorem step9325 : checkRange pool (compiled 11) program 9325 1 = true := by
  decide +kernel

private theorem step9326 : checkRange pool (compiled 11) program 9326 23 = true := by
  decide +kernel

private theorem step9349 : checkRange pool (compiled 11) program 9349 10 = true := by
  decide +kernel

private theorem step9359 : checkRange pool (compiled 11) program 9359 11 = true := by
  decide +kernel

private theorem step9370 : checkRange pool (compiled 11) program 9370 5 = true := by
  decide +kernel

private theorem step9375 : checkRange pool (compiled 11) program 9375 1 = true := by
  decide +kernel

private theorem step9376 : checkRange pool (compiled 11) program 9376 1 = true := by
  decide +kernel

private theorem step9377 : checkRange pool (compiled 11) program 9377 1 = true := by
  decide +kernel

private theorem step9378 : checkRange pool (compiled 11) program 9378 5 = true := by
  decide +kernel

private theorem step9383 : checkRange pool (compiled 11) program 9383 1 = true := by
  decide +kernel

private theorem step9384 : checkRange pool (compiled 11) program 9384 1 = true := by
  decide +kernel

private theorem step9385 : checkRange pool (compiled 11) program 9385 1 = true := by
  decide +kernel

private theorem step9386 : checkRange pool (compiled 11) program 9386 5 = true := by
  decide +kernel

private theorem step9391 : checkRange pool (compiled 11) program 9391 1 = true := by
  decide +kernel

private theorem step9392 : checkRange pool (compiled 11) program 9392 3 = true := by
  decide +kernel

private theorem step9395 : checkRange pool (compiled 11) program 9395 1 = true := by
  decide +kernel

private theorem step9396 : checkRange pool (compiled 11) program 9396 1 = true := by
  decide +kernel

private theorem step9397 : checkRange pool (compiled 11) program 9397 1 = true := by
  decide +kernel

private theorem step9398 : checkRange pool (compiled 11) program 9398 3 = true := by
  decide +kernel

private theorem step9401 : checkRange pool (compiled 11) program 9401 1 = true := by
  decide +kernel

private theorem step9402 : checkRange pool (compiled 11) program 9402 2 = true := by
  decide +kernel

private theorem step9404 : checkRange pool (compiled 11) program 9404 3 = true := by
  decide +kernel

theorem valid9258 (i : ℕ) (lo : 9258 ≤ i) (hi : i < 9407) :
    valid pool (compiled 11) program i = true := by
  by_cases cut9309 : i < 9309
  · by_cases cut9289 : i < 9289
    · by_cases cut9272 : i < 9272
      · by_cases cut9269 : i < 9269
        · by_cases cut9261 : i < 9261
          · exact checkRange_at step9258 (by omega) (by omega)
          · by_cases cut9268 : i < 9268
            · exact checkRange_at step9261 (by omega) (by omega)
            · exact checkRange_at step9268 (by omega) (by omega)
        · by_cases cut9270 : i < 9270
          · exact checkRange_at step9269 (by omega) (by omega)
          · by_cases cut9271 : i < 9271
            · exact checkRange_at step9270 (by omega) (by omega)
            · exact checkRange_at step9271 (by omega) (by omega)
      · by_cases cut9277 : i < 9277
        · by_cases cut9273 : i < 9273
          · exact checkRange_at step9272 (by omega) (by omega)
          · by_cases cut9276 : i < 9276
            · exact checkRange_at step9273 (by omega) (by omega)
            · exact checkRange_at step9276 (by omega) (by omega)
        · by_cases cut9284 : i < 9284
          · by_cases cut9280 : i < 9280
            · exact checkRange_at step9277 (by omega) (by omega)
            · exact checkRange_at step9280 (by omega) (by omega)
          · by_cases cut9285 : i < 9285
            · exact checkRange_at step9284 (by omega) (by omega)
            · exact checkRange_at step9285 (by omega) (by omega)
    · by_cases cut9297 : i < 9297
      · by_cases cut9292 : i < 9292
        · by_cases cut9290 : i < 9290
          · exact checkRange_at step9289 (by omega) (by omega)
          · by_cases cut9291 : i < 9291
            · exact checkRange_at step9290 (by omega) (by omega)
            · exact checkRange_at step9291 (by omega) (by omega)
        · by_cases cut9294 : i < 9294
          · by_cases cut9293 : i < 9293
            · exact checkRange_at step9292 (by omega) (by omega)
            · exact checkRange_at step9293 (by omega) (by omega)
          · by_cases cut9295 : i < 9295
            · exact checkRange_at step9294 (by omega) (by omega)
            · exact checkRange_at step9295 (by omega) (by omega)
      · by_cases cut9300 : i < 9300
        · by_cases cut9298 : i < 9298
          · exact checkRange_at step9297 (by omega) (by omega)
          · by_cases cut9299 : i < 9299
            · exact checkRange_at step9298 (by omega) (by omega)
            · exact checkRange_at step9299 (by omega) (by omega)
        · by_cases cut9303 : i < 9303
          · by_cases cut9302 : i < 9302
            · exact checkRange_at step9300 (by omega) (by omega)
            · exact checkRange_at step9302 (by omega) (by omega)
          · by_cases cut9304 : i < 9304
            · exact checkRange_at step9303 (by omega) (by omega)
            · exact checkRange_at step9304 (by omega) (by omega)
  · by_cases cut9378 : i < 9378
    · by_cases cut9326 : i < 9326
      · by_cases cut9315 : i < 9315
        · by_cases cut9310 : i < 9310
          · exact checkRange_at step9309 (by omega) (by omega)
          · by_cases cut9311 : i < 9311
            · exact checkRange_at step9310 (by omega) (by omega)
            · exact checkRange_at step9311 (by omega) (by omega)
        · by_cases cut9324 : i < 9324
          · by_cases cut9321 : i < 9321
            · exact checkRange_at step9315 (by omega) (by omega)
            · exact checkRange_at step9321 (by omega) (by omega)
          · by_cases cut9325 : i < 9325
            · exact checkRange_at step9324 (by omega) (by omega)
            · exact checkRange_at step9325 (by omega) (by omega)
      · by_cases cut9370 : i < 9370
        · by_cases cut9349 : i < 9349
          · exact checkRange_at step9326 (by omega) (by omega)
          · by_cases cut9359 : i < 9359
            · exact checkRange_at step9349 (by omega) (by omega)
            · exact checkRange_at step9359 (by omega) (by omega)
        · by_cases cut9376 : i < 9376
          · by_cases cut9375 : i < 9375
            · exact checkRange_at step9370 (by omega) (by omega)
            · exact checkRange_at step9375 (by omega) (by omega)
          · by_cases cut9377 : i < 9377
            · exact checkRange_at step9376 (by omega) (by omega)
            · exact checkRange_at step9377 (by omega) (by omega)
    · by_cases cut9395 : i < 9395
      · by_cases cut9385 : i < 9385
        · by_cases cut9383 : i < 9383
          · exact checkRange_at step9378 (by omega) (by omega)
          · by_cases cut9384 : i < 9384
            · exact checkRange_at step9383 (by omega) (by omega)
            · exact checkRange_at step9384 (by omega) (by omega)
        · by_cases cut9391 : i < 9391
          · by_cases cut9386 : i < 9386
            · exact checkRange_at step9385 (by omega) (by omega)
            · exact checkRange_at step9386 (by omega) (by omega)
          · by_cases cut9392 : i < 9392
            · exact checkRange_at step9391 (by omega) (by omega)
            · exact checkRange_at step9392 (by omega) (by omega)
      · by_cases cut9398 : i < 9398
        · by_cases cut9396 : i < 9396
          · exact checkRange_at step9395 (by omega) (by omega)
          · by_cases cut9397 : i < 9397
            · exact checkRange_at step9396 (by omega) (by omega)
            · exact checkRange_at step9397 (by omega) (by omega)
        · by_cases cut9402 : i < 9402
          · by_cases cut9401 : i < 9401
            · exact checkRange_at step9398 (by omega) (by omega)
            · exact checkRange_at step9401 (by omega) (by omega)
          · by_cases cut9404 : i < 9404
            · exact checkRange_at step9402 (by omega) (by omega)
            · exact checkRange_at step9404 (by omega) (by omega)

end FreezeTag.Disk.Boundary.Certified.N11
