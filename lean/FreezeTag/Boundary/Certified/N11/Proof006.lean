import FreezeTag.Boundary.Certificate
import FreezeTag.Boundary.Certified.N11.Program

namespace FreezeTag.Disk.Boundary.Certified.N11
open FreezeTag.Disk.Boundary.Certificate

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

private theorem step8296 : checkRange pool (compiled 11) program 8296 1 = true := by
  decide +kernel

private theorem step8297 : checkRange pool (compiled 11) program 8297 1 = true := by
  decide +kernel

private theorem step8298 : checkRange pool (compiled 11) program 8298 1 = true := by
  decide +kernel

private theorem step8299 : checkRange pool (compiled 11) program 8299 1 = true := by
  decide +kernel

private theorem step8300 : checkRange pool (compiled 11) program 8300 2 = true := by
  decide +kernel

private theorem step8302 : checkRange pool (compiled 11) program 8302 1 = true := by
  decide +kernel

private theorem step8303 : checkRange pool (compiled 11) program 8303 1 = true := by
  decide +kernel

private theorem step8304 : checkRange pool (compiled 11) program 8304 1 = true := by
  decide +kernel

private theorem step8305 : checkRange pool (compiled 11) program 8305 1 = true := by
  decide +kernel

private theorem step8306 : checkRange pool (compiled 11) program 8306 1 = true := by
  decide +kernel

private theorem step8307 : checkRange pool (compiled 11) program 8307 1 = true := by
  decide +kernel

private theorem step8308 : checkRange pool (compiled 11) program 8308 1 = true := by
  decide +kernel

private theorem step8309 : checkRange pool (compiled 11) program 8309 1 = true := by
  decide +kernel

private theorem step8310 : checkRange pool (compiled 11) program 8310 3 = true := by
  decide +kernel

private theorem step8313 : checkRange pool (compiled 11) program 8313 3 = true := by
  decide +kernel

private theorem step8316 : checkRange pool (compiled 11) program 8316 1 = true := by
  decide +kernel

private theorem step8317 : checkRange pool (compiled 11) program 8317 2 = true := by
  decide +kernel

private theorem step8319 : checkRange pool (compiled 11) program 8319 2 = true := by
  decide +kernel

private theorem step8321 : checkRange pool (compiled 11) program 8321 2 = true := by
  decide +kernel

private theorem step8323 : checkRange pool (compiled 11) program 8323 1 = true := by
  decide +kernel

private theorem step8324 : checkRange pool (compiled 11) program 8324 1 = true := by
  decide +kernel

private theorem step8325 : checkRange pool (compiled 11) program 8325 1 = true := by
  decide +kernel

private theorem step8326 : checkRange pool (compiled 11) program 8326 1 = true := by
  decide +kernel

private theorem step8327 : checkRange pool (compiled 11) program 8327 3 = true := by
  decide +kernel

private theorem step8330 : checkRange pool (compiled 11) program 8330 1 = true := by
  decide +kernel

private theorem step8331 : checkRange pool (compiled 11) program 8331 1 = true := by
  decide +kernel

private theorem step8332 : checkRange pool (compiled 11) program 8332 1 = true := by
  decide +kernel

private theorem step8333 : checkRange pool (compiled 11) program 8333 1 = true := by
  decide +kernel

private theorem step8334 : checkRange pool (compiled 11) program 8334 2 = true := by
  decide +kernel

private theorem step8336 : checkRange pool (compiled 11) program 8336 1 = true := by
  decide +kernel

private theorem step8337 : checkRange pool (compiled 11) program 8337 1 = true := by
  decide +kernel

private theorem step8338 : checkRange pool (compiled 11) program 8338 1 = true := by
  decide +kernel

private theorem step8339 : checkRange pool (compiled 11) program 8339 1 = true := by
  decide +kernel

private theorem step8340 : checkRange pool (compiled 11) program 8340 1 = true := by
  decide +kernel

private theorem step8341 : checkRange pool (compiled 11) program 8341 1 = true := by
  decide +kernel

private theorem step8342 : checkRange pool (compiled 11) program 8342 1 = true := by
  decide +kernel

private theorem step8343 : checkRange pool (compiled 11) program 8343 1 = true := by
  decide +kernel

private theorem step8344 : checkRange pool (compiled 11) program 8344 1 = true := by
  decide +kernel

private theorem step8345 : checkRange pool (compiled 11) program 8345 1 = true := by
  decide +kernel

private theorem step8346 : checkRange pool (compiled 11) program 8346 5 = true := by
  decide +kernel

private theorem step8351 : checkRange pool (compiled 11) program 8351 2 = true := by
  decide +kernel

private theorem step8353 : checkRange pool (compiled 11) program 8353 1 = true := by
  decide +kernel

private theorem step8354 : checkRange pool (compiled 11) program 8354 1 = true := by
  decide +kernel

private theorem step8355 : checkRange pool (compiled 11) program 8355 1 = true := by
  decide +kernel

private theorem step8356 : checkRange pool (compiled 11) program 8356 1 = true := by
  decide +kernel

private theorem step8357 : checkRange pool (compiled 11) program 8357 1 = true := by
  decide +kernel

private theorem step8358 : checkRange pool (compiled 11) program 8358 1 = true := by
  decide +kernel

private theorem step8359 : checkRange pool (compiled 11) program 8359 1 = true := by
  decide +kernel

private theorem step8360 : checkRange pool (compiled 11) program 8360 1 = true := by
  decide +kernel

private theorem step8361 : checkRange pool (compiled 11) program 8361 1 = true := by
  decide +kernel

private theorem step8362 : checkRange pool (compiled 11) program 8362 2 = true := by
  decide +kernel

private theorem step8364 : checkRange pool (compiled 11) program 8364 1 = true := by
  decide +kernel

private theorem step8365 : checkRange pool (compiled 11) program 8365 1 = true := by
  decide +kernel

private theorem step8366 : checkRange pool (compiled 11) program 8366 1 = true := by
  decide +kernel

private theorem step8367 : checkRange pool (compiled 11) program 8367 1 = true := by
  decide +kernel

theorem valid8296 (i : ℕ) (lo : 8296 ≤ i) (hi : i < 8368) :
    valid pool (compiled 11) program i = true := by
  by_cases cut8333 : i < 8333
  · by_cases cut8310 : i < 8310
    · by_cases cut8303 : i < 8303
      · by_cases cut8299 : i < 8299
        · by_cases cut8297 : i < 8297
          · exact checkRange_at step8296 (by omega) (by omega)
          · by_cases cut8298 : i < 8298
            · exact checkRange_at step8297 (by omega) (by omega)
            · exact checkRange_at step8298 (by omega) (by omega)
        · by_cases cut8300 : i < 8300
          · exact checkRange_at step8299 (by omega) (by omega)
          · by_cases cut8302 : i < 8302
            · exact checkRange_at step8300 (by omega) (by omega)
            · exact checkRange_at step8302 (by omega) (by omega)
      · by_cases cut8306 : i < 8306
        · by_cases cut8304 : i < 8304
          · exact checkRange_at step8303 (by omega) (by omega)
          · by_cases cut8305 : i < 8305
            · exact checkRange_at step8304 (by omega) (by omega)
            · exact checkRange_at step8305 (by omega) (by omega)
        · by_cases cut8308 : i < 8308
          · by_cases cut8307 : i < 8307
            · exact checkRange_at step8306 (by omega) (by omega)
            · exact checkRange_at step8307 (by omega) (by omega)
          · by_cases cut8309 : i < 8309
            · exact checkRange_at step8308 (by omega) (by omega)
            · exact checkRange_at step8309 (by omega) (by omega)
    · by_cases cut8324 : i < 8324
      · by_cases cut8317 : i < 8317
        · by_cases cut8313 : i < 8313
          · exact checkRange_at step8310 (by omega) (by omega)
          · by_cases cut8316 : i < 8316
            · exact checkRange_at step8313 (by omega) (by omega)
            · exact checkRange_at step8316 (by omega) (by omega)
        · by_cases cut8321 : i < 8321
          · by_cases cut8319 : i < 8319
            · exact checkRange_at step8317 (by omega) (by omega)
            · exact checkRange_at step8319 (by omega) (by omega)
          · by_cases cut8323 : i < 8323
            · exact checkRange_at step8321 (by omega) (by omega)
            · exact checkRange_at step8323 (by omega) (by omega)
      · by_cases cut8327 : i < 8327
        · by_cases cut8325 : i < 8325
          · exact checkRange_at step8324 (by omega) (by omega)
          · by_cases cut8326 : i < 8326
            · exact checkRange_at step8325 (by omega) (by omega)
            · exact checkRange_at step8326 (by omega) (by omega)
        · by_cases cut8331 : i < 8331
          · by_cases cut8330 : i < 8330
            · exact checkRange_at step8327 (by omega) (by omega)
            · exact checkRange_at step8330 (by omega) (by omega)
          · by_cases cut8332 : i < 8332
            · exact checkRange_at step8331 (by omega) (by omega)
            · exact checkRange_at step8332 (by omega) (by omega)
  · by_cases cut8353 : i < 8353
    · by_cases cut8341 : i < 8341
      · by_cases cut8337 : i < 8337
        · by_cases cut8334 : i < 8334
          · exact checkRange_at step8333 (by omega) (by omega)
          · by_cases cut8336 : i < 8336
            · exact checkRange_at step8334 (by omega) (by omega)
            · exact checkRange_at step8336 (by omega) (by omega)
        · by_cases cut8339 : i < 8339
          · by_cases cut8338 : i < 8338
            · exact checkRange_at step8337 (by omega) (by omega)
            · exact checkRange_at step8338 (by omega) (by omega)
          · by_cases cut8340 : i < 8340
            · exact checkRange_at step8339 (by omega) (by omega)
            · exact checkRange_at step8340 (by omega) (by omega)
      · by_cases cut8344 : i < 8344
        · by_cases cut8342 : i < 8342
          · exact checkRange_at step8341 (by omega) (by omega)
          · by_cases cut8343 : i < 8343
            · exact checkRange_at step8342 (by omega) (by omega)
            · exact checkRange_at step8343 (by omega) (by omega)
        · by_cases cut8346 : i < 8346
          · by_cases cut8345 : i < 8345
            · exact checkRange_at step8344 (by omega) (by omega)
            · exact checkRange_at step8345 (by omega) (by omega)
          · by_cases cut8351 : i < 8351
            · exact checkRange_at step8346 (by omega) (by omega)
            · exact checkRange_at step8351 (by omega) (by omega)
    · by_cases cut8360 : i < 8360
      · by_cases cut8356 : i < 8356
        · by_cases cut8354 : i < 8354
          · exact checkRange_at step8353 (by omega) (by omega)
          · by_cases cut8355 : i < 8355
            · exact checkRange_at step8354 (by omega) (by omega)
            · exact checkRange_at step8355 (by omega) (by omega)
        · by_cases cut8358 : i < 8358
          · by_cases cut8357 : i < 8357
            · exact checkRange_at step8356 (by omega) (by omega)
            · exact checkRange_at step8357 (by omega) (by omega)
          · by_cases cut8359 : i < 8359
            · exact checkRange_at step8358 (by omega) (by omega)
            · exact checkRange_at step8359 (by omega) (by omega)
      · by_cases cut8364 : i < 8364
        · by_cases cut8361 : i < 8361
          · exact checkRange_at step8360 (by omega) (by omega)
          · by_cases cut8362 : i < 8362
            · exact checkRange_at step8361 (by omega) (by omega)
            · exact checkRange_at step8362 (by omega) (by omega)
        · by_cases cut8366 : i < 8366
          · by_cases cut8365 : i < 8365
            · exact checkRange_at step8364 (by omega) (by omega)
            · exact checkRange_at step8365 (by omega) (by omega)
          · by_cases cut8367 : i < 8367
            · exact checkRange_at step8366 (by omega) (by omega)
            · exact checkRange_at step8367 (by omega) (by omega)

end FreezeTag.Disk.Boundary.Certified.N11
