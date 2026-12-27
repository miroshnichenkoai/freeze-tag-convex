import FreezeTag.Boundary.RelayModel
import FreezeTag.Boundary.Certified.N15.Program

namespace FreezeTag.Disk.Boundary.Certified.N15
open FreezeTag.Disk.Boundary.Certificate

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

private theorem step19860 : checkRange pool (compiledRelays 15) program 19860 48 = true := by
  decide +kernel

private theorem step19908 : checkRange pool (compiledRelays 15) program 19908 48 = true := by
  decide +kernel

private theorem step19956 : checkRange pool (compiledRelays 15) program 19956 48 = true := by
  decide +kernel

private theorem step20004 : checkRange pool (compiledRelays 15) program 20004 48 = true := by
  decide +kernel

private theorem step20052 : checkRange pool (compiledRelays 15) program 20052 48 = true := by
  decide +kernel

private theorem step20100 : checkRange pool (compiledRelays 15) program 20100 48 = true := by
  decide +kernel

private theorem step20148 : checkRange pool (compiledRelays 15) program 20148 48 = true := by
  decide +kernel

private theorem step20196 : checkRange pool (compiledRelays 15) program 20196 48 = true := by
  decide +kernel

private theorem step20244 : checkRange pool (compiledRelays 15) program 20244 48 = true := by
  decide +kernel

private theorem step20292 : checkRange pool (compiledRelays 15) program 20292 11 = true := by
  decide +kernel

private theorem step20303 : checkRange pool (compiledRelays 15) program 20303 1 = true := by
  decide +kernel

private theorem step20304 : checkRange pool (compiledRelays 15) program 20304 1 = true := by
  decide +kernel

private theorem step20305 : checkRange pool (compiledRelays 15) program 20305 1 = true := by
  decide +kernel

private theorem step20306 : checkRange pool (compiledRelays 15) program 20306 1 = true := by
  decide +kernel

private theorem step20307 : checkRange pool (compiledRelays 15) program 20307 1 = true := by
  decide +kernel

private theorem step20308 : checkRange pool (compiledRelays 15) program 20308 1 = true := by
  decide +kernel

private theorem step20309 : checkRange pool (compiledRelays 15) program 20309 1 = true := by
  decide +kernel

private theorem step20310 : checkRange pool (compiledRelays 15) program 20310 2 = true := by
  decide +kernel

private theorem step20312 : checkRange pool (compiledRelays 15) program 20312 2 = true := by
  decide +kernel

private theorem step20314 : checkRange pool (compiledRelays 15) program 20314 2 = true := by
  decide +kernel

private theorem step20316 : checkRange pool (compiledRelays 15) program 20316 3 = true := by
  decide +kernel

private theorem step20319 : checkRange pool (compiledRelays 15) program 20319 48 = true := by
  decide +kernel

private theorem step20367 : checkRange pool (compiledRelays 15) program 20367 2 = true := by
  decide +kernel

private theorem step20369 : checkRange pool (compiledRelays 15) program 20369 2 = true := by
  decide +kernel

private theorem step20371 : checkRange pool (compiledRelays 15) program 20371 3 = true := by
  decide +kernel

private theorem step20374 : checkRange pool (compiledRelays 15) program 20374 14 = true := by
  decide +kernel

private theorem step20388 : checkRange pool (compiledRelays 15) program 20388 3 = true := by
  decide +kernel

private theorem step20391 : checkRange pool (compiledRelays 15) program 20391 48 = true := by
  decide +kernel

private theorem step20439 : checkRange pool (compiledRelays 15) program 20439 48 = true := by
  decide +kernel

private theorem step20487 : checkRange pool (compiledRelays 15) program 20487 11 = true := by
  decide +kernel

private theorem step20498 : checkRange pool (compiledRelays 15) program 20498 1 = true := by
  decide +kernel

private theorem step20499 : checkRange pool (compiledRelays 15) program 20499 1 = true := by
  decide +kernel

private theorem step20500 : checkRange pool (compiledRelays 15) program 20500 2 = true := by
  decide +kernel

private theorem step20502 : checkRange pool (compiledRelays 15) program 20502 2 = true := by
  decide +kernel

private theorem step20504 : checkRange pool (compiledRelays 15) program 20504 2 = true := by
  decide +kernel

private theorem step20506 : checkRange pool (compiledRelays 15) program 20506 3 = true := by
  decide +kernel

private theorem step20509 : checkRange pool (compiledRelays 15) program 20509 48 = true := by
  decide +kernel

private theorem step20557 : checkRange pool (compiledRelays 15) program 20557 40 = true := by
  decide +kernel

private theorem step20597 : checkRange pool (compiledRelays 15) program 20597 14 = true := by
  decide +kernel

private theorem step20611 : checkRange pool (compiledRelays 15) program 20611 3 = true := by
  decide +kernel

private theorem step20614 : checkRange pool (compiledRelays 15) program 20614 47 = true := by
  decide +kernel

private theorem step20661 : checkRange pool (compiledRelays 15) program 20661 14 = true := by
  decide +kernel

private theorem step20675 : checkRange pool (compiledRelays 15) program 20675 4 = true := by
  decide +kernel

private theorem step20679 : checkRange pool (compiledRelays 15) program 20679 12 = true := by
  decide +kernel

private theorem step20691 : checkRange pool (compiledRelays 15) program 20691 22 = true := by
  decide +kernel

private theorem step20713 : checkRange pool (compiledRelays 15) program 20713 3 = true := by
  decide +kernel

private theorem step20716 : checkRange pool (compiledRelays 15) program 20716 48 = true := by
  decide +kernel

private theorem step20764 : checkRange pool (compiledRelays 15) program 20764 3 = true := by
  decide +kernel

private theorem step20767 : checkRange pool (compiledRelays 15) program 20767 4 = true := by
  decide +kernel

private theorem step20771 : checkRange pool (compiledRelays 15) program 20771 38 = true := by
  decide +kernel

private theorem step20809 : checkRange pool (compiledRelays 15) program 20809 3 = true := by
  decide +kernel

private theorem step20812 : checkRange pool (compiledRelays 15) program 20812 23 = true := by
  decide +kernel

private theorem step20835 : checkRange pool (compiledRelays 15) program 20835 3 = true := by
  decide +kernel

private theorem step20838 : checkRange pool (compiledRelays 15) program 20838 48 = true := by
  decide +kernel

private theorem step20886 : checkRange pool (compiledRelays 15) program 20886 48 = true := by
  decide +kernel

theorem valid19860 (i : ℕ) (lo : 19860 ≤ i) (hi : i < 20934) :
    valid pool (compiledRelays 15) program i = true := by
  by_cases cut20391 : i < 20391
  · by_cases cut20306 : i < 20306
    · by_cases cut20148 : i < 20148
      · by_cases cut20004 : i < 20004
        · by_cases cut19908 : i < 19908
          · exact checkRange_at step19860 (by omega) (by omega)
          · by_cases cut19956 : i < 19956
            · exact checkRange_at step19908 (by omega) (by omega)
            · exact checkRange_at step19956 (by omega) (by omega)
        · by_cases cut20052 : i < 20052
          · exact checkRange_at step20004 (by omega) (by omega)
          · by_cases cut20100 : i < 20100
            · exact checkRange_at step20052 (by omega) (by omega)
            · exact checkRange_at step20100 (by omega) (by omega)
      · by_cases cut20292 : i < 20292
        · by_cases cut20196 : i < 20196
          · exact checkRange_at step20148 (by omega) (by omega)
          · by_cases cut20244 : i < 20244
            · exact checkRange_at step20196 (by omega) (by omega)
            · exact checkRange_at step20244 (by omega) (by omega)
        · by_cases cut20304 : i < 20304
          · by_cases cut20303 : i < 20303
            · exact checkRange_at step20292 (by omega) (by omega)
            · exact checkRange_at step20303 (by omega) (by omega)
          · by_cases cut20305 : i < 20305
            · exact checkRange_at step20304 (by omega) (by omega)
            · exact checkRange_at step20305 (by omega) (by omega)
    · by_cases cut20316 : i < 20316
      · by_cases cut20309 : i < 20309
        · by_cases cut20307 : i < 20307
          · exact checkRange_at step20306 (by omega) (by omega)
          · by_cases cut20308 : i < 20308
            · exact checkRange_at step20307 (by omega) (by omega)
            · exact checkRange_at step20308 (by omega) (by omega)
        · by_cases cut20312 : i < 20312
          · by_cases cut20310 : i < 20310
            · exact checkRange_at step20309 (by omega) (by omega)
            · exact checkRange_at step20310 (by omega) (by omega)
          · by_cases cut20314 : i < 20314
            · exact checkRange_at step20312 (by omega) (by omega)
            · exact checkRange_at step20314 (by omega) (by omega)
      · by_cases cut20369 : i < 20369
        · by_cases cut20319 : i < 20319
          · exact checkRange_at step20316 (by omega) (by omega)
          · by_cases cut20367 : i < 20367
            · exact checkRange_at step20319 (by omega) (by omega)
            · exact checkRange_at step20367 (by omega) (by omega)
        · by_cases cut20374 : i < 20374
          · by_cases cut20371 : i < 20371
            · exact checkRange_at step20369 (by omega) (by omega)
            · exact checkRange_at step20371 (by omega) (by omega)
          · by_cases cut20388 : i < 20388
            · exact checkRange_at step20374 (by omega) (by omega)
            · exact checkRange_at step20388 (by omega) (by omega)
  · by_cases cut20661 : i < 20661
    · by_cases cut20504 : i < 20504
      · by_cases cut20498 : i < 20498
        · by_cases cut20439 : i < 20439
          · exact checkRange_at step20391 (by omega) (by omega)
          · by_cases cut20487 : i < 20487
            · exact checkRange_at step20439 (by omega) (by omega)
            · exact checkRange_at step20487 (by omega) (by omega)
        · by_cases cut20500 : i < 20500
          · by_cases cut20499 : i < 20499
            · exact checkRange_at step20498 (by omega) (by omega)
            · exact checkRange_at step20499 (by omega) (by omega)
          · by_cases cut20502 : i < 20502
            · exact checkRange_at step20500 (by omega) (by omega)
            · exact checkRange_at step20502 (by omega) (by omega)
      · by_cases cut20557 : i < 20557
        · by_cases cut20506 : i < 20506
          · exact checkRange_at step20504 (by omega) (by omega)
          · by_cases cut20509 : i < 20509
            · exact checkRange_at step20506 (by omega) (by omega)
            · exact checkRange_at step20509 (by omega) (by omega)
        · by_cases cut20611 : i < 20611
          · by_cases cut20597 : i < 20597
            · exact checkRange_at step20557 (by omega) (by omega)
            · exact checkRange_at step20597 (by omega) (by omega)
          · by_cases cut20614 : i < 20614
            · exact checkRange_at step20611 (by omega) (by omega)
            · exact checkRange_at step20614 (by omega) (by omega)
    · by_cases cut20767 : i < 20767
      · by_cases cut20691 : i < 20691
        · by_cases cut20675 : i < 20675
          · exact checkRange_at step20661 (by omega) (by omega)
          · by_cases cut20679 : i < 20679
            · exact checkRange_at step20675 (by omega) (by omega)
            · exact checkRange_at step20679 (by omega) (by omega)
        · by_cases cut20716 : i < 20716
          · by_cases cut20713 : i < 20713
            · exact checkRange_at step20691 (by omega) (by omega)
            · exact checkRange_at step20713 (by omega) (by omega)
          · by_cases cut20764 : i < 20764
            · exact checkRange_at step20716 (by omega) (by omega)
            · exact checkRange_at step20764 (by omega) (by omega)
      · by_cases cut20812 : i < 20812
        · by_cases cut20771 : i < 20771
          · exact checkRange_at step20767 (by omega) (by omega)
          · by_cases cut20809 : i < 20809
            · exact checkRange_at step20771 (by omega) (by omega)
            · exact checkRange_at step20809 (by omega) (by omega)
        · by_cases cut20838 : i < 20838
          · by_cases cut20835 : i < 20835
            · exact checkRange_at step20812 (by omega) (by omega)
            · exact checkRange_at step20835 (by omega) (by omega)
          · by_cases cut20886 : i < 20886
            · exact checkRange_at step20838 (by omega) (by omega)
            · exact checkRange_at step20886 (by omega) (by omega)

end FreezeTag.Disk.Boundary.Certified.N15
