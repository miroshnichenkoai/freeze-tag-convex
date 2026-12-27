import FreezeTag.Boundary.RelayModel
import FreezeTag.Boundary.Certified.N16.Program

namespace FreezeTag.Disk.Boundary.Certified.N16
open FreezeTag.Disk.Boundary.Certificate

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

private theorem step16283 : checkRange pool (compiledRelays 16) program 16283 1 = true := by
  decide +kernel

private theorem step16284 : checkRange pool (compiledRelays 16) program 16284 1 = true := by
  decide +kernel

private theorem step16285 : checkRange pool (compiledRelays 16) program 16285 1 = true := by
  decide +kernel

private theorem step16286 : checkRange pool (compiledRelays 16) program 16286 1 = true := by
  decide +kernel

private theorem step16287 : checkRange pool (compiledRelays 16) program 16287 1 = true := by
  decide +kernel

private theorem step16288 : checkRange pool (compiledRelays 16) program 16288 1 = true := by
  decide +kernel

private theorem step16289 : checkRange pool (compiledRelays 16) program 16289 1 = true := by
  decide +kernel

private theorem step16290 : checkRange pool (compiledRelays 16) program 16290 1 = true := by
  decide +kernel

private theorem step16291 : checkRange pool (compiledRelays 16) program 16291 2 = true := by
  decide +kernel

private theorem step16293 : checkRange pool (compiledRelays 16) program 16293 2 = true := by
  decide +kernel

private theorem step16295 : checkRange pool (compiledRelays 16) program 16295 3 = true := by
  decide +kernel

private theorem step16298 : checkRange pool (compiledRelays 16) program 16298 13 = true := by
  decide +kernel

private theorem step16311 : checkRange pool (compiledRelays 16) program 16311 2 = true := by
  decide +kernel

private theorem step16313 : checkRange pool (compiledRelays 16) program 16313 3 = true := by
  decide +kernel

private theorem step16316 : checkRange pool (compiledRelays 16) program 16316 48 = true := by
  decide +kernel

private theorem step16364 : checkRange pool (compiledRelays 16) program 16364 48 = true := by
  decide +kernel

private theorem step16412 : checkRange pool (compiledRelays 16) program 16412 48 = true := by
  decide +kernel

private theorem step16460 : checkRange pool (compiledRelays 16) program 16460 48 = true := by
  decide +kernel

private theorem step16508 : checkRange pool (compiledRelays 16) program 16508 48 = true := by
  decide +kernel

private theorem step16556 : checkRange pool (compiledRelays 16) program 16556 19 = true := by
  decide +kernel

private theorem step16575 : checkRange pool (compiledRelays 16) program 16575 4 = true := by
  decide +kernel

private theorem step16579 : checkRange pool (compiledRelays 16) program 16579 11 = true := by
  decide +kernel

private theorem step16590 : checkRange pool (compiledRelays 16) program 16590 1 = true := by
  decide +kernel

private theorem step16591 : checkRange pool (compiledRelays 16) program 16591 1 = true := by
  decide +kernel

private theorem step16592 : checkRange pool (compiledRelays 16) program 16592 1 = true := by
  decide +kernel

private theorem step16593 : checkRange pool (compiledRelays 16) program 16593 1 = true := by
  decide +kernel

private theorem step16594 : checkRange pool (compiledRelays 16) program 16594 1 = true := by
  decide +kernel

private theorem step16595 : checkRange pool (compiledRelays 16) program 16595 1 = true := by
  decide +kernel

private theorem step16596 : checkRange pool (compiledRelays 16) program 16596 1 = true := by
  decide +kernel

private theorem step16597 : checkRange pool (compiledRelays 16) program 16597 1 = true := by
  decide +kernel

private theorem step16598 : checkRange pool (compiledRelays 16) program 16598 1 = true := by
  decide +kernel

private theorem step16599 : checkRange pool (compiledRelays 16) program 16599 1 = true := by
  decide +kernel

private theorem step16600 : checkRange pool (compiledRelays 16) program 16600 1 = true := by
  decide +kernel

private theorem step16601 : checkRange pool (compiledRelays 16) program 16601 1 = true := by
  decide +kernel

private theorem step16602 : checkRange pool (compiledRelays 16) program 16602 2 = true := by
  decide +kernel

private theorem step16604 : checkRange pool (compiledRelays 16) program 16604 2 = true := by
  decide +kernel

private theorem step16606 : checkRange pool (compiledRelays 16) program 16606 3 = true := by
  decide +kernel

private theorem step16609 : checkRange pool (compiledRelays 16) program 16609 13 = true := by
  decide +kernel

private theorem step16622 : checkRange pool (compiledRelays 16) program 16622 2 = true := by
  decide +kernel

private theorem step16624 : checkRange pool (compiledRelays 16) program 16624 3 = true := by
  decide +kernel

private theorem step16627 : checkRange pool (compiledRelays 16) program 16627 16 = true := by
  decide +kernel

private theorem step16643 : checkRange pool (compiledRelays 16) program 16643 48 = true := by
  decide +kernel

private theorem step16691 : checkRange pool (compiledRelays 16) program 16691 48 = true := by
  decide +kernel

private theorem step16739 : checkRange pool (compiledRelays 16) program 16739 48 = true := by
  decide +kernel

private theorem step16787 : checkRange pool (compiledRelays 16) program 16787 48 = true := by
  decide +kernel

private theorem step16835 : checkRange pool (compiledRelays 16) program 16835 24 = true := by
  decide +kernel

private theorem step16859 : checkRange pool (compiledRelays 16) program 16859 3 = true := by
  decide +kernel

private theorem step16862 : checkRange pool (compiledRelays 16) program 16862 23 = true := by
  decide +kernel

private theorem step16885 : checkRange pool (compiledRelays 16) program 16885 3 = true := by
  decide +kernel

private theorem step16888 : checkRange pool (compiledRelays 16) program 16888 33 = true := by
  decide +kernel

private theorem step16921 : checkRange pool (compiledRelays 16) program 16921 18 = true := by
  decide +kernel

private theorem step16939 : checkRange pool (compiledRelays 16) program 16939 1 = true := by
  decide +kernel

private theorem step16940 : checkRange pool (compiledRelays 16) program 16940 1 = true := by
  decide +kernel

private theorem step16941 : checkRange pool (compiledRelays 16) program 16941 1 = true := by
  decide +kernel

private theorem step16942 : checkRange pool (compiledRelays 16) program 16942 1 = true := by
  decide +kernel

theorem valid16283 (i : ℕ) (lo : 16283 ≤ i) (hi : i < 16943) :
    valid pool (compiledRelays 16) program i = true := by
  by_cases cut16595 : i < 16595
  · by_cases cut16313 : i < 16313
    · by_cases cut16289 : i < 16289
      · by_cases cut16286 : i < 16286
        · by_cases cut16284 : i < 16284
          · exact checkRange_at step16283 (by omega) (by omega)
          · by_cases cut16285 : i < 16285
            · exact checkRange_at step16284 (by omega) (by omega)
            · exact checkRange_at step16285 (by omega) (by omega)
        · by_cases cut16287 : i < 16287
          · exact checkRange_at step16286 (by omega) (by omega)
          · by_cases cut16288 : i < 16288
            · exact checkRange_at step16287 (by omega) (by omega)
            · exact checkRange_at step16288 (by omega) (by omega)
      · by_cases cut16293 : i < 16293
        · by_cases cut16290 : i < 16290
          · exact checkRange_at step16289 (by omega) (by omega)
          · by_cases cut16291 : i < 16291
            · exact checkRange_at step16290 (by omega) (by omega)
            · exact checkRange_at step16291 (by omega) (by omega)
        · by_cases cut16298 : i < 16298
          · by_cases cut16295 : i < 16295
            · exact checkRange_at step16293 (by omega) (by omega)
            · exact checkRange_at step16295 (by omega) (by omega)
          · by_cases cut16311 : i < 16311
            · exact checkRange_at step16298 (by omega) (by omega)
            · exact checkRange_at step16311 (by omega) (by omega)
    · by_cases cut16575 : i < 16575
      · by_cases cut16412 : i < 16412
        · by_cases cut16316 : i < 16316
          · exact checkRange_at step16313 (by omega) (by omega)
          · by_cases cut16364 : i < 16364
            · exact checkRange_at step16316 (by omega) (by omega)
            · exact checkRange_at step16364 (by omega) (by omega)
        · by_cases cut16508 : i < 16508
          · by_cases cut16460 : i < 16460
            · exact checkRange_at step16412 (by omega) (by omega)
            · exact checkRange_at step16460 (by omega) (by omega)
          · by_cases cut16556 : i < 16556
            · exact checkRange_at step16508 (by omega) (by omega)
            · exact checkRange_at step16556 (by omega) (by omega)
      · by_cases cut16591 : i < 16591
        · by_cases cut16579 : i < 16579
          · exact checkRange_at step16575 (by omega) (by omega)
          · by_cases cut16590 : i < 16590
            · exact checkRange_at step16579 (by omega) (by omega)
            · exact checkRange_at step16590 (by omega) (by omega)
        · by_cases cut16593 : i < 16593
          · by_cases cut16592 : i < 16592
            · exact checkRange_at step16591 (by omega) (by omega)
            · exact checkRange_at step16592 (by omega) (by omega)
          · by_cases cut16594 : i < 16594
            · exact checkRange_at step16593 (by omega) (by omega)
            · exact checkRange_at step16594 (by omega) (by omega)
  · by_cases cut16643 : i < 16643
    · by_cases cut16602 : i < 16602
      · by_cases cut16598 : i < 16598
        · by_cases cut16596 : i < 16596
          · exact checkRange_at step16595 (by omega) (by omega)
          · by_cases cut16597 : i < 16597
            · exact checkRange_at step16596 (by omega) (by omega)
            · exact checkRange_at step16597 (by omega) (by omega)
        · by_cases cut16600 : i < 16600
          · by_cases cut16599 : i < 16599
            · exact checkRange_at step16598 (by omega) (by omega)
            · exact checkRange_at step16599 (by omega) (by omega)
          · by_cases cut16601 : i < 16601
            · exact checkRange_at step16600 (by omega) (by omega)
            · exact checkRange_at step16601 (by omega) (by omega)
      · by_cases cut16609 : i < 16609
        · by_cases cut16604 : i < 16604
          · exact checkRange_at step16602 (by omega) (by omega)
          · by_cases cut16606 : i < 16606
            · exact checkRange_at step16604 (by omega) (by omega)
            · exact checkRange_at step16606 (by omega) (by omega)
        · by_cases cut16624 : i < 16624
          · by_cases cut16622 : i < 16622
            · exact checkRange_at step16609 (by omega) (by omega)
            · exact checkRange_at step16622 (by omega) (by omega)
          · by_cases cut16627 : i < 16627
            · exact checkRange_at step16624 (by omega) (by omega)
            · exact checkRange_at step16627 (by omega) (by omega)
    · by_cases cut16885 : i < 16885
      · by_cases cut16787 : i < 16787
        · by_cases cut16691 : i < 16691
          · exact checkRange_at step16643 (by omega) (by omega)
          · by_cases cut16739 : i < 16739
            · exact checkRange_at step16691 (by omega) (by omega)
            · exact checkRange_at step16739 (by omega) (by omega)
        · by_cases cut16859 : i < 16859
          · by_cases cut16835 : i < 16835
            · exact checkRange_at step16787 (by omega) (by omega)
            · exact checkRange_at step16835 (by omega) (by omega)
          · by_cases cut16862 : i < 16862
            · exact checkRange_at step16859 (by omega) (by omega)
            · exact checkRange_at step16862 (by omega) (by omega)
      · by_cases cut16939 : i < 16939
        · by_cases cut16888 : i < 16888
          · exact checkRange_at step16885 (by omega) (by omega)
          · by_cases cut16921 : i < 16921
            · exact checkRange_at step16888 (by omega) (by omega)
            · exact checkRange_at step16921 (by omega) (by omega)
        · by_cases cut16941 : i < 16941
          · by_cases cut16940 : i < 16940
            · exact checkRange_at step16939 (by omega) (by omega)
            · exact checkRange_at step16940 (by omega) (by omega)
          · by_cases cut16942 : i < 16942
            · exact checkRange_at step16941 (by omega) (by omega)
            · exact checkRange_at step16942 (by omega) (by omega)

end FreezeTag.Disk.Boundary.Certified.N16
