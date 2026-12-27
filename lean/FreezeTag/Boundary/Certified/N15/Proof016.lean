import FreezeTag.Boundary.RelayModel
import FreezeTag.Boundary.Certified.N15.Program

namespace FreezeTag.Disk.Boundary.Certified.N15
open FreezeTag.Disk.Boundary.Certificate

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

private theorem step23055 : checkRange pool (compiledRelays 15) program 23055 1 = true := by
  decide +kernel

private theorem step23056 : checkRange pool (compiledRelays 15) program 23056 1 = true := by
  decide +kernel

private theorem step23057 : checkRange pool (compiledRelays 15) program 23057 1 = true := by
  decide +kernel

private theorem step23058 : checkRange pool (compiledRelays 15) program 23058 1 = true := by
  decide +kernel

private theorem step23059 : checkRange pool (compiledRelays 15) program 23059 7 = true := by
  decide +kernel

private theorem step23066 : checkRange pool (compiledRelays 15) program 23066 48 = true := by
  decide +kernel

private theorem step23114 : checkRange pool (compiledRelays 15) program 23114 48 = true := by
  decide +kernel

private theorem step23162 : checkRange pool (compiledRelays 15) program 23162 48 = true := by
  decide +kernel

private theorem step23210 : checkRange pool (compiledRelays 15) program 23210 40 = true := by
  decide +kernel

private theorem step23250 : checkRange pool (compiledRelays 15) program 23250 3 = true := by
  decide +kernel

private theorem step23253 : checkRange pool (compiledRelays 15) program 23253 13 = true := by
  decide +kernel

private theorem step23266 : checkRange pool (compiledRelays 15) program 23266 1 = true := by
  decide +kernel

private theorem step23267 : checkRange pool (compiledRelays 15) program 23267 1 = true := by
  decide +kernel

private theorem step23268 : checkRange pool (compiledRelays 15) program 23268 2 = true := by
  decide +kernel

private theorem step23270 : checkRange pool (compiledRelays 15) program 23270 2 = true := by
  decide +kernel

private theorem step23272 : checkRange pool (compiledRelays 15) program 23272 4 = true := by
  decide +kernel

private theorem step23276 : checkRange pool (compiledRelays 15) program 23276 1 = true := by
  decide +kernel

private theorem step23277 : checkRange pool (compiledRelays 15) program 23277 2 = true := by
  decide +kernel

private theorem step23279 : checkRange pool (compiledRelays 15) program 23279 9 = true := by
  decide +kernel

private theorem step23288 : checkRange pool (compiledRelays 15) program 23288 4 = true := by
  decide +kernel

private theorem step23292 : checkRange pool (compiledRelays 15) program 23292 3 = true := by
  decide +kernel

private theorem step23295 : checkRange pool (compiledRelays 15) program 23295 1 = true := by
  decide +kernel

private theorem step23296 : checkRange pool (compiledRelays 15) program 23296 2 = true := by
  decide +kernel

private theorem step23298 : checkRange pool (compiledRelays 15) program 23298 2 = true := by
  decide +kernel

private theorem step23300 : checkRange pool (compiledRelays 15) program 23300 10 = true := by
  decide +kernel

private theorem step23310 : checkRange pool (compiledRelays 15) program 23310 1 = true := by
  decide +kernel

private theorem step23311 : checkRange pool (compiledRelays 15) program 23311 2 = true := by
  decide +kernel

private theorem step23313 : checkRange pool (compiledRelays 15) program 23313 28 = true := by
  decide +kernel

private theorem step23341 : checkRange pool (compiledRelays 15) program 23341 48 = true := by
  decide +kernel

private theorem step23389 : checkRange pool (compiledRelays 15) program 23389 48 = true := by
  decide +kernel

private theorem step23437 : checkRange pool (compiledRelays 15) program 23437 48 = true := by
  decide +kernel

private theorem step23485 : checkRange pool (compiledRelays 15) program 23485 48 = true := by
  decide +kernel

private theorem step23533 : checkRange pool (compiledRelays 15) program 23533 11 = true := by
  decide +kernel

private theorem step23544 : checkRange pool (compiledRelays 15) program 23544 1 = true := by
  decide +kernel

private theorem step23545 : checkRange pool (compiledRelays 15) program 23545 1 = true := by
  decide +kernel

private theorem step23546 : checkRange pool (compiledRelays 15) program 23546 1 = true := by
  decide +kernel

private theorem step23547 : checkRange pool (compiledRelays 15) program 23547 1 = true := by
  decide +kernel

private theorem step23548 : checkRange pool (compiledRelays 15) program 23548 1 = true := by
  decide +kernel

private theorem step23549 : checkRange pool (compiledRelays 15) program 23549 1 = true := by
  decide +kernel

private theorem step23550 : checkRange pool (compiledRelays 15) program 23550 1 = true := by
  decide +kernel

private theorem step23551 : checkRange pool (compiledRelays 15) program 23551 1 = true := by
  decide +kernel

private theorem step23552 : checkRange pool (compiledRelays 15) program 23552 1 = true := by
  decide +kernel

private theorem step23553 : checkRange pool (compiledRelays 15) program 23553 1 = true := by
  decide +kernel

private theorem step23554 : checkRange pool (compiledRelays 15) program 23554 1 = true := by
  decide +kernel

private theorem step23555 : checkRange pool (compiledRelays 15) program 23555 2 = true := by
  decide +kernel

private theorem step23557 : checkRange pool (compiledRelays 15) program 23557 2 = true := by
  decide +kernel

private theorem step23559 : checkRange pool (compiledRelays 15) program 23559 3 = true := by
  decide +kernel

private theorem step23562 : checkRange pool (compiledRelays 15) program 23562 22 = true := by
  decide +kernel

private theorem step23584 : checkRange pool (compiledRelays 15) program 23584 48 = true := by
  decide +kernel

private theorem step23632 : checkRange pool (compiledRelays 15) program 23632 48 = true := by
  decide +kernel

private theorem step23680 : checkRange pool (compiledRelays 15) program 23680 48 = true := by
  decide +kernel

private theorem step23728 : checkRange pool (compiledRelays 15) program 23728 19 = true := by
  decide +kernel

private theorem step23747 : checkRange pool (compiledRelays 15) program 23747 4 = true := by
  decide +kernel

private theorem step23751 : checkRange pool (compiledRelays 15) program 23751 21 = true := by
  decide +kernel

private theorem step23772 : checkRange pool (compiledRelays 15) program 23772 48 = true := by
  decide +kernel

theorem valid23055 (i : ℕ) (lo : 23055 ≤ i) (hi : i < 23820) :
    valid pool (compiledRelays 15) program i = true := by
  by_cases cut23313 : i < 23313
  · by_cases cut23268 : i < 23268
    · by_cases cut23114 : i < 23114
      · by_cases cut23058 : i < 23058
        · by_cases cut23056 : i < 23056
          · exact checkRange_at step23055 (by omega) (by omega)
          · by_cases cut23057 : i < 23057
            · exact checkRange_at step23056 (by omega) (by omega)
            · exact checkRange_at step23057 (by omega) (by omega)
        · by_cases cut23059 : i < 23059
          · exact checkRange_at step23058 (by omega) (by omega)
          · by_cases cut23066 : i < 23066
            · exact checkRange_at step23059 (by omega) (by omega)
            · exact checkRange_at step23066 (by omega) (by omega)
      · by_cases cut23250 : i < 23250
        · by_cases cut23162 : i < 23162
          · exact checkRange_at step23114 (by omega) (by omega)
          · by_cases cut23210 : i < 23210
            · exact checkRange_at step23162 (by omega) (by omega)
            · exact checkRange_at step23210 (by omega) (by omega)
        · by_cases cut23266 : i < 23266
          · by_cases cut23253 : i < 23253
            · exact checkRange_at step23250 (by omega) (by omega)
            · exact checkRange_at step23253 (by omega) (by omega)
          · by_cases cut23267 : i < 23267
            · exact checkRange_at step23266 (by omega) (by omega)
            · exact checkRange_at step23267 (by omega) (by omega)
    · by_cases cut23292 : i < 23292
      · by_cases cut23276 : i < 23276
        · by_cases cut23270 : i < 23270
          · exact checkRange_at step23268 (by omega) (by omega)
          · by_cases cut23272 : i < 23272
            · exact checkRange_at step23270 (by omega) (by omega)
            · exact checkRange_at step23272 (by omega) (by omega)
        · by_cases cut23279 : i < 23279
          · by_cases cut23277 : i < 23277
            · exact checkRange_at step23276 (by omega) (by omega)
            · exact checkRange_at step23277 (by omega) (by omega)
          · by_cases cut23288 : i < 23288
            · exact checkRange_at step23279 (by omega) (by omega)
            · exact checkRange_at step23288 (by omega) (by omega)
      · by_cases cut23298 : i < 23298
        · by_cases cut23295 : i < 23295
          · exact checkRange_at step23292 (by omega) (by omega)
          · by_cases cut23296 : i < 23296
            · exact checkRange_at step23295 (by omega) (by omega)
            · exact checkRange_at step23296 (by omega) (by omega)
        · by_cases cut23310 : i < 23310
          · by_cases cut23300 : i < 23300
            · exact checkRange_at step23298 (by omega) (by omega)
            · exact checkRange_at step23300 (by omega) (by omega)
          · by_cases cut23311 : i < 23311
            · exact checkRange_at step23310 (by omega) (by omega)
            · exact checkRange_at step23311 (by omega) (by omega)
  · by_cases cut23552 : i < 23552
    · by_cases cut23545 : i < 23545
      · by_cases cut23437 : i < 23437
        · by_cases cut23341 : i < 23341
          · exact checkRange_at step23313 (by omega) (by omega)
          · by_cases cut23389 : i < 23389
            · exact checkRange_at step23341 (by omega) (by omega)
            · exact checkRange_at step23389 (by omega) (by omega)
        · by_cases cut23533 : i < 23533
          · by_cases cut23485 : i < 23485
            · exact checkRange_at step23437 (by omega) (by omega)
            · exact checkRange_at step23485 (by omega) (by omega)
          · by_cases cut23544 : i < 23544
            · exact checkRange_at step23533 (by omega) (by omega)
            · exact checkRange_at step23544 (by omega) (by omega)
      · by_cases cut23548 : i < 23548
        · by_cases cut23546 : i < 23546
          · exact checkRange_at step23545 (by omega) (by omega)
          · by_cases cut23547 : i < 23547
            · exact checkRange_at step23546 (by omega) (by omega)
            · exact checkRange_at step23547 (by omega) (by omega)
        · by_cases cut23550 : i < 23550
          · by_cases cut23549 : i < 23549
            · exact checkRange_at step23548 (by omega) (by omega)
            · exact checkRange_at step23549 (by omega) (by omega)
          · by_cases cut23551 : i < 23551
            · exact checkRange_at step23550 (by omega) (by omega)
            · exact checkRange_at step23551 (by omega) (by omega)
    · by_cases cut23584 : i < 23584
      · by_cases cut23555 : i < 23555
        · by_cases cut23553 : i < 23553
          · exact checkRange_at step23552 (by omega) (by omega)
          · by_cases cut23554 : i < 23554
            · exact checkRange_at step23553 (by omega) (by omega)
            · exact checkRange_at step23554 (by omega) (by omega)
        · by_cases cut23559 : i < 23559
          · by_cases cut23557 : i < 23557
            · exact checkRange_at step23555 (by omega) (by omega)
            · exact checkRange_at step23557 (by omega) (by omega)
          · by_cases cut23562 : i < 23562
            · exact checkRange_at step23559 (by omega) (by omega)
            · exact checkRange_at step23562 (by omega) (by omega)
      · by_cases cut23728 : i < 23728
        · by_cases cut23632 : i < 23632
          · exact checkRange_at step23584 (by omega) (by omega)
          · by_cases cut23680 : i < 23680
            · exact checkRange_at step23632 (by omega) (by omega)
            · exact checkRange_at step23680 (by omega) (by omega)
        · by_cases cut23751 : i < 23751
          · by_cases cut23747 : i < 23747
            · exact checkRange_at step23728 (by omega) (by omega)
            · exact checkRange_at step23747 (by omega) (by omega)
          · by_cases cut23772 : i < 23772
            · exact checkRange_at step23751 (by omega) (by omega)
            · exact checkRange_at step23772 (by omega) (by omega)

end FreezeTag.Disk.Boundary.Certified.N15
