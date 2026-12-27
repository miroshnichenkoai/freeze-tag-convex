import FreezeTag.Boundary.Certificate
import FreezeTag.Boundary.Certified.N11.Program

namespace FreezeTag.Disk.Boundary.Certified.N11
open FreezeTag.Disk.Boundary.Certificate

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

private theorem step9407 : checkRange pool (compiled 11) program 9407 1 = true := by
  decide +kernel

private theorem step9408 : checkRange pool (compiled 11) program 9408 1 = true := by
  decide +kernel

private theorem step9409 : checkRange pool (compiled 11) program 9409 1 = true := by
  decide +kernel

private theorem step9410 : checkRange pool (compiled 11) program 9410 1 = true := by
  decide +kernel

private theorem step9411 : checkRange pool (compiled 11) program 9411 1 = true := by
  decide +kernel

private theorem step9412 : checkRange pool (compiled 11) program 9412 1 = true := by
  decide +kernel

private theorem step9413 : checkRange pool (compiled 11) program 9413 5 = true := by
  decide +kernel

private theorem step9418 : checkRange pool (compiled 11) program 9418 1 = true := by
  decide +kernel

private theorem step9419 : checkRange pool (compiled 11) program 9419 2 = true := by
  decide +kernel

private theorem step9421 : checkRange pool (compiled 11) program 9421 1 = true := by
  decide +kernel

private theorem step9422 : checkRange pool (compiled 11) program 9422 2 = true := by
  decide +kernel

private theorem step9424 : checkRange pool (compiled 11) program 9424 1 = true := by
  decide +kernel

private theorem step9425 : checkRange pool (compiled 11) program 9425 4 = true := by
  decide +kernel

private theorem step9429 : checkRange pool (compiled 11) program 9429 8 = true := by
  decide +kernel

private theorem step9437 : checkRange pool (compiled 11) program 9437 1 = true := by
  decide +kernel

private theorem step9438 : checkRange pool (compiled 11) program 9438 2 = true := by
  decide +kernel

private theorem step9440 : checkRange pool (compiled 11) program 9440 1 = true := by
  decide +kernel

private theorem step9441 : checkRange pool (compiled 11) program 9441 1 = true := by
  decide +kernel

private theorem step9442 : checkRange pool (compiled 11) program 9442 1 = true := by
  decide +kernel

private theorem step9443 : checkRange pool (compiled 11) program 9443 1 = true := by
  decide +kernel

private theorem step9444 : checkRange pool (compiled 11) program 9444 48 = true := by
  decide +kernel

private theorem step9492 : checkRange pool (compiled 11) program 9492 48 = true := by
  decide +kernel

private theorem step9540 : checkRange pool (compiled 11) program 9540 48 = true := by
  decide +kernel

private theorem step9588 : checkRange pool (compiled 11) program 9588 12 = true := by
  decide +kernel

private theorem step9600 : checkRange pool (compiled 11) program 9600 1 = true := by
  decide +kernel

private theorem step9601 : checkRange pool (compiled 11) program 9601 2 = true := by
  decide +kernel

private theorem step9603 : checkRange pool (compiled 11) program 9603 3 = true := by
  decide +kernel

private theorem step9606 : checkRange pool (compiled 11) program 9606 1 = true := by
  decide +kernel

private theorem step9607 : checkRange pool (compiled 11) program 9607 1 = true := by
  decide +kernel

private theorem step9608 : checkRange pool (compiled 11) program 9608 1 = true := by
  decide +kernel

private theorem step9609 : checkRange pool (compiled 11) program 9609 1 = true := by
  decide +kernel

private theorem step9610 : checkRange pool (compiled 11) program 9610 1 = true := by
  decide +kernel

private theorem step9611 : checkRange pool (compiled 11) program 9611 5 = true := by
  decide +kernel

private theorem step9616 : checkRange pool (compiled 11) program 9616 1 = true := by
  decide +kernel

private theorem step9617 : checkRange pool (compiled 11) program 9617 1 = true := by
  decide +kernel

private theorem step9618 : checkRange pool (compiled 11) program 9618 1 = true := by
  decide +kernel

private theorem step9619 : checkRange pool (compiled 11) program 9619 2 = true := by
  decide +kernel

private theorem step9621 : checkRange pool (compiled 11) program 9621 2 = true := by
  decide +kernel

private theorem step9623 : checkRange pool (compiled 11) program 9623 1 = true := by
  decide +kernel

private theorem step9624 : checkRange pool (compiled 11) program 9624 4 = true := by
  decide +kernel

private theorem step9628 : checkRange pool (compiled 11) program 9628 17 = true := by
  decide +kernel

theorem valid9407 (i : ℕ) (lo : 9407 ≤ i) (hi : i < 9645) :
    valid pool (compiled 11) program i = true := by
  by_cases cut9444 : i < 9444
  · by_cases cut9422 : i < 9422
    · by_cases cut9412 : i < 9412
      · by_cases cut9409 : i < 9409
        · by_cases cut9408 : i < 9408
          · exact checkRange_at step9407 (by omega) (by omega)
          · exact checkRange_at step9408 (by omega) (by omega)
        · by_cases cut9410 : i < 9410
          · exact checkRange_at step9409 (by omega) (by omega)
          · by_cases cut9411 : i < 9411
            · exact checkRange_at step9410 (by omega) (by omega)
            · exact checkRange_at step9411 (by omega) (by omega)
      · by_cases cut9418 : i < 9418
        · by_cases cut9413 : i < 9413
          · exact checkRange_at step9412 (by omega) (by omega)
          · exact checkRange_at step9413 (by omega) (by omega)
        · by_cases cut9419 : i < 9419
          · exact checkRange_at step9418 (by omega) (by omega)
          · by_cases cut9421 : i < 9421
            · exact checkRange_at step9419 (by omega) (by omega)
            · exact checkRange_at step9421 (by omega) (by omega)
    · by_cases cut9438 : i < 9438
      · by_cases cut9425 : i < 9425
        · by_cases cut9424 : i < 9424
          · exact checkRange_at step9422 (by omega) (by omega)
          · exact checkRange_at step9424 (by omega) (by omega)
        · by_cases cut9429 : i < 9429
          · exact checkRange_at step9425 (by omega) (by omega)
          · by_cases cut9437 : i < 9437
            · exact checkRange_at step9429 (by omega) (by omega)
            · exact checkRange_at step9437 (by omega) (by omega)
      · by_cases cut9441 : i < 9441
        · by_cases cut9440 : i < 9440
          · exact checkRange_at step9438 (by omega) (by omega)
          · exact checkRange_at step9440 (by omega) (by omega)
        · by_cases cut9442 : i < 9442
          · exact checkRange_at step9441 (by omega) (by omega)
          · by_cases cut9443 : i < 9443
            · exact checkRange_at step9442 (by omega) (by omega)
            · exact checkRange_at step9443 (by omega) (by omega)
  · by_cases cut9609 : i < 9609
    · by_cases cut9601 : i < 9601
      · by_cases cut9540 : i < 9540
        · by_cases cut9492 : i < 9492
          · exact checkRange_at step9444 (by omega) (by omega)
          · exact checkRange_at step9492 (by omega) (by omega)
        · by_cases cut9588 : i < 9588
          · exact checkRange_at step9540 (by omega) (by omega)
          · by_cases cut9600 : i < 9600
            · exact checkRange_at step9588 (by omega) (by omega)
            · exact checkRange_at step9600 (by omega) (by omega)
      · by_cases cut9606 : i < 9606
        · by_cases cut9603 : i < 9603
          · exact checkRange_at step9601 (by omega) (by omega)
          · exact checkRange_at step9603 (by omega) (by omega)
        · by_cases cut9607 : i < 9607
          · exact checkRange_at step9606 (by omega) (by omega)
          · by_cases cut9608 : i < 9608
            · exact checkRange_at step9607 (by omega) (by omega)
            · exact checkRange_at step9608 (by omega) (by omega)
    · by_cases cut9618 : i < 9618
      · by_cases cut9611 : i < 9611
        · by_cases cut9610 : i < 9610
          · exact checkRange_at step9609 (by omega) (by omega)
          · exact checkRange_at step9610 (by omega) (by omega)
        · by_cases cut9616 : i < 9616
          · exact checkRange_at step9611 (by omega) (by omega)
          · by_cases cut9617 : i < 9617
            · exact checkRange_at step9616 (by omega) (by omega)
            · exact checkRange_at step9617 (by omega) (by omega)
      · by_cases cut9623 : i < 9623
        · by_cases cut9619 : i < 9619
          · exact checkRange_at step9618 (by omega) (by omega)
          · by_cases cut9621 : i < 9621
            · exact checkRange_at step9619 (by omega) (by omega)
            · exact checkRange_at step9621 (by omega) (by omega)
        · by_cases cut9624 : i < 9624
          · exact checkRange_at step9623 (by omega) (by omega)
          · by_cases cut9628 : i < 9628
            · exact checkRange_at step9624 (by omega) (by omega)
            · exact checkRange_at step9628 (by omega) (by omega)

end FreezeTag.Disk.Boundary.Certified.N11
