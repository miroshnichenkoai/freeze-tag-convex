import FreezeTag.Boundary.RelayModel
import FreezeTag.Boundary.Certified.N15.Program

namespace FreezeTag.Disk.Boundary.Certified.N15
open FreezeTag.Disk.Boundary.Certificate

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

private theorem step32503 : checkRange pool (compiledRelays 15) program 32503 48 = true := by
  decide +kernel

private theorem step32551 : checkRange pool (compiledRelays 15) program 32551 36 = true := by
  decide +kernel

private theorem step32587 : checkRange pool (compiledRelays 15) program 32587 1 = true := by
  decide +kernel

private theorem step32588 : checkRange pool (compiledRelays 15) program 32588 1 = true := by
  decide +kernel

private theorem step32589 : checkRange pool (compiledRelays 15) program 32589 1 = true := by
  decide +kernel

private theorem step32590 : checkRange pool (compiledRelays 15) program 32590 2 = true := by
  decide +kernel

private theorem step32592 : checkRange pool (compiledRelays 15) program 32592 2 = true := by
  decide +kernel

private theorem step32594 : checkRange pool (compiledRelays 15) program 32594 3 = true := by
  decide +kernel

private theorem step32597 : checkRange pool (compiledRelays 15) program 32597 14 = true := by
  decide +kernel

private theorem step32611 : checkRange pool (compiledRelays 15) program 32611 48 = true := by
  decide +kernel

private theorem step32659 : checkRange pool (compiledRelays 15) program 32659 15 = true := by
  decide +kernel

private theorem step32674 : checkRange pool (compiledRelays 15) program 32674 2 = true := by
  decide +kernel

private theorem step32676 : checkRange pool (compiledRelays 15) program 32676 3 = true := by
  decide +kernel

private theorem step32679 : checkRange pool (compiledRelays 15) program 32679 43 = true := by
  decide +kernel

private theorem step32722 : checkRange pool (compiledRelays 15) program 32722 42 = true := by
  decide +kernel

private theorem step32764 : checkRange pool (compiledRelays 15) program 32764 1 = true := by
  decide +kernel

private theorem step32765 : checkRange pool (compiledRelays 15) program 32765 1 = true := by
  decide +kernel

private theorem step32766 : checkRange pool (compiledRelays 15) program 32766 1 = true := by
  decide +kernel

private theorem step32767 : checkRange pool (compiledRelays 15) program 32767 1 = true := by
  decide +kernel

private theorem step32768 : checkRange pool (compiledRelays 15) program 32768 2 = true := by
  decide +kernel

private theorem step32770 : checkRange pool (compiledRelays 15) program 32770 2 = true := by
  decide +kernel

private theorem step32772 : checkRange pool (compiledRelays 15) program 32772 2 = true := by
  decide +kernel

private theorem step32774 : checkRange pool (compiledRelays 15) program 32774 3 = true := by
  decide +kernel

private theorem step32777 : checkRange pool (compiledRelays 15) program 32777 33 = true := by
  decide +kernel

private theorem step32810 : checkRange pool (compiledRelays 15) program 32810 48 = true := by
  decide +kernel

private theorem step32858 : checkRange pool (compiledRelays 15) program 32858 48 = true := by
  decide +kernel

private theorem step32906 : checkRange pool (compiledRelays 15) program 32906 48 = true := by
  decide +kernel

private theorem step32954 : checkRange pool (compiledRelays 15) program 32954 48 = true := by
  decide +kernel

private theorem step33002 : checkRange pool (compiledRelays 15) program 33002 48 = true := by
  decide +kernel

private theorem step33050 : checkRange pool (compiledRelays 15) program 33050 48 = true := by
  decide +kernel

private theorem step33098 : checkRange pool (compiledRelays 15) program 33098 48 = true := by
  decide +kernel

private theorem step33146 : checkRange pool (compiledRelays 15) program 33146 48 = true := by
  decide +kernel

private theorem step33194 : checkRange pool (compiledRelays 15) program 33194 48 = true := by
  decide +kernel

private theorem step33242 : checkRange pool (compiledRelays 15) program 33242 48 = true := by
  decide +kernel

private theorem step33290 : checkRange pool (compiledRelays 15) program 33290 48 = true := by
  decide +kernel

private theorem step33338 : checkRange pool (compiledRelays 15) program 33338 41 = true := by
  decide +kernel

private theorem step33379 : checkRange pool (compiledRelays 15) program 33379 3 = true := by
  decide +kernel

private theorem step33382 : checkRange pool (compiledRelays 15) program 33382 18 = true := by
  decide +kernel

private theorem step33400 : checkRange pool (compiledRelays 15) program 33400 48 = true := by
  decide +kernel

private theorem step33448 : checkRange pool (compiledRelays 15) program 33448 48 = true := by
  decide +kernel

private theorem step33496 : checkRange pool (compiledRelays 15) program 33496 42 = true := by
  decide +kernel

private theorem step33538 : checkRange pool (compiledRelays 15) program 33538 1 = true := by
  decide +kernel

private theorem step33539 : checkRange pool (compiledRelays 15) program 33539 1 = true := by
  decide +kernel

private theorem step33540 : checkRange pool (compiledRelays 15) program 33540 1 = true := by
  decide +kernel

private theorem step33541 : checkRange pool (compiledRelays 15) program 33541 1 = true := by
  decide +kernel

private theorem step33542 : checkRange pool (compiledRelays 15) program 33542 2 = true := by
  decide +kernel

private theorem step33544 : checkRange pool (compiledRelays 15) program 33544 2 = true := by
  decide +kernel

private theorem step33546 : checkRange pool (compiledRelays 15) program 33546 2 = true := by
  decide +kernel

private theorem step33548 : checkRange pool (compiledRelays 15) program 33548 4 = true := by
  decide +kernel

private theorem step33552 : checkRange pool (compiledRelays 15) program 33552 29 = true := by
  decide +kernel

private theorem step33581 : checkRange pool (compiledRelays 15) program 33581 1 = true := by
  decide +kernel

private theorem step33582 : checkRange pool (compiledRelays 15) program 33582 1 = true := by
  decide +kernel

private theorem step33583 : checkRange pool (compiledRelays 15) program 33583 1 = true := by
  decide +kernel

private theorem step33584 : checkRange pool (compiledRelays 15) program 33584 1 = true := by
  decide +kernel

private theorem step33585 : checkRange pool (compiledRelays 15) program 33585 1 = true := by
  decide +kernel

theorem valid32503 (i : ℕ) (lo : 32503 ≤ i) (hi : i < 33586) :
    valid pool (compiledRelays 15) program i = true := by
  by_cases cut32954 : i < 32954
  · by_cases cut32679 : i < 32679
    · by_cases cut32592 : i < 32592
      · by_cases cut32588 : i < 32588
        · by_cases cut32551 : i < 32551
          · exact checkRange_at step32503 (by omega) (by omega)
          · by_cases cut32587 : i < 32587
            · exact checkRange_at step32551 (by omega) (by omega)
            · exact checkRange_at step32587 (by omega) (by omega)
        · by_cases cut32589 : i < 32589
          · exact checkRange_at step32588 (by omega) (by omega)
          · by_cases cut32590 : i < 32590
            · exact checkRange_at step32589 (by omega) (by omega)
            · exact checkRange_at step32590 (by omega) (by omega)
      · by_cases cut32611 : i < 32611
        · by_cases cut32594 : i < 32594
          · exact checkRange_at step32592 (by omega) (by omega)
          · by_cases cut32597 : i < 32597
            · exact checkRange_at step32594 (by omega) (by omega)
            · exact checkRange_at step32597 (by omega) (by omega)
        · by_cases cut32674 : i < 32674
          · by_cases cut32659 : i < 32659
            · exact checkRange_at step32611 (by omega) (by omega)
            · exact checkRange_at step32659 (by omega) (by omega)
          · by_cases cut32676 : i < 32676
            · exact checkRange_at step32674 (by omega) (by omega)
            · exact checkRange_at step32676 (by omega) (by omega)
    · by_cases cut32770 : i < 32770
      · by_cases cut32765 : i < 32765
        · by_cases cut32722 : i < 32722
          · exact checkRange_at step32679 (by omega) (by omega)
          · by_cases cut32764 : i < 32764
            · exact checkRange_at step32722 (by omega) (by omega)
            · exact checkRange_at step32764 (by omega) (by omega)
        · by_cases cut32767 : i < 32767
          · by_cases cut32766 : i < 32766
            · exact checkRange_at step32765 (by omega) (by omega)
            · exact checkRange_at step32766 (by omega) (by omega)
          · by_cases cut32768 : i < 32768
            · exact checkRange_at step32767 (by omega) (by omega)
            · exact checkRange_at step32768 (by omega) (by omega)
      · by_cases cut32777 : i < 32777
        · by_cases cut32772 : i < 32772
          · exact checkRange_at step32770 (by omega) (by omega)
          · by_cases cut32774 : i < 32774
            · exact checkRange_at step32772 (by omega) (by omega)
            · exact checkRange_at step32774 (by omega) (by omega)
        · by_cases cut32858 : i < 32858
          · by_cases cut32810 : i < 32810
            · exact checkRange_at step32777 (by omega) (by omega)
            · exact checkRange_at step32810 (by omega) (by omega)
          · by_cases cut32906 : i < 32906
            · exact checkRange_at step32858 (by omega) (by omega)
            · exact checkRange_at step32906 (by omega) (by omega)
  · by_cases cut33538 : i < 33538
    · by_cases cut33290 : i < 33290
      · by_cases cut33098 : i < 33098
        · by_cases cut33002 : i < 33002
          · exact checkRange_at step32954 (by omega) (by omega)
          · by_cases cut33050 : i < 33050
            · exact checkRange_at step33002 (by omega) (by omega)
            · exact checkRange_at step33050 (by omega) (by omega)
        · by_cases cut33194 : i < 33194
          · by_cases cut33146 : i < 33146
            · exact checkRange_at step33098 (by omega) (by omega)
            · exact checkRange_at step33146 (by omega) (by omega)
          · by_cases cut33242 : i < 33242
            · exact checkRange_at step33194 (by omega) (by omega)
            · exact checkRange_at step33242 (by omega) (by omega)
      · by_cases cut33382 : i < 33382
        · by_cases cut33338 : i < 33338
          · exact checkRange_at step33290 (by omega) (by omega)
          · by_cases cut33379 : i < 33379
            · exact checkRange_at step33338 (by omega) (by omega)
            · exact checkRange_at step33379 (by omega) (by omega)
        · by_cases cut33448 : i < 33448
          · by_cases cut33400 : i < 33400
            · exact checkRange_at step33382 (by omega) (by omega)
            · exact checkRange_at step33400 (by omega) (by omega)
          · by_cases cut33496 : i < 33496
            · exact checkRange_at step33448 (by omega) (by omega)
            · exact checkRange_at step33496 (by omega) (by omega)
    · by_cases cut33548 : i < 33548
      · by_cases cut33541 : i < 33541
        · by_cases cut33539 : i < 33539
          · exact checkRange_at step33538 (by omega) (by omega)
          · by_cases cut33540 : i < 33540
            · exact checkRange_at step33539 (by omega) (by omega)
            · exact checkRange_at step33540 (by omega) (by omega)
        · by_cases cut33544 : i < 33544
          · by_cases cut33542 : i < 33542
            · exact checkRange_at step33541 (by omega) (by omega)
            · exact checkRange_at step33542 (by omega) (by omega)
          · by_cases cut33546 : i < 33546
            · exact checkRange_at step33544 (by omega) (by omega)
            · exact checkRange_at step33546 (by omega) (by omega)
      · by_cases cut33582 : i < 33582
        · by_cases cut33552 : i < 33552
          · exact checkRange_at step33548 (by omega) (by omega)
          · by_cases cut33581 : i < 33581
            · exact checkRange_at step33552 (by omega) (by omega)
            · exact checkRange_at step33581 (by omega) (by omega)
        · by_cases cut33584 : i < 33584
          · by_cases cut33583 : i < 33583
            · exact checkRange_at step33582 (by omega) (by omega)
            · exact checkRange_at step33583 (by omega) (by omega)
          · by_cases cut33585 : i < 33585
            · exact checkRange_at step33584 (by omega) (by omega)
            · exact checkRange_at step33585 (by omega) (by omega)

end FreezeTag.Disk.Boundary.Certified.N15
