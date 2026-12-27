import FreezeTag.Boundary.Certificate
import FreezeTag.Boundary.Certified.N12.Program

namespace FreezeTag.Disk.Boundary.Certified.N12
open FreezeTag.Disk.Boundary.Certificate

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

private theorem step12982 : checkRange pool (compiled 12) program 12982 1 = true := by
  decide +kernel

private theorem step12983 : checkRange pool (compiled 12) program 12983 1 = true := by
  decide +kernel

private theorem step12984 : checkRange pool (compiled 12) program 12984 48 = true := by
  decide +kernel

private theorem step13032 : checkRange pool (compiled 12) program 13032 48 = true := by
  decide +kernel

private theorem step13080 : checkRange pool (compiled 12) program 13080 48 = true := by
  decide +kernel

private theorem step13128 : checkRange pool (compiled 12) program 13128 48 = true := by
  decide +kernel

private theorem step13176 : checkRange pool (compiled 12) program 13176 48 = true := by
  decide +kernel

private theorem step13224 : checkRange pool (compiled 12) program 13224 48 = true := by
  decide +kernel

private theorem step13272 : checkRange pool (compiled 12) program 13272 48 = true := by
  decide +kernel

private theorem step13320 : checkRange pool (compiled 12) program 13320 48 = true := by
  decide +kernel

private theorem step13368 : checkRange pool (compiled 12) program 13368 48 = true := by
  decide +kernel

private theorem step13416 : checkRange pool (compiled 12) program 13416 9 = true := by
  decide +kernel

private theorem step13425 : checkRange pool (compiled 12) program 13425 1 = true := by
  decide +kernel

private theorem step13426 : checkRange pool (compiled 12) program 13426 48 = true := by
  decide +kernel

private theorem step13474 : checkRange pool (compiled 12) program 13474 48 = true := by
  decide +kernel

private theorem step13522 : checkRange pool (compiled 12) program 13522 48 = true := by
  decide +kernel

private theorem step13570 : checkRange pool (compiled 12) program 13570 1 = true := by
  decide +kernel

private theorem step13571 : checkRange pool (compiled 12) program 13571 1 = true := by
  decide +kernel

private theorem step13572 : checkRange pool (compiled 12) program 13572 48 = true := by
  decide +kernel

private theorem step13620 : checkRange pool (compiled 12) program 13620 48 = true := by
  decide +kernel

private theorem step13668 : checkRange pool (compiled 12) program 13668 26 = true := by
  decide +kernel

private theorem step13694 : checkRange pool (compiled 12) program 13694 1 = true := by
  decide +kernel

private theorem step13695 : checkRange pool (compiled 12) program 13695 38 = true := by
  decide +kernel

private theorem step13733 : checkRange pool (compiled 12) program 13733 35 = true := by
  decide +kernel

private theorem step13768 : checkRange pool (compiled 12) program 13768 8 = true := by
  decide +kernel

private theorem step13776 : checkRange pool (compiled 12) program 13776 21 = true := by
  decide +kernel

private theorem step13797 : checkRange pool (compiled 12) program 13797 1 = true := by
  decide +kernel

theorem valid12982 (i : ℕ) (lo : 12982 ≤ i) (hi : i < 13798) :
    valid pool (compiled 12) program i = true := by
  by_cases cut13426 : i < 13426
  · by_cases cut13176 : i < 13176
    · by_cases cut13032 : i < 13032
      · by_cases cut12983 : i < 12983
        · exact checkRange_at step12982 (by omega) (by omega)
        · by_cases cut12984 : i < 12984
          · exact checkRange_at step12983 (by omega) (by omega)
          · exact checkRange_at step12984 (by omega) (by omega)
      · by_cases cut13080 : i < 13080
        · exact checkRange_at step13032 (by omega) (by omega)
        · by_cases cut13128 : i < 13128
          · exact checkRange_at step13080 (by omega) (by omega)
          · exact checkRange_at step13128 (by omega) (by omega)
    · by_cases cut13320 : i < 13320
      · by_cases cut13224 : i < 13224
        · exact checkRange_at step13176 (by omega) (by omega)
        · by_cases cut13272 : i < 13272
          · exact checkRange_at step13224 (by omega) (by omega)
          · exact checkRange_at step13272 (by omega) (by omega)
      · by_cases cut13416 : i < 13416
        · by_cases cut13368 : i < 13368
          · exact checkRange_at step13320 (by omega) (by omega)
          · exact checkRange_at step13368 (by omega) (by omega)
        · by_cases cut13425 : i < 13425
          · exact checkRange_at step13416 (by omega) (by omega)
          · exact checkRange_at step13425 (by omega) (by omega)
  · by_cases cut13668 : i < 13668
    · by_cases cut13570 : i < 13570
      · by_cases cut13474 : i < 13474
        · exact checkRange_at step13426 (by omega) (by omega)
        · by_cases cut13522 : i < 13522
          · exact checkRange_at step13474 (by omega) (by omega)
          · exact checkRange_at step13522 (by omega) (by omega)
      · by_cases cut13572 : i < 13572
        · by_cases cut13571 : i < 13571
          · exact checkRange_at step13570 (by omega) (by omega)
          · exact checkRange_at step13571 (by omega) (by omega)
        · by_cases cut13620 : i < 13620
          · exact checkRange_at step13572 (by omega) (by omega)
          · exact checkRange_at step13620 (by omega) (by omega)
    · by_cases cut13733 : i < 13733
      · by_cases cut13694 : i < 13694
        · exact checkRange_at step13668 (by omega) (by omega)
        · by_cases cut13695 : i < 13695
          · exact checkRange_at step13694 (by omega) (by omega)
          · exact checkRange_at step13695 (by omega) (by omega)
      · by_cases cut13776 : i < 13776
        · by_cases cut13768 : i < 13768
          · exact checkRange_at step13733 (by omega) (by omega)
          · exact checkRange_at step13768 (by omega) (by omega)
        · by_cases cut13797 : i < 13797
          · exact checkRange_at step13776 (by omega) (by omega)
          · exact checkRange_at step13797 (by omega) (by omega)

end FreezeTag.Disk.Boundary.Certified.N12
