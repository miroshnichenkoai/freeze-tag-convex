import FreezeTag.Boundary.Certificate
import FreezeTag.Boundary.Certified.N10.Program

namespace FreezeTag.Disk.Boundary.Certified.N10
open FreezeTag.Disk.Boundary.Certificate

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

private theorem step5280 : checkRange pool (compiled 10) program 5280 48 = true := by
  decide +kernel

private theorem step5328 : checkRange pool (compiled 10) program 5328 48 = true := by
  decide +kernel

private theorem step5376 : checkRange pool (compiled 10) program 5376 48 = true := by
  decide +kernel

private theorem step5424 : checkRange pool (compiled 10) program 5424 48 = true := by
  decide +kernel

private theorem step5472 : checkRange pool (compiled 10) program 5472 48 = true := by
  decide +kernel

private theorem step5520 : checkRange pool (compiled 10) program 5520 48 = true := by
  decide +kernel

private theorem step5568 : checkRange pool (compiled 10) program 5568 48 = true := by
  decide +kernel

private theorem step5616 : checkRange pool (compiled 10) program 5616 48 = true := by
  decide +kernel

private theorem step5664 : checkRange pool (compiled 10) program 5664 48 = true := by
  decide +kernel

private theorem step5712 : checkRange pool (compiled 10) program 5712 48 = true := by
  decide +kernel

private theorem step5760 : checkRange pool (compiled 10) program 5760 48 = true := by
  decide +kernel

private theorem step5808 : checkRange pool (compiled 10) program 5808 48 = true := by
  decide +kernel

private theorem step5856 : checkRange pool (compiled 10) program 5856 48 = true := by
  decide +kernel

private theorem step5904 : checkRange pool (compiled 10) program 5904 48 = true := by
  decide +kernel

private theorem step5952 : checkRange pool (compiled 10) program 5952 38 = true := by
  decide +kernel

private theorem step5990 : checkRange pool (compiled 10) program 5990 1 = true := by
  decide +kernel

private theorem step5991 : checkRange pool (compiled 10) program 5991 4 = true := by
  decide +kernel

private theorem step5995 : checkRange pool (compiled 10) program 5995 1 = true := by
  decide +kernel

private theorem step5996 : checkRange pool (compiled 10) program 5996 3 = true := by
  decide +kernel

private theorem step5999 : checkRange pool (compiled 10) program 5999 1 = true := by
  decide +kernel

private theorem step6000 : checkRange pool (compiled 10) program 6000 1 = true := by
  decide +kernel

private theorem step6001 : checkRange pool (compiled 10) program 6001 2 = true := by
  decide +kernel

private theorem step6003 : checkRange pool (compiled 10) program 6003 1 = true := by
  decide +kernel

private theorem step6004 : checkRange pool (compiled 10) program 6004 1 = true := by
  decide +kernel

private theorem step6005 : checkRange pool (compiled 10) program 6005 4 = true := by
  decide +kernel

private theorem step6009 : checkRange pool (compiled 10) program 6009 7 = true := by
  decide +kernel

private theorem step6016 : checkRange pool (compiled 10) program 6016 1 = true := by
  decide +kernel

private theorem step6017 : checkRange pool (compiled 10) program 6017 1 = true := by
  decide +kernel

private theorem step6018 : checkRange pool (compiled 10) program 6018 6 = true := by
  decide +kernel

private theorem step6024 : checkRange pool (compiled 10) program 6024 1 = true := by
  decide +kernel

private theorem step6025 : checkRange pool (compiled 10) program 6025 4 = true := by
  decide +kernel

private theorem step6029 : checkRange pool (compiled 10) program 6029 1 = true := by
  decide +kernel

private theorem step6030 : checkRange pool (compiled 10) program 6030 3 = true := by
  decide +kernel

private theorem step6033 : checkRange pool (compiled 10) program 6033 1 = true := by
  decide +kernel

private theorem step6034 : checkRange pool (compiled 10) program 6034 1 = true := by
  decide +kernel

private theorem step6035 : checkRange pool (compiled 10) program 6035 1 = true := by
  decide +kernel

private theorem step6036 : checkRange pool (compiled 10) program 6036 1 = true := by
  decide +kernel

private theorem step6037 : checkRange pool (compiled 10) program 6037 1 = true := by
  decide +kernel

private theorem step6038 : checkRange pool (compiled 10) program 6038 1 = true := by
  decide +kernel

private theorem step6039 : checkRange pool (compiled 10) program 6039 2 = true := by
  decide +kernel

private theorem step6041 : checkRange pool (compiled 10) program 6041 1 = true := by
  decide +kernel

private theorem step6042 : checkRange pool (compiled 10) program 6042 2 = true := by
  decide +kernel

private theorem step6044 : checkRange pool (compiled 10) program 6044 1 = true := by
  decide +kernel

private theorem step6045 : checkRange pool (compiled 10) program 6045 7 = true := by
  decide +kernel

private theorem step6052 : checkRange pool (compiled 10) program 6052 3 = true := by
  decide +kernel

private theorem step6055 : checkRange pool (compiled 10) program 6055 1 = true := by
  decide +kernel

private theorem step6056 : checkRange pool (compiled 10) program 6056 1 = true := by
  decide +kernel

private theorem step6057 : checkRange pool (compiled 10) program 6057 1 = true := by
  decide +kernel

private theorem step6058 : checkRange pool (compiled 10) program 6058 3 = true := by
  decide +kernel

private theorem step6061 : checkRange pool (compiled 10) program 6061 2 = true := by
  decide +kernel

private theorem step6063 : checkRange pool (compiled 10) program 6063 1 = true := by
  decide +kernel

private theorem step6064 : checkRange pool (compiled 10) program 6064 1 = true := by
  decide +kernel

private theorem step6065 : checkRange pool (compiled 10) program 6065 2 = true := by
  decide +kernel

private theorem step6067 : checkRange pool (compiled 10) program 6067 1 = true := by
  decide +kernel

private theorem step6068 : checkRange pool (compiled 10) program 6068 1 = true := by
  decide +kernel

theorem valid5280 (i : ℕ) (lo : 5280 ≤ i) (hi : i < 6069) :
    valid pool (compiled 10) program i = true := by
  by_cases cut6017 : i < 6017
  · by_cases cut5904 : i < 5904
    · by_cases cut5568 : i < 5568
      · by_cases cut5424 : i < 5424
        · by_cases cut5328 : i < 5328
          · exact checkRange_at step5280 (by omega) (by omega)
          · by_cases cut5376 : i < 5376
            · exact checkRange_at step5328 (by omega) (by omega)
            · exact checkRange_at step5376 (by omega) (by omega)
        · by_cases cut5472 : i < 5472
          · exact checkRange_at step5424 (by omega) (by omega)
          · by_cases cut5520 : i < 5520
            · exact checkRange_at step5472 (by omega) (by omega)
            · exact checkRange_at step5520 (by omega) (by omega)
      · by_cases cut5712 : i < 5712
        · by_cases cut5616 : i < 5616
          · exact checkRange_at step5568 (by omega) (by omega)
          · by_cases cut5664 : i < 5664
            · exact checkRange_at step5616 (by omega) (by omega)
            · exact checkRange_at step5664 (by omega) (by omega)
        · by_cases cut5808 : i < 5808
          · by_cases cut5760 : i < 5760
            · exact checkRange_at step5712 (by omega) (by omega)
            · exact checkRange_at step5760 (by omega) (by omega)
          · by_cases cut5856 : i < 5856
            · exact checkRange_at step5808 (by omega) (by omega)
            · exact checkRange_at step5856 (by omega) (by omega)
    · by_cases cut6000 : i < 6000
      · by_cases cut5991 : i < 5991
        · by_cases cut5952 : i < 5952
          · exact checkRange_at step5904 (by omega) (by omega)
          · by_cases cut5990 : i < 5990
            · exact checkRange_at step5952 (by omega) (by omega)
            · exact checkRange_at step5990 (by omega) (by omega)
        · by_cases cut5996 : i < 5996
          · by_cases cut5995 : i < 5995
            · exact checkRange_at step5991 (by omega) (by omega)
            · exact checkRange_at step5995 (by omega) (by omega)
          · by_cases cut5999 : i < 5999
            · exact checkRange_at step5996 (by omega) (by omega)
            · exact checkRange_at step5999 (by omega) (by omega)
      · by_cases cut6004 : i < 6004
        · by_cases cut6001 : i < 6001
          · exact checkRange_at step6000 (by omega) (by omega)
          · by_cases cut6003 : i < 6003
            · exact checkRange_at step6001 (by omega) (by omega)
            · exact checkRange_at step6003 (by omega) (by omega)
        · by_cases cut6009 : i < 6009
          · by_cases cut6005 : i < 6005
            · exact checkRange_at step6004 (by omega) (by omega)
            · exact checkRange_at step6005 (by omega) (by omega)
          · by_cases cut6016 : i < 6016
            · exact checkRange_at step6009 (by omega) (by omega)
            · exact checkRange_at step6016 (by omega) (by omega)
  · by_cases cut6042 : i < 6042
    · by_cases cut6034 : i < 6034
      · by_cases cut6025 : i < 6025
        · by_cases cut6018 : i < 6018
          · exact checkRange_at step6017 (by omega) (by omega)
          · by_cases cut6024 : i < 6024
            · exact checkRange_at step6018 (by omega) (by omega)
            · exact checkRange_at step6024 (by omega) (by omega)
        · by_cases cut6030 : i < 6030
          · by_cases cut6029 : i < 6029
            · exact checkRange_at step6025 (by omega) (by omega)
            · exact checkRange_at step6029 (by omega) (by omega)
          · by_cases cut6033 : i < 6033
            · exact checkRange_at step6030 (by omega) (by omega)
            · exact checkRange_at step6033 (by omega) (by omega)
      · by_cases cut6037 : i < 6037
        · by_cases cut6035 : i < 6035
          · exact checkRange_at step6034 (by omega) (by omega)
          · by_cases cut6036 : i < 6036
            · exact checkRange_at step6035 (by omega) (by omega)
            · exact checkRange_at step6036 (by omega) (by omega)
        · by_cases cut6039 : i < 6039
          · by_cases cut6038 : i < 6038
            · exact checkRange_at step6037 (by omega) (by omega)
            · exact checkRange_at step6038 (by omega) (by omega)
          · by_cases cut6041 : i < 6041
            · exact checkRange_at step6039 (by omega) (by omega)
            · exact checkRange_at step6041 (by omega) (by omega)
    · by_cases cut6058 : i < 6058
      · by_cases cut6052 : i < 6052
        · by_cases cut6044 : i < 6044
          · exact checkRange_at step6042 (by omega) (by omega)
          · by_cases cut6045 : i < 6045
            · exact checkRange_at step6044 (by omega) (by omega)
            · exact checkRange_at step6045 (by omega) (by omega)
        · by_cases cut6056 : i < 6056
          · by_cases cut6055 : i < 6055
            · exact checkRange_at step6052 (by omega) (by omega)
            · exact checkRange_at step6055 (by omega) (by omega)
          · by_cases cut6057 : i < 6057
            · exact checkRange_at step6056 (by omega) (by omega)
            · exact checkRange_at step6057 (by omega) (by omega)
      · by_cases cut6064 : i < 6064
        · by_cases cut6061 : i < 6061
          · exact checkRange_at step6058 (by omega) (by omega)
          · by_cases cut6063 : i < 6063
            · exact checkRange_at step6061 (by omega) (by omega)
            · exact checkRange_at step6063 (by omega) (by omega)
        · by_cases cut6067 : i < 6067
          · by_cases cut6065 : i < 6065
            · exact checkRange_at step6064 (by omega) (by omega)
            · exact checkRange_at step6065 (by omega) (by omega)
          · by_cases cut6068 : i < 6068
            · exact checkRange_at step6067 (by omega) (by omega)
            · exact checkRange_at step6068 (by omega) (by omega)

end FreezeTag.Disk.Boundary.Certified.N10
