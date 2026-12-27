import FreezeTag.Boundary.Certificate
import FreezeTag.Boundary.Certified.N10.Program

namespace FreezeTag.Disk.Boundary.Certified.N10
open FreezeTag.Disk.Boundary.Certificate

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

private theorem step6069 : checkRange pool (compiled 10) program 6069 1 = true := by
  decide +kernel

private theorem step6070 : checkRange pool (compiled 10) program 6070 1 = true := by
  decide +kernel

private theorem step6071 : checkRange pool (compiled 10) program 6071 1 = true := by
  decide +kernel

private theorem step6072 : checkRange pool (compiled 10) program 6072 1 = true := by
  decide +kernel

private theorem step6073 : checkRange pool (compiled 10) program 6073 1 = true := by
  decide +kernel

private theorem step6074 : checkRange pool (compiled 10) program 6074 1 = true := by
  decide +kernel

private theorem step6075 : checkRange pool (compiled 10) program 6075 1 = true := by
  decide +kernel

private theorem step6076 : checkRange pool (compiled 10) program 6076 1 = true := by
  decide +kernel

private theorem step6077 : checkRange pool (compiled 10) program 6077 7 = true := by
  decide +kernel

private theorem step6084 : checkRange pool (compiled 10) program 6084 1 = true := by
  decide +kernel

private theorem step6085 : checkRange pool (compiled 10) program 6085 1 = true := by
  decide +kernel

private theorem step6086 : checkRange pool (compiled 10) program 6086 1 = true := by
  decide +kernel

private theorem step6087 : checkRange pool (compiled 10) program 6087 1 = true := by
  decide +kernel

private theorem step6088 : checkRange pool (compiled 10) program 6088 1 = true := by
  decide +kernel

private theorem step6089 : checkRange pool (compiled 10) program 6089 2 = true := by
  decide +kernel

private theorem step6091 : checkRange pool (compiled 10) program 6091 1 = true := by
  decide +kernel

private theorem step6092 : checkRange pool (compiled 10) program 6092 1 = true := by
  decide +kernel

private theorem step6093 : checkRange pool (compiled 10) program 6093 1 = true := by
  decide +kernel

private theorem step6094 : checkRange pool (compiled 10) program 6094 1 = true := by
  decide +kernel

private theorem step6095 : checkRange pool (compiled 10) program 6095 1 = true := by
  decide +kernel

private theorem step6096 : checkRange pool (compiled 10) program 6096 2 = true := by
  decide +kernel

private theorem step6098 : checkRange pool (compiled 10) program 6098 2 = true := by
  decide +kernel

private theorem step6100 : checkRange pool (compiled 10) program 6100 1 = true := by
  decide +kernel

private theorem step6101 : checkRange pool (compiled 10) program 6101 1 = true := by
  decide +kernel

private theorem step6102 : checkRange pool (compiled 10) program 6102 4 = true := by
  decide +kernel

private theorem step6106 : checkRange pool (compiled 10) program 6106 1 = true := by
  decide +kernel

private theorem step6107 : checkRange pool (compiled 10) program 6107 2 = true := by
  decide +kernel

private theorem step6109 : checkRange pool (compiled 10) program 6109 1 = true := by
  decide +kernel

private theorem step6110 : checkRange pool (compiled 10) program 6110 1 = true := by
  decide +kernel

private theorem step6111 : checkRange pool (compiled 10) program 6111 1 = true := by
  decide +kernel

private theorem step6112 : checkRange pool (compiled 10) program 6112 1 = true := by
  decide +kernel

private theorem step6113 : checkRange pool (compiled 10) program 6113 1 = true := by
  decide +kernel

private theorem step6114 : checkRange pool (compiled 10) program 6114 2 = true := by
  decide +kernel

private theorem step6116 : checkRange pool (compiled 10) program 6116 1 = true := by
  decide +kernel

private theorem step6117 : checkRange pool (compiled 10) program 6117 1 = true := by
  decide +kernel

private theorem step6118 : checkRange pool (compiled 10) program 6118 1 = true := by
  decide +kernel

private theorem step6119 : checkRange pool (compiled 10) program 6119 1 = true := by
  decide +kernel

private theorem step6120 : checkRange pool (compiled 10) program 6120 1 = true := by
  decide +kernel

private theorem step6121 : checkRange pool (compiled 10) program 6121 1 = true := by
  decide +kernel

private theorem step6122 : checkRange pool (compiled 10) program 6122 1 = true := by
  decide +kernel

private theorem step6123 : checkRange pool (compiled 10) program 6123 2 = true := by
  decide +kernel

private theorem step6125 : checkRange pool (compiled 10) program 6125 1 = true := by
  decide +kernel

private theorem step6126 : checkRange pool (compiled 10) program 6126 1 = true := by
  decide +kernel

private theorem step6127 : checkRange pool (compiled 10) program 6127 1 = true := by
  decide +kernel

private theorem step6128 : checkRange pool (compiled 10) program 6128 1 = true := by
  decide +kernel

private theorem step6129 : checkRange pool (compiled 10) program 6129 1 = true := by
  decide +kernel

private theorem step6130 : checkRange pool (compiled 10) program 6130 1 = true := by
  decide +kernel

private theorem step6131 : checkRange pool (compiled 10) program 6131 1 = true := by
  decide +kernel

private theorem step6132 : checkRange pool (compiled 10) program 6132 1 = true := by
  decide +kernel

private theorem step6133 : checkRange pool (compiled 10) program 6133 1 = true := by
  decide +kernel

private theorem step6134 : checkRange pool (compiled 10) program 6134 1 = true := by
  decide +kernel

private theorem step6135 : checkRange pool (compiled 10) program 6135 1 = true := by
  decide +kernel

private theorem step6136 : checkRange pool (compiled 10) program 6136 1 = true := by
  decide +kernel

private theorem step6137 : checkRange pool (compiled 10) program 6137 1 = true := by
  decide +kernel

private theorem step6138 : checkRange pool (compiled 10) program 6138 48 = true := by
  decide +kernel

theorem valid6069 (i : ℕ) (lo : 6069 ≤ i) (hi : i < 6186) :
    valid pool (compiled 10) program i = true := by
  by_cases cut6109 : i < 6109
  · by_cases cut6088 : i < 6088
    · by_cases cut6075 : i < 6075
      · by_cases cut6072 : i < 6072
        · by_cases cut6070 : i < 6070
          · exact checkRange_at step6069 (by omega) (by omega)
          · by_cases cut6071 : i < 6071
            · exact checkRange_at step6070 (by omega) (by omega)
            · exact checkRange_at step6071 (by omega) (by omega)
        · by_cases cut6073 : i < 6073
          · exact checkRange_at step6072 (by omega) (by omega)
          · by_cases cut6074 : i < 6074
            · exact checkRange_at step6073 (by omega) (by omega)
            · exact checkRange_at step6074 (by omega) (by omega)
      · by_cases cut6084 : i < 6084
        · by_cases cut6076 : i < 6076
          · exact checkRange_at step6075 (by omega) (by omega)
          · by_cases cut6077 : i < 6077
            · exact checkRange_at step6076 (by omega) (by omega)
            · exact checkRange_at step6077 (by omega) (by omega)
        · by_cases cut6086 : i < 6086
          · by_cases cut6085 : i < 6085
            · exact checkRange_at step6084 (by omega) (by omega)
            · exact checkRange_at step6085 (by omega) (by omega)
          · by_cases cut6087 : i < 6087
            · exact checkRange_at step6086 (by omega) (by omega)
            · exact checkRange_at step6087 (by omega) (by omega)
    · by_cases cut6096 : i < 6096
      · by_cases cut6092 : i < 6092
        · by_cases cut6089 : i < 6089
          · exact checkRange_at step6088 (by omega) (by omega)
          · by_cases cut6091 : i < 6091
            · exact checkRange_at step6089 (by omega) (by omega)
            · exact checkRange_at step6091 (by omega) (by omega)
        · by_cases cut6094 : i < 6094
          · by_cases cut6093 : i < 6093
            · exact checkRange_at step6092 (by omega) (by omega)
            · exact checkRange_at step6093 (by omega) (by omega)
          · by_cases cut6095 : i < 6095
            · exact checkRange_at step6094 (by omega) (by omega)
            · exact checkRange_at step6095 (by omega) (by omega)
      · by_cases cut6101 : i < 6101
        · by_cases cut6098 : i < 6098
          · exact checkRange_at step6096 (by omega) (by omega)
          · by_cases cut6100 : i < 6100
            · exact checkRange_at step6098 (by omega) (by omega)
            · exact checkRange_at step6100 (by omega) (by omega)
        · by_cases cut6106 : i < 6106
          · by_cases cut6102 : i < 6102
            · exact checkRange_at step6101 (by omega) (by omega)
            · exact checkRange_at step6102 (by omega) (by omega)
          · by_cases cut6107 : i < 6107
            · exact checkRange_at step6106 (by omega) (by omega)
            · exact checkRange_at step6107 (by omega) (by omega)
  · by_cases cut6125 : i < 6125
    · by_cases cut6117 : i < 6117
      · by_cases cut6112 : i < 6112
        · by_cases cut6110 : i < 6110
          · exact checkRange_at step6109 (by omega) (by omega)
          · by_cases cut6111 : i < 6111
            · exact checkRange_at step6110 (by omega) (by omega)
            · exact checkRange_at step6111 (by omega) (by omega)
        · by_cases cut6114 : i < 6114
          · by_cases cut6113 : i < 6113
            · exact checkRange_at step6112 (by omega) (by omega)
            · exact checkRange_at step6113 (by omega) (by omega)
          · by_cases cut6116 : i < 6116
            · exact checkRange_at step6114 (by omega) (by omega)
            · exact checkRange_at step6116 (by omega) (by omega)
      · by_cases cut6120 : i < 6120
        · by_cases cut6118 : i < 6118
          · exact checkRange_at step6117 (by omega) (by omega)
          · by_cases cut6119 : i < 6119
            · exact checkRange_at step6118 (by omega) (by omega)
            · exact checkRange_at step6119 (by omega) (by omega)
        · by_cases cut6122 : i < 6122
          · by_cases cut6121 : i < 6121
            · exact checkRange_at step6120 (by omega) (by omega)
            · exact checkRange_at step6121 (by omega) (by omega)
          · by_cases cut6123 : i < 6123
            · exact checkRange_at step6122 (by omega) (by omega)
            · exact checkRange_at step6123 (by omega) (by omega)
    · by_cases cut6132 : i < 6132
      · by_cases cut6128 : i < 6128
        · by_cases cut6126 : i < 6126
          · exact checkRange_at step6125 (by omega) (by omega)
          · by_cases cut6127 : i < 6127
            · exact checkRange_at step6126 (by omega) (by omega)
            · exact checkRange_at step6127 (by omega) (by omega)
        · by_cases cut6130 : i < 6130
          · by_cases cut6129 : i < 6129
            · exact checkRange_at step6128 (by omega) (by omega)
            · exact checkRange_at step6129 (by omega) (by omega)
          · by_cases cut6131 : i < 6131
            · exact checkRange_at step6130 (by omega) (by omega)
            · exact checkRange_at step6131 (by omega) (by omega)
      · by_cases cut6135 : i < 6135
        · by_cases cut6133 : i < 6133
          · exact checkRange_at step6132 (by omega) (by omega)
          · by_cases cut6134 : i < 6134
            · exact checkRange_at step6133 (by omega) (by omega)
            · exact checkRange_at step6134 (by omega) (by omega)
        · by_cases cut6137 : i < 6137
          · by_cases cut6136 : i < 6136
            · exact checkRange_at step6135 (by omega) (by omega)
            · exact checkRange_at step6136 (by omega) (by omega)
          · by_cases cut6138 : i < 6138
            · exact checkRange_at step6137 (by omega) (by omega)
            · exact checkRange_at step6138 (by omega) (by omega)

end FreezeTag.Disk.Boundary.Certified.N10
