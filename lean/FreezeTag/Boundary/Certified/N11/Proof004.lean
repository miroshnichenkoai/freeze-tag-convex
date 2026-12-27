import FreezeTag.Boundary.Certificate
import FreezeTag.Boundary.Certified.N11.Program

namespace FreezeTag.Disk.Boundary.Certified.N11
open FreezeTag.Disk.Boundary.Certificate

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

private theorem step8104 : checkRange pool (compiled 11) program 8104 1 = true := by
  decide +kernel

private theorem step8105 : checkRange pool (compiled 11) program 8105 4 = true := by
  decide +kernel

private theorem step8109 : checkRange pool (compiled 11) program 8109 1 = true := by
  decide +kernel

private theorem step8110 : checkRange pool (compiled 11) program 8110 3 = true := by
  decide +kernel

private theorem step8113 : checkRange pool (compiled 11) program 8113 1 = true := by
  decide +kernel

private theorem step8114 : checkRange pool (compiled 11) program 8114 1 = true := by
  decide +kernel

private theorem step8115 : checkRange pool (compiled 11) program 8115 1 = true := by
  decide +kernel

private theorem step8116 : checkRange pool (compiled 11) program 8116 3 = true := by
  decide +kernel

private theorem step8119 : checkRange pool (compiled 11) program 8119 1 = true := by
  decide +kernel

private theorem step8120 : checkRange pool (compiled 11) program 8120 1 = true := by
  decide +kernel

private theorem step8121 : checkRange pool (compiled 11) program 8121 1 = true := by
  decide +kernel

private theorem step8122 : checkRange pool (compiled 11) program 8122 1 = true := by
  decide +kernel

private theorem step8123 : checkRange pool (compiled 11) program 8123 2 = true := by
  decide +kernel

private theorem step8125 : checkRange pool (compiled 11) program 8125 2 = true := by
  decide +kernel

private theorem step8127 : checkRange pool (compiled 11) program 8127 1 = true := by
  decide +kernel

private theorem step8128 : checkRange pool (compiled 11) program 8128 1 = true := by
  decide +kernel

private theorem step8129 : checkRange pool (compiled 11) program 8129 1 = true := by
  decide +kernel

private theorem step8130 : checkRange pool (compiled 11) program 8130 2 = true := by
  decide +kernel

private theorem step8132 : checkRange pool (compiled 11) program 8132 1 = true := by
  decide +kernel

private theorem step8133 : checkRange pool (compiled 11) program 8133 1 = true := by
  decide +kernel

private theorem step8134 : checkRange pool (compiled 11) program 8134 1 = true := by
  decide +kernel

private theorem step8135 : checkRange pool (compiled 11) program 8135 1 = true := by
  decide +kernel

private theorem step8136 : checkRange pool (compiled 11) program 8136 1 = true := by
  decide +kernel

private theorem step8137 : checkRange pool (compiled 11) program 8137 1 = true := by
  decide +kernel

private theorem step8138 : checkRange pool (compiled 11) program 8138 1 = true := by
  decide +kernel

private theorem step8139 : checkRange pool (compiled 11) program 8139 1 = true := by
  decide +kernel

private theorem step8140 : checkRange pool (compiled 11) program 8140 1 = true := by
  decide +kernel

private theorem step8141 : checkRange pool (compiled 11) program 8141 1 = true := by
  decide +kernel

private theorem step8142 : checkRange pool (compiled 11) program 8142 4 = true := by
  decide +kernel

private theorem step8146 : checkRange pool (compiled 11) program 8146 1 = true := by
  decide +kernel

private theorem step8147 : checkRange pool (compiled 11) program 8147 2 = true := by
  decide +kernel

private theorem step8149 : checkRange pool (compiled 11) program 8149 3 = true := by
  decide +kernel

private theorem step8152 : checkRange pool (compiled 11) program 8152 1 = true := by
  decide +kernel

private theorem step8153 : checkRange pool (compiled 11) program 8153 1 = true := by
  decide +kernel

private theorem step8154 : checkRange pool (compiled 11) program 8154 2 = true := by
  decide +kernel

private theorem step8156 : checkRange pool (compiled 11) program 8156 2 = true := by
  decide +kernel

private theorem step8158 : checkRange pool (compiled 11) program 8158 1 = true := by
  decide +kernel

private theorem step8159 : checkRange pool (compiled 11) program 8159 1 = true := by
  decide +kernel

private theorem step8160 : checkRange pool (compiled 11) program 8160 2 = true := by
  decide +kernel

private theorem step8162 : checkRange pool (compiled 11) program 8162 1 = true := by
  decide +kernel

private theorem step8163 : checkRange pool (compiled 11) program 8163 1 = true := by
  decide +kernel

private theorem step8164 : checkRange pool (compiled 11) program 8164 3 = true := by
  decide +kernel

private theorem step8167 : checkRange pool (compiled 11) program 8167 1 = true := by
  decide +kernel

private theorem step8168 : checkRange pool (compiled 11) program 8168 1 = true := by
  decide +kernel

private theorem step8169 : checkRange pool (compiled 11) program 8169 23 = true := by
  decide +kernel

private theorem step8192 : checkRange pool (compiled 11) program 8192 3 = true := by
  decide +kernel

private theorem step8195 : checkRange pool (compiled 11) program 8195 4 = true := by
  decide +kernel

private theorem step8199 : checkRange pool (compiled 11) program 8199 2 = true := by
  decide +kernel

private theorem step8201 : checkRange pool (compiled 11) program 8201 1 = true := by
  decide +kernel

private theorem step8202 : checkRange pool (compiled 11) program 8202 1 = true := by
  decide +kernel

private theorem step8203 : checkRange pool (compiled 11) program 8203 1 = true := by
  decide +kernel

private theorem step8204 : checkRange pool (compiled 11) program 8204 1 = true := by
  decide +kernel

private theorem step8205 : checkRange pool (compiled 11) program 8205 1 = true := by
  decide +kernel

private theorem step8206 : checkRange pool (compiled 11) program 8206 1 = true := by
  decide +kernel

private theorem step8207 : checkRange pool (compiled 11) program 8207 2 = true := by
  decide +kernel

theorem valid8104 (i : ℕ) (lo : 8104 ≤ i) (hi : i < 8209) :
    valid pool (compiled 11) program i = true := by
  by_cases cut8141 : i < 8141
  · by_cases cut8125 : i < 8125
    · by_cases cut8115 : i < 8115
      · by_cases cut8110 : i < 8110
        · by_cases cut8105 : i < 8105
          · exact checkRange_at step8104 (by omega) (by omega)
          · by_cases cut8109 : i < 8109
            · exact checkRange_at step8105 (by omega) (by omega)
            · exact checkRange_at step8109 (by omega) (by omega)
        · by_cases cut8113 : i < 8113
          · exact checkRange_at step8110 (by omega) (by omega)
          · by_cases cut8114 : i < 8114
            · exact checkRange_at step8113 (by omega) (by omega)
            · exact checkRange_at step8114 (by omega) (by omega)
      · by_cases cut8120 : i < 8120
        · by_cases cut8116 : i < 8116
          · exact checkRange_at step8115 (by omega) (by omega)
          · by_cases cut8119 : i < 8119
            · exact checkRange_at step8116 (by omega) (by omega)
            · exact checkRange_at step8119 (by omega) (by omega)
        · by_cases cut8122 : i < 8122
          · by_cases cut8121 : i < 8121
            · exact checkRange_at step8120 (by omega) (by omega)
            · exact checkRange_at step8121 (by omega) (by omega)
          · by_cases cut8123 : i < 8123
            · exact checkRange_at step8122 (by omega) (by omega)
            · exact checkRange_at step8123 (by omega) (by omega)
    · by_cases cut8134 : i < 8134
      · by_cases cut8129 : i < 8129
        · by_cases cut8127 : i < 8127
          · exact checkRange_at step8125 (by omega) (by omega)
          · by_cases cut8128 : i < 8128
            · exact checkRange_at step8127 (by omega) (by omega)
            · exact checkRange_at step8128 (by omega) (by omega)
        · by_cases cut8132 : i < 8132
          · by_cases cut8130 : i < 8130
            · exact checkRange_at step8129 (by omega) (by omega)
            · exact checkRange_at step8130 (by omega) (by omega)
          · by_cases cut8133 : i < 8133
            · exact checkRange_at step8132 (by omega) (by omega)
            · exact checkRange_at step8133 (by omega) (by omega)
      · by_cases cut8137 : i < 8137
        · by_cases cut8135 : i < 8135
          · exact checkRange_at step8134 (by omega) (by omega)
          · by_cases cut8136 : i < 8136
            · exact checkRange_at step8135 (by omega) (by omega)
            · exact checkRange_at step8136 (by omega) (by omega)
        · by_cases cut8139 : i < 8139
          · by_cases cut8138 : i < 8138
            · exact checkRange_at step8137 (by omega) (by omega)
            · exact checkRange_at step8138 (by omega) (by omega)
          · by_cases cut8140 : i < 8140
            · exact checkRange_at step8139 (by omega) (by omega)
            · exact checkRange_at step8140 (by omega) (by omega)
  · by_cases cut8164 : i < 8164
    · by_cases cut8154 : i < 8154
      · by_cases cut8147 : i < 8147
        · by_cases cut8142 : i < 8142
          · exact checkRange_at step8141 (by omega) (by omega)
          · by_cases cut8146 : i < 8146
            · exact checkRange_at step8142 (by omega) (by omega)
            · exact checkRange_at step8146 (by omega) (by omega)
        · by_cases cut8152 : i < 8152
          · by_cases cut8149 : i < 8149
            · exact checkRange_at step8147 (by omega) (by omega)
            · exact checkRange_at step8149 (by omega) (by omega)
          · by_cases cut8153 : i < 8153
            · exact checkRange_at step8152 (by omega) (by omega)
            · exact checkRange_at step8153 (by omega) (by omega)
      · by_cases cut8159 : i < 8159
        · by_cases cut8156 : i < 8156
          · exact checkRange_at step8154 (by omega) (by omega)
          · by_cases cut8158 : i < 8158
            · exact checkRange_at step8156 (by omega) (by omega)
            · exact checkRange_at step8158 (by omega) (by omega)
        · by_cases cut8162 : i < 8162
          · by_cases cut8160 : i < 8160
            · exact checkRange_at step8159 (by omega) (by omega)
            · exact checkRange_at step8160 (by omega) (by omega)
          · by_cases cut8163 : i < 8163
            · exact checkRange_at step8162 (by omega) (by omega)
            · exact checkRange_at step8163 (by omega) (by omega)
    · by_cases cut8201 : i < 8201
      · by_cases cut8169 : i < 8169
        · by_cases cut8167 : i < 8167
          · exact checkRange_at step8164 (by omega) (by omega)
          · by_cases cut8168 : i < 8168
            · exact checkRange_at step8167 (by omega) (by omega)
            · exact checkRange_at step8168 (by omega) (by omega)
        · by_cases cut8195 : i < 8195
          · by_cases cut8192 : i < 8192
            · exact checkRange_at step8169 (by omega) (by omega)
            · exact checkRange_at step8192 (by omega) (by omega)
          · by_cases cut8199 : i < 8199
            · exact checkRange_at step8195 (by omega) (by omega)
            · exact checkRange_at step8199 (by omega) (by omega)
      · by_cases cut8204 : i < 8204
        · by_cases cut8202 : i < 8202
          · exact checkRange_at step8201 (by omega) (by omega)
          · by_cases cut8203 : i < 8203
            · exact checkRange_at step8202 (by omega) (by omega)
            · exact checkRange_at step8203 (by omega) (by omega)
        · by_cases cut8206 : i < 8206
          · by_cases cut8205 : i < 8205
            · exact checkRange_at step8204 (by omega) (by omega)
            · exact checkRange_at step8205 (by omega) (by omega)
          · by_cases cut8207 : i < 8207
            · exact checkRange_at step8206 (by omega) (by omega)
            · exact checkRange_at step8207 (by omega) (by omega)

end FreezeTag.Disk.Boundary.Certified.N11
