import FreezeTag.Boundary.Certificate
import FreezeTag.Boundary.Certified.N12.Program

namespace FreezeTag.Disk.Boundary.Certified.N12
open FreezeTag.Disk.Boundary.Certificate

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

private theorem step12108 : checkRange pool (compiled 12) program 12108 1 = true := by
  decide +kernel

private theorem step12109 : checkRange pool (compiled 12) program 12109 1 = true := by
  decide +kernel

private theorem step12110 : checkRange pool (compiled 12) program 12110 1 = true := by
  decide +kernel

private theorem step12111 : checkRange pool (compiled 12) program 12111 1 = true := by
  decide +kernel

private theorem step12112 : checkRange pool (compiled 12) program 12112 1 = true := by
  decide +kernel

private theorem step12113 : checkRange pool (compiled 12) program 12113 1 = true := by
  decide +kernel

private theorem step12114 : checkRange pool (compiled 12) program 12114 1 = true := by
  decide +kernel

private theorem step12115 : checkRange pool (compiled 12) program 12115 1 = true := by
  decide +kernel

private theorem step12116 : checkRange pool (compiled 12) program 12116 1 = true := by
  decide +kernel

private theorem step12117 : checkRange pool (compiled 12) program 12117 1 = true := by
  decide +kernel

private theorem step12118 : checkRange pool (compiled 12) program 12118 1 = true := by
  decide +kernel

private theorem step12119 : checkRange pool (compiled 12) program 12119 2 = true := by
  decide +kernel

private theorem step12121 : checkRange pool (compiled 12) program 12121 1 = true := by
  decide +kernel

private theorem step12122 : checkRange pool (compiled 12) program 12122 1 = true := by
  decide +kernel

private theorem step12123 : checkRange pool (compiled 12) program 12123 1 = true := by
  decide +kernel

private theorem step12124 : checkRange pool (compiled 12) program 12124 1 = true := by
  decide +kernel

private theorem step12125 : checkRange pool (compiled 12) program 12125 1 = true := by
  decide +kernel

private theorem step12126 : checkRange pool (compiled 12) program 12126 1 = true := by
  decide +kernel

private theorem step12127 : checkRange pool (compiled 12) program 12127 1 = true := by
  decide +kernel

private theorem step12128 : checkRange pool (compiled 12) program 12128 1 = true := by
  decide +kernel

private theorem step12129 : checkRange pool (compiled 12) program 12129 1 = true := by
  decide +kernel

private theorem step12130 : checkRange pool (compiled 12) program 12130 1 = true := by
  decide +kernel

private theorem step12131 : checkRange pool (compiled 12) program 12131 2 = true := by
  decide +kernel

private theorem step12133 : checkRange pool (compiled 12) program 12133 1 = true := by
  decide +kernel

private theorem step12134 : checkRange pool (compiled 12) program 12134 1 = true := by
  decide +kernel

private theorem step12135 : checkRange pool (compiled 12) program 12135 2 = true := by
  decide +kernel

private theorem step12137 : checkRange pool (compiled 12) program 12137 1 = true := by
  decide +kernel

private theorem step12138 : checkRange pool (compiled 12) program 12138 3 = true := by
  decide +kernel

private theorem step12141 : checkRange pool (compiled 12) program 12141 1 = true := by
  decide +kernel

private theorem step12142 : checkRange pool (compiled 12) program 12142 1 = true := by
  decide +kernel

private theorem step12143 : checkRange pool (compiled 12) program 12143 1 = true := by
  decide +kernel

private theorem step12144 : checkRange pool (compiled 12) program 12144 2 = true := by
  decide +kernel

private theorem step12146 : checkRange pool (compiled 12) program 12146 1 = true := by
  decide +kernel

private theorem step12147 : checkRange pool (compiled 12) program 12147 1 = true := by
  decide +kernel

private theorem step12148 : checkRange pool (compiled 12) program 12148 1 = true := by
  decide +kernel

private theorem step12149 : checkRange pool (compiled 12) program 12149 1 = true := by
  decide +kernel

private theorem step12150 : checkRange pool (compiled 12) program 12150 1 = true := by
  decide +kernel

private theorem step12151 : checkRange pool (compiled 12) program 12151 1 = true := by
  decide +kernel

private theorem step12152 : checkRange pool (compiled 12) program 12152 1 = true := by
  decide +kernel

private theorem step12153 : checkRange pool (compiled 12) program 12153 1 = true := by
  decide +kernel

private theorem step12154 : checkRange pool (compiled 12) program 12154 1 = true := by
  decide +kernel

private theorem step12155 : checkRange pool (compiled 12) program 12155 1 = true := by
  decide +kernel

private theorem step12156 : checkRange pool (compiled 12) program 12156 2 = true := by
  decide +kernel

private theorem step12158 : checkRange pool (compiled 12) program 12158 1 = true := by
  decide +kernel

private theorem step12159 : checkRange pool (compiled 12) program 12159 1 = true := by
  decide +kernel

private theorem step12160 : checkRange pool (compiled 12) program 12160 1 = true := by
  decide +kernel

private theorem step12161 : checkRange pool (compiled 12) program 12161 1 = true := by
  decide +kernel

private theorem step12162 : checkRange pool (compiled 12) program 12162 1 = true := by
  decide +kernel

private theorem step12163 : checkRange pool (compiled 12) program 12163 1 = true := by
  decide +kernel

private theorem step12164 : checkRange pool (compiled 12) program 12164 1 = true := by
  decide +kernel

private theorem step12165 : checkRange pool (compiled 12) program 12165 1 = true := by
  decide +kernel

private theorem step12166 : checkRange pool (compiled 12) program 12166 1 = true := by
  decide +kernel

private theorem step12167 : checkRange pool (compiled 12) program 12167 1 = true := by
  decide +kernel

private theorem step12168 : checkRange pool (compiled 12) program 12168 1 = true := by
  decide +kernel

private theorem step12169 : checkRange pool (compiled 12) program 12169 1 = true := by
  decide +kernel

theorem valid12108 (i : ℕ) (lo : 12108 ≤ i) (hi : i < 12170) :
    valid pool (compiled 12) program i = true := by
  by_cases cut12138 : i < 12138
  · by_cases cut12122 : i < 12122
    · by_cases cut12114 : i < 12114
      · by_cases cut12111 : i < 12111
        · by_cases cut12109 : i < 12109
          · exact checkRange_at step12108 (by omega) (by omega)
          · by_cases cut12110 : i < 12110
            · exact checkRange_at step12109 (by omega) (by omega)
            · exact checkRange_at step12110 (by omega) (by omega)
        · by_cases cut12112 : i < 12112
          · exact checkRange_at step12111 (by omega) (by omega)
          · by_cases cut12113 : i < 12113
            · exact checkRange_at step12112 (by omega) (by omega)
            · exact checkRange_at step12113 (by omega) (by omega)
      · by_cases cut12117 : i < 12117
        · by_cases cut12115 : i < 12115
          · exact checkRange_at step12114 (by omega) (by omega)
          · by_cases cut12116 : i < 12116
            · exact checkRange_at step12115 (by omega) (by omega)
            · exact checkRange_at step12116 (by omega) (by omega)
        · by_cases cut12119 : i < 12119
          · by_cases cut12118 : i < 12118
            · exact checkRange_at step12117 (by omega) (by omega)
            · exact checkRange_at step12118 (by omega) (by omega)
          · by_cases cut12121 : i < 12121
            · exact checkRange_at step12119 (by omega) (by omega)
            · exact checkRange_at step12121 (by omega) (by omega)
    · by_cases cut12129 : i < 12129
      · by_cases cut12125 : i < 12125
        · by_cases cut12123 : i < 12123
          · exact checkRange_at step12122 (by omega) (by omega)
          · by_cases cut12124 : i < 12124
            · exact checkRange_at step12123 (by omega) (by omega)
            · exact checkRange_at step12124 (by omega) (by omega)
        · by_cases cut12127 : i < 12127
          · by_cases cut12126 : i < 12126
            · exact checkRange_at step12125 (by omega) (by omega)
            · exact checkRange_at step12126 (by omega) (by omega)
          · by_cases cut12128 : i < 12128
            · exact checkRange_at step12127 (by omega) (by omega)
            · exact checkRange_at step12128 (by omega) (by omega)
      · by_cases cut12133 : i < 12133
        · by_cases cut12130 : i < 12130
          · exact checkRange_at step12129 (by omega) (by omega)
          · by_cases cut12131 : i < 12131
            · exact checkRange_at step12130 (by omega) (by omega)
            · exact checkRange_at step12131 (by omega) (by omega)
        · by_cases cut12135 : i < 12135
          · by_cases cut12134 : i < 12134
            · exact checkRange_at step12133 (by omega) (by omega)
            · exact checkRange_at step12134 (by omega) (by omega)
          · by_cases cut12137 : i < 12137
            · exact checkRange_at step12135 (by omega) (by omega)
            · exact checkRange_at step12137 (by omega) (by omega)
  · by_cases cut12155 : i < 12155
    · by_cases cut12148 : i < 12148
      · by_cases cut12143 : i < 12143
        · by_cases cut12141 : i < 12141
          · exact checkRange_at step12138 (by omega) (by omega)
          · by_cases cut12142 : i < 12142
            · exact checkRange_at step12141 (by omega) (by omega)
            · exact checkRange_at step12142 (by omega) (by omega)
        · by_cases cut12146 : i < 12146
          · by_cases cut12144 : i < 12144
            · exact checkRange_at step12143 (by omega) (by omega)
            · exact checkRange_at step12144 (by omega) (by omega)
          · by_cases cut12147 : i < 12147
            · exact checkRange_at step12146 (by omega) (by omega)
            · exact checkRange_at step12147 (by omega) (by omega)
      · by_cases cut12151 : i < 12151
        · by_cases cut12149 : i < 12149
          · exact checkRange_at step12148 (by omega) (by omega)
          · by_cases cut12150 : i < 12150
            · exact checkRange_at step12149 (by omega) (by omega)
            · exact checkRange_at step12150 (by omega) (by omega)
        · by_cases cut12153 : i < 12153
          · by_cases cut12152 : i < 12152
            · exact checkRange_at step12151 (by omega) (by omega)
            · exact checkRange_at step12152 (by omega) (by omega)
          · by_cases cut12154 : i < 12154
            · exact checkRange_at step12153 (by omega) (by omega)
            · exact checkRange_at step12154 (by omega) (by omega)
    · by_cases cut12163 : i < 12163
      · by_cases cut12159 : i < 12159
        · by_cases cut12156 : i < 12156
          · exact checkRange_at step12155 (by omega) (by omega)
          · by_cases cut12158 : i < 12158
            · exact checkRange_at step12156 (by omega) (by omega)
            · exact checkRange_at step12158 (by omega) (by omega)
        · by_cases cut12161 : i < 12161
          · by_cases cut12160 : i < 12160
            · exact checkRange_at step12159 (by omega) (by omega)
            · exact checkRange_at step12160 (by omega) (by omega)
          · by_cases cut12162 : i < 12162
            · exact checkRange_at step12161 (by omega) (by omega)
            · exact checkRange_at step12162 (by omega) (by omega)
      · by_cases cut12166 : i < 12166
        · by_cases cut12164 : i < 12164
          · exact checkRange_at step12163 (by omega) (by omega)
          · by_cases cut12165 : i < 12165
            · exact checkRange_at step12164 (by omega) (by omega)
            · exact checkRange_at step12165 (by omega) (by omega)
        · by_cases cut12168 : i < 12168
          · by_cases cut12167 : i < 12167
            · exact checkRange_at step12166 (by omega) (by omega)
            · exact checkRange_at step12167 (by omega) (by omega)
          · by_cases cut12169 : i < 12169
            · exact checkRange_at step12168 (by omega) (by omega)
            · exact checkRange_at step12169 (by omega) (by omega)

end FreezeTag.Disk.Boundary.Certified.N12
