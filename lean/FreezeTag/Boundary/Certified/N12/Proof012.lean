import FreezeTag.Boundary.Certificate
import FreezeTag.Boundary.Certified.N12.Program

namespace FreezeTag.Disk.Boundary.Certified.N12
open FreezeTag.Disk.Boundary.Certificate

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

private theorem step12170 : checkRange pool (compiled 12) program 12170 1 = true := by
  decide +kernel

private theorem step12171 : checkRange pool (compiled 12) program 12171 1 = true := by
  decide +kernel

private theorem step12172 : checkRange pool (compiled 12) program 12172 2 = true := by
  decide +kernel

private theorem step12174 : checkRange pool (compiled 12) program 12174 1 = true := by
  decide +kernel

private theorem step12175 : checkRange pool (compiled 12) program 12175 1 = true := by
  decide +kernel

private theorem step12176 : checkRange pool (compiled 12) program 12176 1 = true := by
  decide +kernel

private theorem step12177 : checkRange pool (compiled 12) program 12177 1 = true := by
  decide +kernel

private theorem step12178 : checkRange pool (compiled 12) program 12178 1 = true := by
  decide +kernel

private theorem step12179 : checkRange pool (compiled 12) program 12179 1 = true := by
  decide +kernel

private theorem step12180 : checkRange pool (compiled 12) program 12180 1 = true := by
  decide +kernel

private theorem step12181 : checkRange pool (compiled 12) program 12181 1 = true := by
  decide +kernel

private theorem step12182 : checkRange pool (compiled 12) program 12182 1 = true := by
  decide +kernel

private theorem step12183 : checkRange pool (compiled 12) program 12183 1 = true := by
  decide +kernel

private theorem step12184 : checkRange pool (compiled 12) program 12184 2 = true := by
  decide +kernel

private theorem step12186 : checkRange pool (compiled 12) program 12186 1 = true := by
  decide +kernel

private theorem step12187 : checkRange pool (compiled 12) program 12187 1 = true := by
  decide +kernel

private theorem step12188 : checkRange pool (compiled 12) program 12188 1 = true := by
  decide +kernel

private theorem step12189 : checkRange pool (compiled 12) program 12189 1 = true := by
  decide +kernel

private theorem step12190 : checkRange pool (compiled 12) program 12190 1 = true := by
  decide +kernel

private theorem step12191 : checkRange pool (compiled 12) program 12191 1 = true := by
  decide +kernel

private theorem step12192 : checkRange pool (compiled 12) program 12192 1 = true := by
  decide +kernel

private theorem step12193 : checkRange pool (compiled 12) program 12193 1 = true := by
  decide +kernel

private theorem step12194 : checkRange pool (compiled 12) program 12194 1 = true := by
  decide +kernel

private theorem step12195 : checkRange pool (compiled 12) program 12195 1 = true := by
  decide +kernel

private theorem step12196 : checkRange pool (compiled 12) program 12196 1 = true := by
  decide +kernel

private theorem step12197 : checkRange pool (compiled 12) program 12197 1 = true := by
  decide +kernel

private theorem step12198 : checkRange pool (compiled 12) program 12198 1 = true := by
  decide +kernel

private theorem step12199 : checkRange pool (compiled 12) program 12199 1 = true := by
  decide +kernel

private theorem step12200 : checkRange pool (compiled 12) program 12200 1 = true := by
  decide +kernel

private theorem step12201 : checkRange pool (compiled 12) program 12201 1 = true := by
  decide +kernel

private theorem step12202 : checkRange pool (compiled 12) program 12202 1 = true := by
  decide +kernel

private theorem step12203 : checkRange pool (compiled 12) program 12203 1 = true := by
  decide +kernel

private theorem step12204 : checkRange pool (compiled 12) program 12204 1 = true := by
  decide +kernel

private theorem step12205 : checkRange pool (compiled 12) program 12205 1 = true := by
  decide +kernel

private theorem step12206 : checkRange pool (compiled 12) program 12206 1 = true := by
  decide +kernel

private theorem step12207 : checkRange pool (compiled 12) program 12207 1 = true := by
  decide +kernel

private theorem step12208 : checkRange pool (compiled 12) program 12208 3 = true := by
  decide +kernel

private theorem step12211 : checkRange pool (compiled 12) program 12211 1 = true := by
  decide +kernel

private theorem step12212 : checkRange pool (compiled 12) program 12212 1 = true := by
  decide +kernel

private theorem step12213 : checkRange pool (compiled 12) program 12213 2 = true := by
  decide +kernel

private theorem step12215 : checkRange pool (compiled 12) program 12215 1 = true := by
  decide +kernel

private theorem step12216 : checkRange pool (compiled 12) program 12216 1 = true := by
  decide +kernel

private theorem step12217 : checkRange pool (compiled 12) program 12217 1 = true := by
  decide +kernel

private theorem step12218 : checkRange pool (compiled 12) program 12218 1 = true := by
  decide +kernel

private theorem step12219 : checkRange pool (compiled 12) program 12219 1 = true := by
  decide +kernel

private theorem step12220 : checkRange pool (compiled 12) program 12220 1 = true := by
  decide +kernel

private theorem step12221 : checkRange pool (compiled 12) program 12221 6 = true := by
  decide +kernel

private theorem step12227 : checkRange pool (compiled 12) program 12227 3 = true := by
  decide +kernel

private theorem step12230 : checkRange pool (compiled 12) program 12230 1 = true := by
  decide +kernel

private theorem step12231 : checkRange pool (compiled 12) program 12231 1 = true := by
  decide +kernel

private theorem step12232 : checkRange pool (compiled 12) program 12232 2 = true := by
  decide +kernel

private theorem step12234 : checkRange pool (compiled 12) program 12234 1 = true := by
  decide +kernel

private theorem step12235 : checkRange pool (compiled 12) program 12235 1 = true := by
  decide +kernel

private theorem step12236 : checkRange pool (compiled 12) program 12236 1 = true := by
  decide +kernel

private theorem step12237 : checkRange pool (compiled 12) program 12237 1 = true := by
  decide +kernel

theorem valid12170 (i : ℕ) (lo : 12170 ≤ i) (hi : i < 12238) :
    valid pool (compiled 12) program i = true := by
  by_cases cut12199 : i < 12199
  · by_cases cut12184 : i < 12184
    · by_cases cut12177 : i < 12177
      · by_cases cut12174 : i < 12174
        · by_cases cut12171 : i < 12171
          · exact checkRange_at step12170 (by omega) (by omega)
          · by_cases cut12172 : i < 12172
            · exact checkRange_at step12171 (by omega) (by omega)
            · exact checkRange_at step12172 (by omega) (by omega)
        · by_cases cut12175 : i < 12175
          · exact checkRange_at step12174 (by omega) (by omega)
          · by_cases cut12176 : i < 12176
            · exact checkRange_at step12175 (by omega) (by omega)
            · exact checkRange_at step12176 (by omega) (by omega)
      · by_cases cut12180 : i < 12180
        · by_cases cut12178 : i < 12178
          · exact checkRange_at step12177 (by omega) (by omega)
          · by_cases cut12179 : i < 12179
            · exact checkRange_at step12178 (by omega) (by omega)
            · exact checkRange_at step12179 (by omega) (by omega)
        · by_cases cut12182 : i < 12182
          · by_cases cut12181 : i < 12181
            · exact checkRange_at step12180 (by omega) (by omega)
            · exact checkRange_at step12181 (by omega) (by omega)
          · by_cases cut12183 : i < 12183
            · exact checkRange_at step12182 (by omega) (by omega)
            · exact checkRange_at step12183 (by omega) (by omega)
    · by_cases cut12192 : i < 12192
      · by_cases cut12188 : i < 12188
        · by_cases cut12186 : i < 12186
          · exact checkRange_at step12184 (by omega) (by omega)
          · by_cases cut12187 : i < 12187
            · exact checkRange_at step12186 (by omega) (by omega)
            · exact checkRange_at step12187 (by omega) (by omega)
        · by_cases cut12190 : i < 12190
          · by_cases cut12189 : i < 12189
            · exact checkRange_at step12188 (by omega) (by omega)
            · exact checkRange_at step12189 (by omega) (by omega)
          · by_cases cut12191 : i < 12191
            · exact checkRange_at step12190 (by omega) (by omega)
            · exact checkRange_at step12191 (by omega) (by omega)
      · by_cases cut12195 : i < 12195
        · by_cases cut12193 : i < 12193
          · exact checkRange_at step12192 (by omega) (by omega)
          · by_cases cut12194 : i < 12194
            · exact checkRange_at step12193 (by omega) (by omega)
            · exact checkRange_at step12194 (by omega) (by omega)
        · by_cases cut12197 : i < 12197
          · by_cases cut12196 : i < 12196
            · exact checkRange_at step12195 (by omega) (by omega)
            · exact checkRange_at step12196 (by omega) (by omega)
          · by_cases cut12198 : i < 12198
            · exact checkRange_at step12197 (by omega) (by omega)
            · exact checkRange_at step12198 (by omega) (by omega)
  · by_cases cut12216 : i < 12216
    · by_cases cut12206 : i < 12206
      · by_cases cut12202 : i < 12202
        · by_cases cut12200 : i < 12200
          · exact checkRange_at step12199 (by omega) (by omega)
          · by_cases cut12201 : i < 12201
            · exact checkRange_at step12200 (by omega) (by omega)
            · exact checkRange_at step12201 (by omega) (by omega)
        · by_cases cut12204 : i < 12204
          · by_cases cut12203 : i < 12203
            · exact checkRange_at step12202 (by omega) (by omega)
            · exact checkRange_at step12203 (by omega) (by omega)
          · by_cases cut12205 : i < 12205
            · exact checkRange_at step12204 (by omega) (by omega)
            · exact checkRange_at step12205 (by omega) (by omega)
      · by_cases cut12211 : i < 12211
        · by_cases cut12207 : i < 12207
          · exact checkRange_at step12206 (by omega) (by omega)
          · by_cases cut12208 : i < 12208
            · exact checkRange_at step12207 (by omega) (by omega)
            · exact checkRange_at step12208 (by omega) (by omega)
        · by_cases cut12213 : i < 12213
          · by_cases cut12212 : i < 12212
            · exact checkRange_at step12211 (by omega) (by omega)
            · exact checkRange_at step12212 (by omega) (by omega)
          · by_cases cut12215 : i < 12215
            · exact checkRange_at step12213 (by omega) (by omega)
            · exact checkRange_at step12215 (by omega) (by omega)
    · by_cases cut12230 : i < 12230
      · by_cases cut12219 : i < 12219
        · by_cases cut12217 : i < 12217
          · exact checkRange_at step12216 (by omega) (by omega)
          · by_cases cut12218 : i < 12218
            · exact checkRange_at step12217 (by omega) (by omega)
            · exact checkRange_at step12218 (by omega) (by omega)
        · by_cases cut12221 : i < 12221
          · by_cases cut12220 : i < 12220
            · exact checkRange_at step12219 (by omega) (by omega)
            · exact checkRange_at step12220 (by omega) (by omega)
          · by_cases cut12227 : i < 12227
            · exact checkRange_at step12221 (by omega) (by omega)
            · exact checkRange_at step12227 (by omega) (by omega)
      · by_cases cut12234 : i < 12234
        · by_cases cut12231 : i < 12231
          · exact checkRange_at step12230 (by omega) (by omega)
          · by_cases cut12232 : i < 12232
            · exact checkRange_at step12231 (by omega) (by omega)
            · exact checkRange_at step12232 (by omega) (by omega)
        · by_cases cut12236 : i < 12236
          · by_cases cut12235 : i < 12235
            · exact checkRange_at step12234 (by omega) (by omega)
            · exact checkRange_at step12235 (by omega) (by omega)
          · by_cases cut12237 : i < 12237
            · exact checkRange_at step12236 (by omega) (by omega)
            · exact checkRange_at step12237 (by omega) (by omega)

end FreezeTag.Disk.Boundary.Certified.N12
