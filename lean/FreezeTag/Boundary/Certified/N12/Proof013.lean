import FreezeTag.Boundary.Certificate
import FreezeTag.Boundary.Certified.N12.Program

namespace FreezeTag.Disk.Boundary.Certified.N12
open FreezeTag.Disk.Boundary.Certificate

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

private theorem step12238 : checkRange pool (compiled 12) program 12238 1 = true := by
  decide +kernel

private theorem step12239 : checkRange pool (compiled 12) program 12239 1 = true := by
  decide +kernel

private theorem step12240 : checkRange pool (compiled 12) program 12240 1 = true := by
  decide +kernel

private theorem step12241 : checkRange pool (compiled 12) program 12241 1 = true := by
  decide +kernel

private theorem step12242 : checkRange pool (compiled 12) program 12242 1 = true := by
  decide +kernel

private theorem step12243 : checkRange pool (compiled 12) program 12243 1 = true := by
  decide +kernel

private theorem step12244 : checkRange pool (compiled 12) program 12244 1 = true := by
  decide +kernel

private theorem step12245 : checkRange pool (compiled 12) program 12245 4 = true := by
  decide +kernel

private theorem step12249 : checkRange pool (compiled 12) program 12249 1 = true := by
  decide +kernel

private theorem step12250 : checkRange pool (compiled 12) program 12250 1 = true := by
  decide +kernel

private theorem step12251 : checkRange pool (compiled 12) program 12251 1 = true := by
  decide +kernel

private theorem step12252 : checkRange pool (compiled 12) program 12252 2 = true := by
  decide +kernel

private theorem step12254 : checkRange pool (compiled 12) program 12254 1 = true := by
  decide +kernel

private theorem step12255 : checkRange pool (compiled 12) program 12255 1 = true := by
  decide +kernel

private theorem step12256 : checkRange pool (compiled 12) program 12256 1 = true := by
  decide +kernel

private theorem step12257 : checkRange pool (compiled 12) program 12257 2 = true := by
  decide +kernel

private theorem step12259 : checkRange pool (compiled 12) program 12259 1 = true := by
  decide +kernel

private theorem step12260 : checkRange pool (compiled 12) program 12260 1 = true := by
  decide +kernel

private theorem step12261 : checkRange pool (compiled 12) program 12261 1 = true := by
  decide +kernel

private theorem step12262 : checkRange pool (compiled 12) program 12262 1 = true := by
  decide +kernel

private theorem step12263 : checkRange pool (compiled 12) program 12263 1 = true := by
  decide +kernel

private theorem step12264 : checkRange pool (compiled 12) program 12264 1 = true := by
  decide +kernel

private theorem step12265 : checkRange pool (compiled 12) program 12265 1 = true := by
  decide +kernel

private theorem step12266 : checkRange pool (compiled 12) program 12266 1 = true := by
  decide +kernel

private theorem step12267 : checkRange pool (compiled 12) program 12267 1 = true := by
  decide +kernel

private theorem step12268 : checkRange pool (compiled 12) program 12268 1 = true := by
  decide +kernel

private theorem step12269 : checkRange pool (compiled 12) program 12269 1 = true := by
  decide +kernel

private theorem step12270 : checkRange pool (compiled 12) program 12270 1 = true := by
  decide +kernel

private theorem step12271 : checkRange pool (compiled 12) program 12271 2 = true := by
  decide +kernel

private theorem step12273 : checkRange pool (compiled 12) program 12273 1 = true := by
  decide +kernel

private theorem step12274 : checkRange pool (compiled 12) program 12274 1 = true := by
  decide +kernel

private theorem step12275 : checkRange pool (compiled 12) program 12275 1 = true := by
  decide +kernel

private theorem step12276 : checkRange pool (compiled 12) program 12276 1 = true := by
  decide +kernel

private theorem step12277 : checkRange pool (compiled 12) program 12277 1 = true := by
  decide +kernel

private theorem step12278 : checkRange pool (compiled 12) program 12278 1 = true := by
  decide +kernel

private theorem step12279 : checkRange pool (compiled 12) program 12279 1 = true := by
  decide +kernel

private theorem step12280 : checkRange pool (compiled 12) program 12280 1 = true := by
  decide +kernel

private theorem step12281 : checkRange pool (compiled 12) program 12281 1 = true := by
  decide +kernel

private theorem step12282 : checkRange pool (compiled 12) program 12282 1 = true := by
  decide +kernel

private theorem step12283 : checkRange pool (compiled 12) program 12283 1 = true := by
  decide +kernel

private theorem step12284 : checkRange pool (compiled 12) program 12284 2 = true := by
  decide +kernel

private theorem step12286 : checkRange pool (compiled 12) program 12286 1 = true := by
  decide +kernel

private theorem step12287 : checkRange pool (compiled 12) program 12287 2 = true := by
  decide +kernel

private theorem step12289 : checkRange pool (compiled 12) program 12289 1 = true := by
  decide +kernel

private theorem step12290 : checkRange pool (compiled 12) program 12290 1 = true := by
  decide +kernel

private theorem step12291 : checkRange pool (compiled 12) program 12291 1 = true := by
  decide +kernel

private theorem step12292 : checkRange pool (compiled 12) program 12292 1 = true := by
  decide +kernel

private theorem step12293 : checkRange pool (compiled 12) program 12293 1 = true := by
  decide +kernel

private theorem step12294 : checkRange pool (compiled 12) program 12294 1 = true := by
  decide +kernel

private theorem step12295 : checkRange pool (compiled 12) program 12295 1 = true := by
  decide +kernel

private theorem step12296 : checkRange pool (compiled 12) program 12296 1 = true := by
  decide +kernel

private theorem step12297 : checkRange pool (compiled 12) program 12297 1 = true := by
  decide +kernel

private theorem step12298 : checkRange pool (compiled 12) program 12298 1 = true := by
  decide +kernel

private theorem step12299 : checkRange pool (compiled 12) program 12299 1 = true := by
  decide +kernel

private theorem step12300 : checkRange pool (compiled 12) program 12300 1 = true := by
  decide +kernel

theorem valid12238 (i : ℕ) (lo : 12238 ≤ i) (hi : i < 12301) :
    valid pool (compiled 12) program i = true := by
  by_cases cut12270 : i < 12270
  · by_cases cut12255 : i < 12255
    · by_cases cut12244 : i < 12244
      · by_cases cut12241 : i < 12241
        · by_cases cut12239 : i < 12239
          · exact checkRange_at step12238 (by omega) (by omega)
          · by_cases cut12240 : i < 12240
            · exact checkRange_at step12239 (by omega) (by omega)
            · exact checkRange_at step12240 (by omega) (by omega)
        · by_cases cut12242 : i < 12242
          · exact checkRange_at step12241 (by omega) (by omega)
          · by_cases cut12243 : i < 12243
            · exact checkRange_at step12242 (by omega) (by omega)
            · exact checkRange_at step12243 (by omega) (by omega)
      · by_cases cut12250 : i < 12250
        · by_cases cut12245 : i < 12245
          · exact checkRange_at step12244 (by omega) (by omega)
          · by_cases cut12249 : i < 12249
            · exact checkRange_at step12245 (by omega) (by omega)
            · exact checkRange_at step12249 (by omega) (by omega)
        · by_cases cut12252 : i < 12252
          · by_cases cut12251 : i < 12251
            · exact checkRange_at step12250 (by omega) (by omega)
            · exact checkRange_at step12251 (by omega) (by omega)
          · by_cases cut12254 : i < 12254
            · exact checkRange_at step12252 (by omega) (by omega)
            · exact checkRange_at step12254 (by omega) (by omega)
    · by_cases cut12263 : i < 12263
      · by_cases cut12259 : i < 12259
        · by_cases cut12256 : i < 12256
          · exact checkRange_at step12255 (by omega) (by omega)
          · by_cases cut12257 : i < 12257
            · exact checkRange_at step12256 (by omega) (by omega)
            · exact checkRange_at step12257 (by omega) (by omega)
        · by_cases cut12261 : i < 12261
          · by_cases cut12260 : i < 12260
            · exact checkRange_at step12259 (by omega) (by omega)
            · exact checkRange_at step12260 (by omega) (by omega)
          · by_cases cut12262 : i < 12262
            · exact checkRange_at step12261 (by omega) (by omega)
            · exact checkRange_at step12262 (by omega) (by omega)
      · by_cases cut12266 : i < 12266
        · by_cases cut12264 : i < 12264
          · exact checkRange_at step12263 (by omega) (by omega)
          · by_cases cut12265 : i < 12265
            · exact checkRange_at step12264 (by omega) (by omega)
            · exact checkRange_at step12265 (by omega) (by omega)
        · by_cases cut12268 : i < 12268
          · by_cases cut12267 : i < 12267
            · exact checkRange_at step12266 (by omega) (by omega)
            · exact checkRange_at step12267 (by omega) (by omega)
          · by_cases cut12269 : i < 12269
            · exact checkRange_at step12268 (by omega) (by omega)
            · exact checkRange_at step12269 (by omega) (by omega)
  · by_cases cut12286 : i < 12286
    · by_cases cut12278 : i < 12278
      · by_cases cut12274 : i < 12274
        · by_cases cut12271 : i < 12271
          · exact checkRange_at step12270 (by omega) (by omega)
          · by_cases cut12273 : i < 12273
            · exact checkRange_at step12271 (by omega) (by omega)
            · exact checkRange_at step12273 (by omega) (by omega)
        · by_cases cut12276 : i < 12276
          · by_cases cut12275 : i < 12275
            · exact checkRange_at step12274 (by omega) (by omega)
            · exact checkRange_at step12275 (by omega) (by omega)
          · by_cases cut12277 : i < 12277
            · exact checkRange_at step12276 (by omega) (by omega)
            · exact checkRange_at step12277 (by omega) (by omega)
      · by_cases cut12281 : i < 12281
        · by_cases cut12279 : i < 12279
          · exact checkRange_at step12278 (by omega) (by omega)
          · by_cases cut12280 : i < 12280
            · exact checkRange_at step12279 (by omega) (by omega)
            · exact checkRange_at step12280 (by omega) (by omega)
        · by_cases cut12283 : i < 12283
          · by_cases cut12282 : i < 12282
            · exact checkRange_at step12281 (by omega) (by omega)
            · exact checkRange_at step12282 (by omega) (by omega)
          · by_cases cut12284 : i < 12284
            · exact checkRange_at step12283 (by omega) (by omega)
            · exact checkRange_at step12284 (by omega) (by omega)
    · by_cases cut12294 : i < 12294
      · by_cases cut12290 : i < 12290
        · by_cases cut12287 : i < 12287
          · exact checkRange_at step12286 (by omega) (by omega)
          · by_cases cut12289 : i < 12289
            · exact checkRange_at step12287 (by omega) (by omega)
            · exact checkRange_at step12289 (by omega) (by omega)
        · by_cases cut12292 : i < 12292
          · by_cases cut12291 : i < 12291
            · exact checkRange_at step12290 (by omega) (by omega)
            · exact checkRange_at step12291 (by omega) (by omega)
          · by_cases cut12293 : i < 12293
            · exact checkRange_at step12292 (by omega) (by omega)
            · exact checkRange_at step12293 (by omega) (by omega)
      · by_cases cut12297 : i < 12297
        · by_cases cut12295 : i < 12295
          · exact checkRange_at step12294 (by omega) (by omega)
          · by_cases cut12296 : i < 12296
            · exact checkRange_at step12295 (by omega) (by omega)
            · exact checkRange_at step12296 (by omega) (by omega)
        · by_cases cut12299 : i < 12299
          · by_cases cut12298 : i < 12298
            · exact checkRange_at step12297 (by omega) (by omega)
            · exact checkRange_at step12298 (by omega) (by omega)
          · by_cases cut12300 : i < 12300
            · exact checkRange_at step12299 (by omega) (by omega)
            · exact checkRange_at step12300 (by omega) (by omega)

end FreezeTag.Disk.Boundary.Certified.N12
