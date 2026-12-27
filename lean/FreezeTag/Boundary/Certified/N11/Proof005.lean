import FreezeTag.Boundary.Certificate
import FreezeTag.Boundary.Certified.N11.Program

namespace FreezeTag.Disk.Boundary.Certified.N11
open FreezeTag.Disk.Boundary.Certificate

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

private theorem step8209 : checkRange pool (compiled 11) program 8209 1 = true := by
  decide +kernel

private theorem step8210 : checkRange pool (compiled 11) program 8210 3 = true := by
  decide +kernel

private theorem step8213 : checkRange pool (compiled 11) program 8213 1 = true := by
  decide +kernel

private theorem step8214 : checkRange pool (compiled 11) program 8214 1 = true := by
  decide +kernel

private theorem step8215 : checkRange pool (compiled 11) program 8215 1 = true := by
  decide +kernel

private theorem step8216 : checkRange pool (compiled 11) program 8216 1 = true := by
  decide +kernel

private theorem step8217 : checkRange pool (compiled 11) program 8217 1 = true := by
  decide +kernel

private theorem step8218 : checkRange pool (compiled 11) program 8218 1 = true := by
  decide +kernel

private theorem step8219 : checkRange pool (compiled 11) program 8219 1 = true := by
  decide +kernel

private theorem step8220 : checkRange pool (compiled 11) program 8220 1 = true := by
  decide +kernel

private theorem step8221 : checkRange pool (compiled 11) program 8221 1 = true := by
  decide +kernel

private theorem step8222 : checkRange pool (compiled 11) program 8222 1 = true := by
  decide +kernel

private theorem step8223 : checkRange pool (compiled 11) program 8223 1 = true := by
  decide +kernel

private theorem step8224 : checkRange pool (compiled 11) program 8224 1 = true := by
  decide +kernel

private theorem step8225 : checkRange pool (compiled 11) program 8225 3 = true := by
  decide +kernel

private theorem step8228 : checkRange pool (compiled 11) program 8228 1 = true := by
  decide +kernel

private theorem step8229 : checkRange pool (compiled 11) program 8229 1 = true := by
  decide +kernel

private theorem step8230 : checkRange pool (compiled 11) program 8230 5 = true := by
  decide +kernel

private theorem step8235 : checkRange pool (compiled 11) program 8235 1 = true := by
  decide +kernel

private theorem step8236 : checkRange pool (compiled 11) program 8236 1 = true := by
  decide +kernel

private theorem step8237 : checkRange pool (compiled 11) program 8237 1 = true := by
  decide +kernel

private theorem step8238 : checkRange pool (compiled 11) program 8238 1 = true := by
  decide +kernel

private theorem step8239 : checkRange pool (compiled 11) program 8239 1 = true := by
  decide +kernel

private theorem step8240 : checkRange pool (compiled 11) program 8240 1 = true := by
  decide +kernel

private theorem step8241 : checkRange pool (compiled 11) program 8241 2 = true := by
  decide +kernel

private theorem step8243 : checkRange pool (compiled 11) program 8243 2 = true := by
  decide +kernel

private theorem step8245 : checkRange pool (compiled 11) program 8245 1 = true := by
  decide +kernel

private theorem step8246 : checkRange pool (compiled 11) program 8246 1 = true := by
  decide +kernel

private theorem step8247 : checkRange pool (compiled 11) program 8247 2 = true := by
  decide +kernel

private theorem step8249 : checkRange pool (compiled 11) program 8249 1 = true := by
  decide +kernel

private theorem step8250 : checkRange pool (compiled 11) program 8250 1 = true := by
  decide +kernel

private theorem step8251 : checkRange pool (compiled 11) program 8251 1 = true := by
  decide +kernel

private theorem step8252 : checkRange pool (compiled 11) program 8252 1 = true := by
  decide +kernel

private theorem step8253 : checkRange pool (compiled 11) program 8253 3 = true := by
  decide +kernel

private theorem step8256 : checkRange pool (compiled 11) program 8256 1 = true := by
  decide +kernel

private theorem step8257 : checkRange pool (compiled 11) program 8257 1 = true := by
  decide +kernel

private theorem step8258 : checkRange pool (compiled 11) program 8258 1 = true := by
  decide +kernel

private theorem step8259 : checkRange pool (compiled 11) program 8259 1 = true := by
  decide +kernel

private theorem step8260 : checkRange pool (compiled 11) program 8260 6 = true := by
  decide +kernel

private theorem step8266 : checkRange pool (compiled 11) program 8266 1 = true := by
  decide +kernel

private theorem step8267 : checkRange pool (compiled 11) program 8267 1 = true := by
  decide +kernel

private theorem step8268 : checkRange pool (compiled 11) program 8268 1 = true := by
  decide +kernel

private theorem step8269 : checkRange pool (compiled 11) program 8269 1 = true := by
  decide +kernel

private theorem step8270 : checkRange pool (compiled 11) program 8270 2 = true := by
  decide +kernel

private theorem step8272 : checkRange pool (compiled 11) program 8272 1 = true := by
  decide +kernel

private theorem step8273 : checkRange pool (compiled 11) program 8273 1 = true := by
  decide +kernel

private theorem step8274 : checkRange pool (compiled 11) program 8274 1 = true := by
  decide +kernel

private theorem step8275 : checkRange pool (compiled 11) program 8275 1 = true := by
  decide +kernel

private theorem step8276 : checkRange pool (compiled 11) program 8276 1 = true := by
  decide +kernel

private theorem step8277 : checkRange pool (compiled 11) program 8277 1 = true := by
  decide +kernel

private theorem step8278 : checkRange pool (compiled 11) program 8278 1 = true := by
  decide +kernel

private theorem step8279 : checkRange pool (compiled 11) program 8279 1 = true := by
  decide +kernel

private theorem step8280 : checkRange pool (compiled 11) program 8280 8 = true := by
  decide +kernel

private theorem step8288 : checkRange pool (compiled 11) program 8288 6 = true := by
  decide +kernel

private theorem step8294 : checkRange pool (compiled 11) program 8294 2 = true := by
  decide +kernel

theorem valid8209 (i : ℕ) (lo : 8209 ≤ i) (hi : i < 8296) :
    valid pool (compiled 11) program i = true := by
  by_cases cut8246 : i < 8246
  · by_cases cut8224 : i < 8224
    · by_cases cut8217 : i < 8217
      · by_cases cut8214 : i < 8214
        · by_cases cut8210 : i < 8210
          · exact checkRange_at step8209 (by omega) (by omega)
          · by_cases cut8213 : i < 8213
            · exact checkRange_at step8210 (by omega) (by omega)
            · exact checkRange_at step8213 (by omega) (by omega)
        · by_cases cut8215 : i < 8215
          · exact checkRange_at step8214 (by omega) (by omega)
          · by_cases cut8216 : i < 8216
            · exact checkRange_at step8215 (by omega) (by omega)
            · exact checkRange_at step8216 (by omega) (by omega)
      · by_cases cut8220 : i < 8220
        · by_cases cut8218 : i < 8218
          · exact checkRange_at step8217 (by omega) (by omega)
          · by_cases cut8219 : i < 8219
            · exact checkRange_at step8218 (by omega) (by omega)
            · exact checkRange_at step8219 (by omega) (by omega)
        · by_cases cut8222 : i < 8222
          · by_cases cut8221 : i < 8221
            · exact checkRange_at step8220 (by omega) (by omega)
            · exact checkRange_at step8221 (by omega) (by omega)
          · by_cases cut8223 : i < 8223
            · exact checkRange_at step8222 (by omega) (by omega)
            · exact checkRange_at step8223 (by omega) (by omega)
    · by_cases cut8237 : i < 8237
      · by_cases cut8229 : i < 8229
        · by_cases cut8225 : i < 8225
          · exact checkRange_at step8224 (by omega) (by omega)
          · by_cases cut8228 : i < 8228
            · exact checkRange_at step8225 (by omega) (by omega)
            · exact checkRange_at step8228 (by omega) (by omega)
        · by_cases cut8235 : i < 8235
          · by_cases cut8230 : i < 8230
            · exact checkRange_at step8229 (by omega) (by omega)
            · exact checkRange_at step8230 (by omega) (by omega)
          · by_cases cut8236 : i < 8236
            · exact checkRange_at step8235 (by omega) (by omega)
            · exact checkRange_at step8236 (by omega) (by omega)
      · by_cases cut8240 : i < 8240
        · by_cases cut8238 : i < 8238
          · exact checkRange_at step8237 (by omega) (by omega)
          · by_cases cut8239 : i < 8239
            · exact checkRange_at step8238 (by omega) (by omega)
            · exact checkRange_at step8239 (by omega) (by omega)
        · by_cases cut8243 : i < 8243
          · by_cases cut8241 : i < 8241
            · exact checkRange_at step8240 (by omega) (by omega)
            · exact checkRange_at step8241 (by omega) (by omega)
          · by_cases cut8245 : i < 8245
            · exact checkRange_at step8243 (by omega) (by omega)
            · exact checkRange_at step8245 (by omega) (by omega)
  · by_cases cut8268 : i < 8268
    · by_cases cut8256 : i < 8256
      · by_cases cut8250 : i < 8250
        · by_cases cut8247 : i < 8247
          · exact checkRange_at step8246 (by omega) (by omega)
          · by_cases cut8249 : i < 8249
            · exact checkRange_at step8247 (by omega) (by omega)
            · exact checkRange_at step8249 (by omega) (by omega)
        · by_cases cut8252 : i < 8252
          · by_cases cut8251 : i < 8251
            · exact checkRange_at step8250 (by omega) (by omega)
            · exact checkRange_at step8251 (by omega) (by omega)
          · by_cases cut8253 : i < 8253
            · exact checkRange_at step8252 (by omega) (by omega)
            · exact checkRange_at step8253 (by omega) (by omega)
      · by_cases cut8259 : i < 8259
        · by_cases cut8257 : i < 8257
          · exact checkRange_at step8256 (by omega) (by omega)
          · by_cases cut8258 : i < 8258
            · exact checkRange_at step8257 (by omega) (by omega)
            · exact checkRange_at step8258 (by omega) (by omega)
        · by_cases cut8266 : i < 8266
          · by_cases cut8260 : i < 8260
            · exact checkRange_at step8259 (by omega) (by omega)
            · exact checkRange_at step8260 (by omega) (by omega)
          · by_cases cut8267 : i < 8267
            · exact checkRange_at step8266 (by omega) (by omega)
            · exact checkRange_at step8267 (by omega) (by omega)
    · by_cases cut8276 : i < 8276
      · by_cases cut8272 : i < 8272
        · by_cases cut8269 : i < 8269
          · exact checkRange_at step8268 (by omega) (by omega)
          · by_cases cut8270 : i < 8270
            · exact checkRange_at step8269 (by omega) (by omega)
            · exact checkRange_at step8270 (by omega) (by omega)
        · by_cases cut8274 : i < 8274
          · by_cases cut8273 : i < 8273
            · exact checkRange_at step8272 (by omega) (by omega)
            · exact checkRange_at step8273 (by omega) (by omega)
          · by_cases cut8275 : i < 8275
            · exact checkRange_at step8274 (by omega) (by omega)
            · exact checkRange_at step8275 (by omega) (by omega)
      · by_cases cut8279 : i < 8279
        · by_cases cut8277 : i < 8277
          · exact checkRange_at step8276 (by omega) (by omega)
          · by_cases cut8278 : i < 8278
            · exact checkRange_at step8277 (by omega) (by omega)
            · exact checkRange_at step8278 (by omega) (by omega)
        · by_cases cut8288 : i < 8288
          · by_cases cut8280 : i < 8280
            · exact checkRange_at step8279 (by omega) (by omega)
            · exact checkRange_at step8280 (by omega) (by omega)
          · by_cases cut8294 : i < 8294
            · exact checkRange_at step8288 (by omega) (by omega)
            · exact checkRange_at step8294 (by omega) (by omega)

end FreezeTag.Disk.Boundary.Certified.N11
