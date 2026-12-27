import FreezeTag.Boundary.RelayModel
import FreezeTag.Boundary.Certified.N15.Program

namespace FreezeTag.Disk.Boundary.Certified.N15
open FreezeTag.Disk.Boundary.Certificate

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

private theorem step23820 : checkRange pool (compiledRelays 15) program 23820 48 = true := by
  decide +kernel

private theorem step23868 : checkRange pool (compiledRelays 15) program 23868 48 = true := by
  decide +kernel

private theorem step23916 : checkRange pool (compiledRelays 15) program 23916 48 = true := by
  decide +kernel

private theorem step23964 : checkRange pool (compiledRelays 15) program 23964 48 = true := by
  decide +kernel

private theorem step24012 : checkRange pool (compiledRelays 15) program 24012 48 = true := by
  decide +kernel

private theorem step24060 : checkRange pool (compiledRelays 15) program 24060 18 = true := by
  decide +kernel

private theorem step24078 : checkRange pool (compiledRelays 15) program 24078 3 = true := by
  decide +kernel

private theorem step24081 : checkRange pool (compiledRelays 15) program 24081 30 = true := by
  decide +kernel

private theorem step24111 : checkRange pool (compiledRelays 15) program 24111 30 = true := by
  decide +kernel

private theorem step24141 : checkRange pool (compiledRelays 15) program 24141 3 = true := by
  decide +kernel

private theorem step24144 : checkRange pool (compiledRelays 15) program 24144 10 = true := by
  decide +kernel

private theorem step24154 : checkRange pool (compiledRelays 15) program 24154 1 = true := by
  decide +kernel

private theorem step24155 : checkRange pool (compiledRelays 15) program 24155 2 = true := by
  decide +kernel

private theorem step24157 : checkRange pool (compiledRelays 15) program 24157 4 = true := by
  decide +kernel

private theorem step24161 : checkRange pool (compiledRelays 15) program 24161 1 = true := by
  decide +kernel

private theorem step24162 : checkRange pool (compiledRelays 15) program 24162 1 = true := by
  decide +kernel

private theorem step24163 : checkRange pool (compiledRelays 15) program 24163 2 = true := by
  decide +kernel

private theorem step24165 : checkRange pool (compiledRelays 15) program 24165 3 = true := by
  decide +kernel

private theorem step24168 : checkRange pool (compiledRelays 15) program 24168 26 = true := by
  decide +kernel

private theorem step24194 : checkRange pool (compiledRelays 15) program 24194 4 = true := by
  decide +kernel

private theorem step24198 : checkRange pool (compiledRelays 15) program 24198 48 = true := by
  decide +kernel

private theorem step24246 : checkRange pool (compiledRelays 15) program 24246 48 = true := by
  decide +kernel

private theorem step24294 : checkRange pool (compiledRelays 15) program 24294 15 = true := by
  decide +kernel

private theorem step24309 : checkRange pool (compiledRelays 15) program 24309 1 = true := by
  decide +kernel

private theorem step24310 : checkRange pool (compiledRelays 15) program 24310 2 = true := by
  decide +kernel

private theorem step24312 : checkRange pool (compiledRelays 15) program 24312 1 = true := by
  decide +kernel

private theorem step24313 : checkRange pool (compiledRelays 15) program 24313 1 = true := by
  decide +kernel

private theorem step24314 : checkRange pool (compiledRelays 15) program 24314 1 = true := by
  decide +kernel

private theorem step24315 : checkRange pool (compiledRelays 15) program 24315 1 = true := by
  decide +kernel

private theorem step24316 : checkRange pool (compiledRelays 15) program 24316 1 = true := by
  decide +kernel

private theorem step24317 : checkRange pool (compiledRelays 15) program 24317 1 = true := by
  decide +kernel

private theorem step24318 : checkRange pool (compiledRelays 15) program 24318 1 = true := by
  decide +kernel

private theorem step24319 : checkRange pool (compiledRelays 15) program 24319 1 = true := by
  decide +kernel

private theorem step24320 : checkRange pool (compiledRelays 15) program 24320 1 = true := by
  decide +kernel

private theorem step24321 : checkRange pool (compiledRelays 15) program 24321 2 = true := by
  decide +kernel

private theorem step24323 : checkRange pool (compiledRelays 15) program 24323 2 = true := by
  decide +kernel

private theorem step24325 : checkRange pool (compiledRelays 15) program 24325 2 = true := by
  decide +kernel

private theorem step24327 : checkRange pool (compiledRelays 15) program 24327 38 = true := by
  decide +kernel

private theorem step24365 : checkRange pool (compiledRelays 15) program 24365 5 = true := by
  decide +kernel

private theorem step24370 : checkRange pool (compiledRelays 15) program 24370 2 = true := by
  decide +kernel

private theorem step24372 : checkRange pool (compiledRelays 15) program 24372 3 = true := by
  decide +kernel

private theorem step24375 : checkRange pool (compiledRelays 15) program 24375 48 = true := by
  decide +kernel

private theorem step24423 : checkRange pool (compiledRelays 15) program 24423 48 = true := by
  decide +kernel

private theorem step24471 : checkRange pool (compiledRelays 15) program 24471 48 = true := by
  decide +kernel

private theorem step24519 : checkRange pool (compiledRelays 15) program 24519 48 = true := by
  decide +kernel

private theorem step24567 : checkRange pool (compiledRelays 15) program 24567 48 = true := by
  decide +kernel

private theorem step24615 : checkRange pool (compiledRelays 15) program 24615 48 = true := by
  decide +kernel

private theorem step24663 : checkRange pool (compiledRelays 15) program 24663 48 = true := by
  decide +kernel

private theorem step24711 : checkRange pool (compiledRelays 15) program 24711 48 = true := by
  decide +kernel

private theorem step24759 : checkRange pool (compiledRelays 15) program 24759 48 = true := by
  decide +kernel

private theorem step24807 : checkRange pool (compiledRelays 15) program 24807 44 = true := by
  decide +kernel

private theorem step24851 : checkRange pool (compiledRelays 15) program 24851 48 = true := by
  decide +kernel

private theorem step24899 : checkRange pool (compiledRelays 15) program 24899 48 = true := by
  decide +kernel

private theorem step24947 : checkRange pool (compiledRelays 15) program 24947 3 = true := by
  decide +kernel

private theorem step24950 : checkRange pool (compiledRelays 15) program 24950 6 = true := by
  decide +kernel

theorem valid23820 (i : ℕ) (lo : 23820 ≤ i) (hi : i < 24956) :
    valid pool (compiledRelays 15) program i = true := by
  by_cases cut24314 : i < 24314
  · by_cases cut24157 : i < 24157
    · by_cases cut24078 : i < 24078
      · by_cases cut23964 : i < 23964
        · by_cases cut23868 : i < 23868
          · exact checkRange_at step23820 (by omega) (by omega)
          · by_cases cut23916 : i < 23916
            · exact checkRange_at step23868 (by omega) (by omega)
            · exact checkRange_at step23916 (by omega) (by omega)
        · by_cases cut24012 : i < 24012
          · exact checkRange_at step23964 (by omega) (by omega)
          · by_cases cut24060 : i < 24060
            · exact checkRange_at step24012 (by omega) (by omega)
            · exact checkRange_at step24060 (by omega) (by omega)
      · by_cases cut24141 : i < 24141
        · by_cases cut24081 : i < 24081
          · exact checkRange_at step24078 (by omega) (by omega)
          · by_cases cut24111 : i < 24111
            · exact checkRange_at step24081 (by omega) (by omega)
            · exact checkRange_at step24111 (by omega) (by omega)
        · by_cases cut24154 : i < 24154
          · by_cases cut24144 : i < 24144
            · exact checkRange_at step24141 (by omega) (by omega)
            · exact checkRange_at step24144 (by omega) (by omega)
          · by_cases cut24155 : i < 24155
            · exact checkRange_at step24154 (by omega) (by omega)
            · exact checkRange_at step24155 (by omega) (by omega)
    · by_cases cut24198 : i < 24198
      · by_cases cut24163 : i < 24163
        · by_cases cut24161 : i < 24161
          · exact checkRange_at step24157 (by omega) (by omega)
          · by_cases cut24162 : i < 24162
            · exact checkRange_at step24161 (by omega) (by omega)
            · exact checkRange_at step24162 (by omega) (by omega)
        · by_cases cut24168 : i < 24168
          · by_cases cut24165 : i < 24165
            · exact checkRange_at step24163 (by omega) (by omega)
            · exact checkRange_at step24165 (by omega) (by omega)
          · by_cases cut24194 : i < 24194
            · exact checkRange_at step24168 (by omega) (by omega)
            · exact checkRange_at step24194 (by omega) (by omega)
      · by_cases cut24309 : i < 24309
        · by_cases cut24246 : i < 24246
          · exact checkRange_at step24198 (by omega) (by omega)
          · by_cases cut24294 : i < 24294
            · exact checkRange_at step24246 (by omega) (by omega)
            · exact checkRange_at step24294 (by omega) (by omega)
        · by_cases cut24312 : i < 24312
          · by_cases cut24310 : i < 24310
            · exact checkRange_at step24309 (by omega) (by omega)
            · exact checkRange_at step24310 (by omega) (by omega)
          · by_cases cut24313 : i < 24313
            · exact checkRange_at step24312 (by omega) (by omega)
            · exact checkRange_at step24313 (by omega) (by omega)
  · by_cases cut24375 : i < 24375
    · by_cases cut24321 : i < 24321
      · by_cases cut24317 : i < 24317
        · by_cases cut24315 : i < 24315
          · exact checkRange_at step24314 (by omega) (by omega)
          · by_cases cut24316 : i < 24316
            · exact checkRange_at step24315 (by omega) (by omega)
            · exact checkRange_at step24316 (by omega) (by omega)
        · by_cases cut24319 : i < 24319
          · by_cases cut24318 : i < 24318
            · exact checkRange_at step24317 (by omega) (by omega)
            · exact checkRange_at step24318 (by omega) (by omega)
          · by_cases cut24320 : i < 24320
            · exact checkRange_at step24319 (by omega) (by omega)
            · exact checkRange_at step24320 (by omega) (by omega)
      · by_cases cut24327 : i < 24327
        · by_cases cut24323 : i < 24323
          · exact checkRange_at step24321 (by omega) (by omega)
          · by_cases cut24325 : i < 24325
            · exact checkRange_at step24323 (by omega) (by omega)
            · exact checkRange_at step24325 (by omega) (by omega)
        · by_cases cut24370 : i < 24370
          · by_cases cut24365 : i < 24365
            · exact checkRange_at step24327 (by omega) (by omega)
            · exact checkRange_at step24365 (by omega) (by omega)
          · by_cases cut24372 : i < 24372
            · exact checkRange_at step24370 (by omega) (by omega)
            · exact checkRange_at step24372 (by omega) (by omega)
    · by_cases cut24711 : i < 24711
      · by_cases cut24519 : i < 24519
        · by_cases cut24423 : i < 24423
          · exact checkRange_at step24375 (by omega) (by omega)
          · by_cases cut24471 : i < 24471
            · exact checkRange_at step24423 (by omega) (by omega)
            · exact checkRange_at step24471 (by omega) (by omega)
        · by_cases cut24615 : i < 24615
          · by_cases cut24567 : i < 24567
            · exact checkRange_at step24519 (by omega) (by omega)
            · exact checkRange_at step24567 (by omega) (by omega)
          · by_cases cut24663 : i < 24663
            · exact checkRange_at step24615 (by omega) (by omega)
            · exact checkRange_at step24663 (by omega) (by omega)
      · by_cases cut24851 : i < 24851
        · by_cases cut24759 : i < 24759
          · exact checkRange_at step24711 (by omega) (by omega)
          · by_cases cut24807 : i < 24807
            · exact checkRange_at step24759 (by omega) (by omega)
            · exact checkRange_at step24807 (by omega) (by omega)
        · by_cases cut24947 : i < 24947
          · by_cases cut24899 : i < 24899
            · exact checkRange_at step24851 (by omega) (by omega)
            · exact checkRange_at step24899 (by omega) (by omega)
          · by_cases cut24950 : i < 24950
            · exact checkRange_at step24947 (by omega) (by omega)
            · exact checkRange_at step24950 (by omega) (by omega)

end FreezeTag.Disk.Boundary.Certified.N15
