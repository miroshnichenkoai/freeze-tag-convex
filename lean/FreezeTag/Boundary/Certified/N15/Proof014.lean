import FreezeTag.Boundary.RelayModel
import FreezeTag.Boundary.Certified.N15.Program

namespace FreezeTag.Disk.Boundary.Certified.N15
open FreezeTag.Disk.Boundary.Certificate

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

private theorem step21870 : checkRange pool (compiledRelays 15) program 21870 4 = true := by
  decide +kernel

private theorem step21874 : checkRange pool (compiledRelays 15) program 21874 3 = true := by
  decide +kernel

private theorem step21877 : checkRange pool (compiledRelays 15) program 21877 8 = true := by
  decide +kernel

private theorem step21885 : checkRange pool (compiledRelays 15) program 21885 16 = true := by
  decide +kernel

private theorem step21901 : checkRange pool (compiledRelays 15) program 21901 1 = true := by
  decide +kernel

private theorem step21902 : checkRange pool (compiledRelays 15) program 21902 2 = true := by
  decide +kernel

private theorem step21904 : checkRange pool (compiledRelays 15) program 21904 3 = true := by
  decide +kernel

private theorem step21907 : checkRange pool (compiledRelays 15) program 21907 16 = true := by
  decide +kernel

private theorem step21923 : checkRange pool (compiledRelays 15) program 21923 8 = true := by
  decide +kernel

private theorem step21931 : checkRange pool (compiledRelays 15) program 21931 1 = true := by
  decide +kernel

private theorem step21932 : checkRange pool (compiledRelays 15) program 21932 2 = true := by
  decide +kernel

private theorem step21934 : checkRange pool (compiledRelays 15) program 21934 3 = true := by
  decide +kernel

private theorem step21937 : checkRange pool (compiledRelays 15) program 21937 14 = true := by
  decide +kernel

private theorem step21951 : checkRange pool (compiledRelays 15) program 21951 3 = true := by
  decide +kernel

private theorem step21954 : checkRange pool (compiledRelays 15) program 21954 15 = true := by
  decide +kernel

private theorem step21969 : checkRange pool (compiledRelays 15) program 21969 2 = true := by
  decide +kernel

private theorem step21971 : checkRange pool (compiledRelays 15) program 21971 2 = true := by
  decide +kernel

private theorem step21973 : checkRange pool (compiledRelays 15) program 21973 3 = true := by
  decide +kernel

private theorem step21976 : checkRange pool (compiledRelays 15) program 21976 48 = true := by
  decide +kernel

private theorem step22024 : checkRange pool (compiledRelays 15) program 22024 48 = true := by
  decide +kernel

private theorem step22072 : checkRange pool (compiledRelays 15) program 22072 48 = true := by
  decide +kernel

private theorem step22120 : checkRange pool (compiledRelays 15) program 22120 48 = true := by
  decide +kernel

private theorem step22168 : checkRange pool (compiledRelays 15) program 22168 8 = true := by
  decide +kernel

private theorem step22176 : checkRange pool (compiledRelays 15) program 22176 9 = true := by
  decide +kernel

private theorem step22185 : checkRange pool (compiledRelays 15) program 22185 25 = true := by
  decide +kernel

private theorem step22210 : checkRange pool (compiledRelays 15) program 22210 1 = true := by
  decide +kernel

private theorem step22211 : checkRange pool (compiledRelays 15) program 22211 2 = true := by
  decide +kernel

private theorem step22213 : checkRange pool (compiledRelays 15) program 22213 3 = true := by
  decide +kernel

private theorem step22216 : checkRange pool (compiledRelays 15) program 22216 4 = true := by
  decide +kernel

private theorem step22220 : checkRange pool (compiledRelays 15) program 22220 1 = true := by
  decide +kernel

private theorem step22221 : checkRange pool (compiledRelays 15) program 22221 1 = true := by
  decide +kernel

private theorem step22222 : checkRange pool (compiledRelays 15) program 22222 2 = true := by
  decide +kernel

private theorem step22224 : checkRange pool (compiledRelays 15) program 22224 3 = true := by
  decide +kernel

private theorem step22227 : checkRange pool (compiledRelays 15) program 22227 29 = true := by
  decide +kernel

private theorem step22256 : checkRange pool (compiledRelays 15) program 22256 33 = true := by
  decide +kernel

private theorem step22289 : checkRange pool (compiledRelays 15) program 22289 1 = true := by
  decide +kernel

private theorem step22290 : checkRange pool (compiledRelays 15) program 22290 1 = true := by
  decide +kernel

private theorem step22291 : checkRange pool (compiledRelays 15) program 22291 1 = true := by
  decide +kernel

private theorem step22292 : checkRange pool (compiledRelays 15) program 22292 1 = true := by
  decide +kernel

private theorem step22293 : checkRange pool (compiledRelays 15) program 22293 2 = true := by
  decide +kernel

private theorem step22295 : checkRange pool (compiledRelays 15) program 22295 2 = true := by
  decide +kernel

private theorem step22297 : checkRange pool (compiledRelays 15) program 22297 2 = true := by
  decide +kernel

private theorem step22299 : checkRange pool (compiledRelays 15) program 22299 4 = true := by
  decide +kernel

private theorem step22303 : checkRange pool (compiledRelays 15) program 22303 11 = true := by
  decide +kernel

private theorem step22314 : checkRange pool (compiledRelays 15) program 22314 11 = true := by
  decide +kernel

private theorem step22325 : checkRange pool (compiledRelays 15) program 22325 6 = true := by
  decide +kernel

private theorem step22331 : checkRange pool (compiledRelays 15) program 22331 3 = true := by
  decide +kernel

private theorem step22334 : checkRange pool (compiledRelays 15) program 22334 48 = true := by
  decide +kernel

private theorem step22382 : checkRange pool (compiledRelays 15) program 22382 17 = true := by
  decide +kernel

private theorem step22399 : checkRange pool (compiledRelays 15) program 22399 1 = true := by
  decide +kernel

private theorem step22400 : checkRange pool (compiledRelays 15) program 22400 1 = true := by
  decide +kernel

private theorem step22401 : checkRange pool (compiledRelays 15) program 22401 1 = true := by
  decide +kernel

private theorem step22402 : checkRange pool (compiledRelays 15) program 22402 2 = true := by
  decide +kernel

private theorem step22404 : checkRange pool (compiledRelays 15) program 22404 2 = true := by
  decide +kernel

private theorem step22406 : checkRange pool (compiledRelays 15) program 22406 3 = true := by
  decide +kernel

theorem valid21870 (i : ℕ) (lo : 21870 ≤ i) (hi : i < 22409) :
    valid pool (compiledRelays 15) program i = true := by
  by_cases cut22213 : i < 22213
  · by_cases cut21951 : i < 21951
    · by_cases cut21904 : i < 21904
      · by_cases cut21885 : i < 21885
        · by_cases cut21874 : i < 21874
          · exact checkRange_at step21870 (by omega) (by omega)
          · by_cases cut21877 : i < 21877
            · exact checkRange_at step21874 (by omega) (by omega)
            · exact checkRange_at step21877 (by omega) (by omega)
        · by_cases cut21901 : i < 21901
          · exact checkRange_at step21885 (by omega) (by omega)
          · by_cases cut21902 : i < 21902
            · exact checkRange_at step21901 (by omega) (by omega)
            · exact checkRange_at step21902 (by omega) (by omega)
      · by_cases cut21931 : i < 21931
        · by_cases cut21907 : i < 21907
          · exact checkRange_at step21904 (by omega) (by omega)
          · by_cases cut21923 : i < 21923
            · exact checkRange_at step21907 (by omega) (by omega)
            · exact checkRange_at step21923 (by omega) (by omega)
        · by_cases cut21934 : i < 21934
          · by_cases cut21932 : i < 21932
            · exact checkRange_at step21931 (by omega) (by omega)
            · exact checkRange_at step21932 (by omega) (by omega)
          · by_cases cut21937 : i < 21937
            · exact checkRange_at step21934 (by omega) (by omega)
            · exact checkRange_at step21937 (by omega) (by omega)
    · by_cases cut22072 : i < 22072
      · by_cases cut21971 : i < 21971
        · by_cases cut21954 : i < 21954
          · exact checkRange_at step21951 (by omega) (by omega)
          · by_cases cut21969 : i < 21969
            · exact checkRange_at step21954 (by omega) (by omega)
            · exact checkRange_at step21969 (by omega) (by omega)
        · by_cases cut21976 : i < 21976
          · by_cases cut21973 : i < 21973
            · exact checkRange_at step21971 (by omega) (by omega)
            · exact checkRange_at step21973 (by omega) (by omega)
          · by_cases cut22024 : i < 22024
            · exact checkRange_at step21976 (by omega) (by omega)
            · exact checkRange_at step22024 (by omega) (by omega)
      · by_cases cut22176 : i < 22176
        · by_cases cut22120 : i < 22120
          · exact checkRange_at step22072 (by omega) (by omega)
          · by_cases cut22168 : i < 22168
            · exact checkRange_at step22120 (by omega) (by omega)
            · exact checkRange_at step22168 (by omega) (by omega)
        · by_cases cut22210 : i < 22210
          · by_cases cut22185 : i < 22185
            · exact checkRange_at step22176 (by omega) (by omega)
            · exact checkRange_at step22185 (by omega) (by omega)
          · by_cases cut22211 : i < 22211
            · exact checkRange_at step22210 (by omega) (by omega)
            · exact checkRange_at step22211 (by omega) (by omega)
  · by_cases cut22297 : i < 22297
    · by_cases cut22256 : i < 22256
      · by_cases cut22221 : i < 22221
        · by_cases cut22216 : i < 22216
          · exact checkRange_at step22213 (by omega) (by omega)
          · by_cases cut22220 : i < 22220
            · exact checkRange_at step22216 (by omega) (by omega)
            · exact checkRange_at step22220 (by omega) (by omega)
        · by_cases cut22224 : i < 22224
          · by_cases cut22222 : i < 22222
            · exact checkRange_at step22221 (by omega) (by omega)
            · exact checkRange_at step22222 (by omega) (by omega)
          · by_cases cut22227 : i < 22227
            · exact checkRange_at step22224 (by omega) (by omega)
            · exact checkRange_at step22227 (by omega) (by omega)
      · by_cases cut22291 : i < 22291
        · by_cases cut22289 : i < 22289
          · exact checkRange_at step22256 (by omega) (by omega)
          · by_cases cut22290 : i < 22290
            · exact checkRange_at step22289 (by omega) (by omega)
            · exact checkRange_at step22290 (by omega) (by omega)
        · by_cases cut22293 : i < 22293
          · by_cases cut22292 : i < 22292
            · exact checkRange_at step22291 (by omega) (by omega)
            · exact checkRange_at step22292 (by omega) (by omega)
          · by_cases cut22295 : i < 22295
            · exact checkRange_at step22293 (by omega) (by omega)
            · exact checkRange_at step22295 (by omega) (by omega)
    · by_cases cut22382 : i < 22382
      · by_cases cut22314 : i < 22314
        · by_cases cut22299 : i < 22299
          · exact checkRange_at step22297 (by omega) (by omega)
          · by_cases cut22303 : i < 22303
            · exact checkRange_at step22299 (by omega) (by omega)
            · exact checkRange_at step22303 (by omega) (by omega)
        · by_cases cut22331 : i < 22331
          · by_cases cut22325 : i < 22325
            · exact checkRange_at step22314 (by omega) (by omega)
            · exact checkRange_at step22325 (by omega) (by omega)
          · by_cases cut22334 : i < 22334
            · exact checkRange_at step22331 (by omega) (by omega)
            · exact checkRange_at step22334 (by omega) (by omega)
      · by_cases cut22401 : i < 22401
        · by_cases cut22399 : i < 22399
          · exact checkRange_at step22382 (by omega) (by omega)
          · by_cases cut22400 : i < 22400
            · exact checkRange_at step22399 (by omega) (by omega)
            · exact checkRange_at step22400 (by omega) (by omega)
        · by_cases cut22404 : i < 22404
          · by_cases cut22402 : i < 22402
            · exact checkRange_at step22401 (by omega) (by omega)
            · exact checkRange_at step22402 (by omega) (by omega)
          · by_cases cut22406 : i < 22406
            · exact checkRange_at step22404 (by omega) (by omega)
            · exact checkRange_at step22406 (by omega) (by omega)

end FreezeTag.Disk.Boundary.Certified.N15
