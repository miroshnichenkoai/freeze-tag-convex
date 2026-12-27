import FreezeTag.Boundary.RelayModel
import FreezeTag.Boundary.Certified.N15.Program

namespace FreezeTag.Disk.Boundary.Certified.N15
open FreezeTag.Disk.Boundary.Certificate

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

private theorem step40053 : checkRange pool (compiledRelays 15) program 40053 1 = true := by
  decide +kernel

private theorem step40054 : checkRange pool (compiledRelays 15) program 40054 1 = true := by
  decide +kernel

private theorem step40055 : checkRange pool (compiledRelays 15) program 40055 2 = true := by
  decide +kernel

private theorem step40057 : checkRange pool (compiledRelays 15) program 40057 2 = true := by
  decide +kernel

private theorem step40059 : checkRange pool (compiledRelays 15) program 40059 2 = true := by
  decide +kernel

private theorem step40061 : checkRange pool (compiledRelays 15) program 40061 3 = true := by
  decide +kernel

private theorem step40064 : checkRange pool (compiledRelays 15) program 40064 5 = true := by
  decide +kernel

private theorem step40069 : checkRange pool (compiledRelays 15) program 40069 1 = true := by
  decide +kernel

private theorem step40070 : checkRange pool (compiledRelays 15) program 40070 1 = true := by
  decide +kernel

private theorem step40071 : checkRange pool (compiledRelays 15) program 40071 1 = true := by
  decide +kernel

private theorem step40072 : checkRange pool (compiledRelays 15) program 40072 1 = true := by
  decide +kernel

private theorem step40073 : checkRange pool (compiledRelays 15) program 40073 1 = true := by
  decide +kernel

private theorem step40074 : checkRange pool (compiledRelays 15) program 40074 2 = true := by
  decide +kernel

private theorem step40076 : checkRange pool (compiledRelays 15) program 40076 2 = true := by
  decide +kernel

private theorem step40078 : checkRange pool (compiledRelays 15) program 40078 3 = true := by
  decide +kernel

private theorem step40081 : checkRange pool (compiledRelays 15) program 40081 6 = true := by
  decide +kernel

private theorem step40087 : checkRange pool (compiledRelays 15) program 40087 5 = true := by
  decide +kernel

private theorem step40092 : checkRange pool (compiledRelays 15) program 40092 3 = true := by
  decide +kernel

private theorem step40095 : checkRange pool (compiledRelays 15) program 40095 7 = true := by
  decide +kernel

private theorem step40102 : checkRange pool (compiledRelays 15) program 40102 1 = true := by
  decide +kernel

private theorem step40103 : checkRange pool (compiledRelays 15) program 40103 1 = true := by
  decide +kernel

private theorem step40104 : checkRange pool (compiledRelays 15) program 40104 1 = true := by
  decide +kernel

private theorem step40105 : checkRange pool (compiledRelays 15) program 40105 1 = true := by
  decide +kernel

private theorem step40106 : checkRange pool (compiledRelays 15) program 40106 1 = true := by
  decide +kernel

private theorem step40107 : checkRange pool (compiledRelays 15) program 40107 1 = true := by
  decide +kernel

private theorem step40108 : checkRange pool (compiledRelays 15) program 40108 1 = true := by
  decide +kernel

private theorem step40109 : checkRange pool (compiledRelays 15) program 40109 1 = true := by
  decide +kernel

private theorem step40110 : checkRange pool (compiledRelays 15) program 40110 1 = true := by
  decide +kernel

private theorem step40111 : checkRange pool (compiledRelays 15) program 40111 1 = true := by
  decide +kernel

private theorem step40112 : checkRange pool (compiledRelays 15) program 40112 1 = true := by
  decide +kernel

private theorem step40113 : checkRange pool (compiledRelays 15) program 40113 2 = true := by
  decide +kernel

private theorem step40115 : checkRange pool (compiledRelays 15) program 40115 2 = true := by
  decide +kernel

private theorem step40117 : checkRange pool (compiledRelays 15) program 40117 3 = true := by
  decide +kernel

private theorem step40120 : checkRange pool (compiledRelays 15) program 40120 7 = true := by
  decide +kernel

private theorem step40127 : checkRange pool (compiledRelays 15) program 40127 48 = true := by
  decide +kernel

private theorem step40175 : checkRange pool (compiledRelays 15) program 40175 48 = true := by
  decide +kernel

private theorem step40223 : checkRange pool (compiledRelays 15) program 40223 48 = true := by
  decide +kernel

private theorem step40271 : checkRange pool (compiledRelays 15) program 40271 30 = true := by
  decide +kernel

private theorem step40301 : checkRange pool (compiledRelays 15) program 40301 3 = true := by
  decide +kernel

private theorem step40304 : checkRange pool (compiledRelays 15) program 40304 10 = true := by
  decide +kernel

private theorem step40314 : checkRange pool (compiledRelays 15) program 40314 1 = true := by
  decide +kernel

private theorem step40315 : checkRange pool (compiledRelays 15) program 40315 1 = true := by
  decide +kernel

private theorem step40316 : checkRange pool (compiledRelays 15) program 40316 1 = true := by
  decide +kernel

private theorem step40317 : checkRange pool (compiledRelays 15) program 40317 1 = true := by
  decide +kernel

private theorem step40318 : checkRange pool (compiledRelays 15) program 40318 1 = true := by
  decide +kernel

private theorem step40319 : checkRange pool (compiledRelays 15) program 40319 1 = true := by
  decide +kernel

private theorem step40320 : checkRange pool (compiledRelays 15) program 40320 2 = true := by
  decide +kernel

private theorem step40322 : checkRange pool (compiledRelays 15) program 40322 2 = true := by
  decide +kernel

private theorem step40324 : checkRange pool (compiledRelays 15) program 40324 2 = true := by
  decide +kernel

private theorem step40326 : checkRange pool (compiledRelays 15) program 40326 3 = true := by
  decide +kernel

private theorem step40329 : checkRange pool (compiledRelays 15) program 40329 4 = true := by
  decide +kernel

theorem valid40053 (i : ℕ) (lo : 40053 ≤ i) (hi : i < 40333) :
    valid pool (compiledRelays 15) program i = true := by
  by_cases cut40108 : i < 40108
  · by_cases cut40074 : i < 40074
    · by_cases cut40064 : i < 40064
      · by_cases cut40057 : i < 40057
        · by_cases cut40054 : i < 40054
          · exact checkRange_at step40053 (by omega) (by omega)
          · by_cases cut40055 : i < 40055
            · exact checkRange_at step40054 (by omega) (by omega)
            · exact checkRange_at step40055 (by omega) (by omega)
        · by_cases cut40059 : i < 40059
          · exact checkRange_at step40057 (by omega) (by omega)
          · by_cases cut40061 : i < 40061
            · exact checkRange_at step40059 (by omega) (by omega)
            · exact checkRange_at step40061 (by omega) (by omega)
      · by_cases cut40071 : i < 40071
        · by_cases cut40069 : i < 40069
          · exact checkRange_at step40064 (by omega) (by omega)
          · by_cases cut40070 : i < 40070
            · exact checkRange_at step40069 (by omega) (by omega)
            · exact checkRange_at step40070 (by omega) (by omega)
        · by_cases cut40072 : i < 40072
          · exact checkRange_at step40071 (by omega) (by omega)
          · by_cases cut40073 : i < 40073
            · exact checkRange_at step40072 (by omega) (by omega)
            · exact checkRange_at step40073 (by omega) (by omega)
    · by_cases cut40095 : i < 40095
      · by_cases cut40081 : i < 40081
        · by_cases cut40076 : i < 40076
          · exact checkRange_at step40074 (by omega) (by omega)
          · by_cases cut40078 : i < 40078
            · exact checkRange_at step40076 (by omega) (by omega)
            · exact checkRange_at step40078 (by omega) (by omega)
        · by_cases cut40087 : i < 40087
          · exact checkRange_at step40081 (by omega) (by omega)
          · by_cases cut40092 : i < 40092
            · exact checkRange_at step40087 (by omega) (by omega)
            · exact checkRange_at step40092 (by omega) (by omega)
      · by_cases cut40104 : i < 40104
        · by_cases cut40102 : i < 40102
          · exact checkRange_at step40095 (by omega) (by omega)
          · by_cases cut40103 : i < 40103
            · exact checkRange_at step40102 (by omega) (by omega)
            · exact checkRange_at step40103 (by omega) (by omega)
        · by_cases cut40106 : i < 40106
          · by_cases cut40105 : i < 40105
            · exact checkRange_at step40104 (by omega) (by omega)
            · exact checkRange_at step40105 (by omega) (by omega)
          · by_cases cut40107 : i < 40107
            · exact checkRange_at step40106 (by omega) (by omega)
            · exact checkRange_at step40107 (by omega) (by omega)
  · by_cases cut40301 : i < 40301
    · by_cases cut40115 : i < 40115
      · by_cases cut40111 : i < 40111
        · by_cases cut40109 : i < 40109
          · exact checkRange_at step40108 (by omega) (by omega)
          · by_cases cut40110 : i < 40110
            · exact checkRange_at step40109 (by omega) (by omega)
            · exact checkRange_at step40110 (by omega) (by omega)
        · by_cases cut40112 : i < 40112
          · exact checkRange_at step40111 (by omega) (by omega)
          · by_cases cut40113 : i < 40113
            · exact checkRange_at step40112 (by omega) (by omega)
            · exact checkRange_at step40113 (by omega) (by omega)
      · by_cases cut40127 : i < 40127
        · by_cases cut40117 : i < 40117
          · exact checkRange_at step40115 (by omega) (by omega)
          · by_cases cut40120 : i < 40120
            · exact checkRange_at step40117 (by omega) (by omega)
            · exact checkRange_at step40120 (by omega) (by omega)
        · by_cases cut40223 : i < 40223
          · by_cases cut40175 : i < 40175
            · exact checkRange_at step40127 (by omega) (by omega)
            · exact checkRange_at step40175 (by omega) (by omega)
          · by_cases cut40271 : i < 40271
            · exact checkRange_at step40223 (by omega) (by omega)
            · exact checkRange_at step40271 (by omega) (by omega)
    · by_cases cut40318 : i < 40318
      · by_cases cut40315 : i < 40315
        · by_cases cut40304 : i < 40304
          · exact checkRange_at step40301 (by omega) (by omega)
          · by_cases cut40314 : i < 40314
            · exact checkRange_at step40304 (by omega) (by omega)
            · exact checkRange_at step40314 (by omega) (by omega)
        · by_cases cut40316 : i < 40316
          · exact checkRange_at step40315 (by omega) (by omega)
          · by_cases cut40317 : i < 40317
            · exact checkRange_at step40316 (by omega) (by omega)
            · exact checkRange_at step40317 (by omega) (by omega)
      · by_cases cut40322 : i < 40322
        · by_cases cut40319 : i < 40319
          · exact checkRange_at step40318 (by omega) (by omega)
          · by_cases cut40320 : i < 40320
            · exact checkRange_at step40319 (by omega) (by omega)
            · exact checkRange_at step40320 (by omega) (by omega)
        · by_cases cut40326 : i < 40326
          · by_cases cut40324 : i < 40324
            · exact checkRange_at step40322 (by omega) (by omega)
            · exact checkRange_at step40324 (by omega) (by omega)
          · by_cases cut40329 : i < 40329
            · exact checkRange_at step40326 (by omega) (by omega)
            · exact checkRange_at step40329 (by omega) (by omega)

end FreezeTag.Disk.Boundary.Certified.N15
