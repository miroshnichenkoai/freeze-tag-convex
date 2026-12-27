import FreezeTag.Boundary.Certificate
import FreezeTag.Boundary.Certified.N12.Program

namespace FreezeTag.Disk.Boundary.Certified.N12
open FreezeTag.Disk.Boundary.Certificate

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

private theorem step12018 : checkRange pool (compiled 12) program 12018 20 = true := by
  decide +kernel

private theorem step12038 : checkRange pool (compiled 12) program 12038 2 = true := by
  decide +kernel

private theorem step12040 : checkRange pool (compiled 12) program 12040 7 = true := by
  decide +kernel

private theorem step12047 : checkRange pool (compiled 12) program 12047 1 = true := by
  decide +kernel

private theorem step12048 : checkRange pool (compiled 12) program 12048 1 = true := by
  decide +kernel

private theorem step12049 : checkRange pool (compiled 12) program 12049 1 = true := by
  decide +kernel

private theorem step12050 : checkRange pool (compiled 12) program 12050 1 = true := by
  decide +kernel

private theorem step12051 : checkRange pool (compiled 12) program 12051 1 = true := by
  decide +kernel

private theorem step12052 : checkRange pool (compiled 12) program 12052 1 = true := by
  decide +kernel

private theorem step12053 : checkRange pool (compiled 12) program 12053 1 = true := by
  decide +kernel

private theorem step12054 : checkRange pool (compiled 12) program 12054 1 = true := by
  decide +kernel

private theorem step12055 : checkRange pool (compiled 12) program 12055 1 = true := by
  decide +kernel

private theorem step12056 : checkRange pool (compiled 12) program 12056 1 = true := by
  decide +kernel

private theorem step12057 : checkRange pool (compiled 12) program 12057 1 = true := by
  decide +kernel

private theorem step12058 : checkRange pool (compiled 12) program 12058 1 = true := by
  decide +kernel

private theorem step12059 : checkRange pool (compiled 12) program 12059 1 = true := by
  decide +kernel

private theorem step12060 : checkRange pool (compiled 12) program 12060 1 = true := by
  decide +kernel

private theorem step12061 : checkRange pool (compiled 12) program 12061 1 = true := by
  decide +kernel

private theorem step12062 : checkRange pool (compiled 12) program 12062 1 = true := by
  decide +kernel

private theorem step12063 : checkRange pool (compiled 12) program 12063 1 = true := by
  decide +kernel

private theorem step12064 : checkRange pool (compiled 12) program 12064 1 = true := by
  decide +kernel

private theorem step12065 : checkRange pool (compiled 12) program 12065 1 = true := by
  decide +kernel

private theorem step12066 : checkRange pool (compiled 12) program 12066 1 = true := by
  decide +kernel

private theorem step12067 : checkRange pool (compiled 12) program 12067 1 = true := by
  decide +kernel

private theorem step12068 : checkRange pool (compiled 12) program 12068 1 = true := by
  decide +kernel

private theorem step12069 : checkRange pool (compiled 12) program 12069 1 = true := by
  decide +kernel

private theorem step12070 : checkRange pool (compiled 12) program 12070 1 = true := by
  decide +kernel

private theorem step12071 : checkRange pool (compiled 12) program 12071 1 = true := by
  decide +kernel

private theorem step12072 : checkRange pool (compiled 12) program 12072 1 = true := by
  decide +kernel

private theorem step12073 : checkRange pool (compiled 12) program 12073 1 = true := by
  decide +kernel

private theorem step12074 : checkRange pool (compiled 12) program 12074 1 = true := by
  decide +kernel

private theorem step12075 : checkRange pool (compiled 12) program 12075 1 = true := by
  decide +kernel

private theorem step12076 : checkRange pool (compiled 12) program 12076 1 = true := by
  decide +kernel

private theorem step12077 : checkRange pool (compiled 12) program 12077 2 = true := by
  decide +kernel

private theorem step12079 : checkRange pool (compiled 12) program 12079 2 = true := by
  decide +kernel

private theorem step12081 : checkRange pool (compiled 12) program 12081 2 = true := by
  decide +kernel

private theorem step12083 : checkRange pool (compiled 12) program 12083 1 = true := by
  decide +kernel

private theorem step12084 : checkRange pool (compiled 12) program 12084 2 = true := by
  decide +kernel

private theorem step12086 : checkRange pool (compiled 12) program 12086 1 = true := by
  decide +kernel

private theorem step12087 : checkRange pool (compiled 12) program 12087 1 = true := by
  decide +kernel

private theorem step12088 : checkRange pool (compiled 12) program 12088 5 = true := by
  decide +kernel

private theorem step12093 : checkRange pool (compiled 12) program 12093 1 = true := by
  decide +kernel

private theorem step12094 : checkRange pool (compiled 12) program 12094 1 = true := by
  decide +kernel

private theorem step12095 : checkRange pool (compiled 12) program 12095 1 = true := by
  decide +kernel

private theorem step12096 : checkRange pool (compiled 12) program 12096 1 = true := by
  decide +kernel

private theorem step12097 : checkRange pool (compiled 12) program 12097 1 = true := by
  decide +kernel

private theorem step12098 : checkRange pool (compiled 12) program 12098 1 = true := by
  decide +kernel

private theorem step12099 : checkRange pool (compiled 12) program 12099 1 = true := by
  decide +kernel

private theorem step12100 : checkRange pool (compiled 12) program 12100 1 = true := by
  decide +kernel

private theorem step12101 : checkRange pool (compiled 12) program 12101 1 = true := by
  decide +kernel

private theorem step12102 : checkRange pool (compiled 12) program 12102 1 = true := by
  decide +kernel

private theorem step12103 : checkRange pool (compiled 12) program 12103 2 = true := by
  decide +kernel

private theorem step12105 : checkRange pool (compiled 12) program 12105 1 = true := by
  decide +kernel

private theorem step12106 : checkRange pool (compiled 12) program 12106 1 = true := by
  decide +kernel

private theorem step12107 : checkRange pool (compiled 12) program 12107 1 = true := by
  decide +kernel

theorem valid12018 (i : ℕ) (lo : 12018 ≤ i) (hi : i < 12108) :
    valid pool (compiled 12) program i = true := by
  by_cases cut12071 : i < 12071
  · by_cases cut12057 : i < 12057
    · by_cases cut12050 : i < 12050
      · by_cases cut12047 : i < 12047
        · by_cases cut12038 : i < 12038
          · exact checkRange_at step12018 (by omega) (by omega)
          · by_cases cut12040 : i < 12040
            · exact checkRange_at step12038 (by omega) (by omega)
            · exact checkRange_at step12040 (by omega) (by omega)
        · by_cases cut12048 : i < 12048
          · exact checkRange_at step12047 (by omega) (by omega)
          · by_cases cut12049 : i < 12049
            · exact checkRange_at step12048 (by omega) (by omega)
            · exact checkRange_at step12049 (by omega) (by omega)
      · by_cases cut12053 : i < 12053
        · by_cases cut12051 : i < 12051
          · exact checkRange_at step12050 (by omega) (by omega)
          · by_cases cut12052 : i < 12052
            · exact checkRange_at step12051 (by omega) (by omega)
            · exact checkRange_at step12052 (by omega) (by omega)
        · by_cases cut12055 : i < 12055
          · by_cases cut12054 : i < 12054
            · exact checkRange_at step12053 (by omega) (by omega)
            · exact checkRange_at step12054 (by omega) (by omega)
          · by_cases cut12056 : i < 12056
            · exact checkRange_at step12055 (by omega) (by omega)
            · exact checkRange_at step12056 (by omega) (by omega)
    · by_cases cut12064 : i < 12064
      · by_cases cut12060 : i < 12060
        · by_cases cut12058 : i < 12058
          · exact checkRange_at step12057 (by omega) (by omega)
          · by_cases cut12059 : i < 12059
            · exact checkRange_at step12058 (by omega) (by omega)
            · exact checkRange_at step12059 (by omega) (by omega)
        · by_cases cut12062 : i < 12062
          · by_cases cut12061 : i < 12061
            · exact checkRange_at step12060 (by omega) (by omega)
            · exact checkRange_at step12061 (by omega) (by omega)
          · by_cases cut12063 : i < 12063
            · exact checkRange_at step12062 (by omega) (by omega)
            · exact checkRange_at step12063 (by omega) (by omega)
      · by_cases cut12067 : i < 12067
        · by_cases cut12065 : i < 12065
          · exact checkRange_at step12064 (by omega) (by omega)
          · by_cases cut12066 : i < 12066
            · exact checkRange_at step12065 (by omega) (by omega)
            · exact checkRange_at step12066 (by omega) (by omega)
        · by_cases cut12069 : i < 12069
          · by_cases cut12068 : i < 12068
            · exact checkRange_at step12067 (by omega) (by omega)
            · exact checkRange_at step12068 (by omega) (by omega)
          · by_cases cut12070 : i < 12070
            · exact checkRange_at step12069 (by omega) (by omega)
            · exact checkRange_at step12070 (by omega) (by omega)
  · by_cases cut12093 : i < 12093
    · by_cases cut12079 : i < 12079
      · by_cases cut12074 : i < 12074
        · by_cases cut12072 : i < 12072
          · exact checkRange_at step12071 (by omega) (by omega)
          · by_cases cut12073 : i < 12073
            · exact checkRange_at step12072 (by omega) (by omega)
            · exact checkRange_at step12073 (by omega) (by omega)
        · by_cases cut12076 : i < 12076
          · by_cases cut12075 : i < 12075
            · exact checkRange_at step12074 (by omega) (by omega)
            · exact checkRange_at step12075 (by omega) (by omega)
          · by_cases cut12077 : i < 12077
            · exact checkRange_at step12076 (by omega) (by omega)
            · exact checkRange_at step12077 (by omega) (by omega)
      · by_cases cut12084 : i < 12084
        · by_cases cut12081 : i < 12081
          · exact checkRange_at step12079 (by omega) (by omega)
          · by_cases cut12083 : i < 12083
            · exact checkRange_at step12081 (by omega) (by omega)
            · exact checkRange_at step12083 (by omega) (by omega)
        · by_cases cut12087 : i < 12087
          · by_cases cut12086 : i < 12086
            · exact checkRange_at step12084 (by omega) (by omega)
            · exact checkRange_at step12086 (by omega) (by omega)
          · by_cases cut12088 : i < 12088
            · exact checkRange_at step12087 (by omega) (by omega)
            · exact checkRange_at step12088 (by omega) (by omega)
    · by_cases cut12100 : i < 12100
      · by_cases cut12096 : i < 12096
        · by_cases cut12094 : i < 12094
          · exact checkRange_at step12093 (by omega) (by omega)
          · by_cases cut12095 : i < 12095
            · exact checkRange_at step12094 (by omega) (by omega)
            · exact checkRange_at step12095 (by omega) (by omega)
        · by_cases cut12098 : i < 12098
          · by_cases cut12097 : i < 12097
            · exact checkRange_at step12096 (by omega) (by omega)
            · exact checkRange_at step12097 (by omega) (by omega)
          · by_cases cut12099 : i < 12099
            · exact checkRange_at step12098 (by omega) (by omega)
            · exact checkRange_at step12099 (by omega) (by omega)
      · by_cases cut12103 : i < 12103
        · by_cases cut12101 : i < 12101
          · exact checkRange_at step12100 (by omega) (by omega)
          · by_cases cut12102 : i < 12102
            · exact checkRange_at step12101 (by omega) (by omega)
            · exact checkRange_at step12102 (by omega) (by omega)
        · by_cases cut12106 : i < 12106
          · by_cases cut12105 : i < 12105
            · exact checkRange_at step12103 (by omega) (by omega)
            · exact checkRange_at step12105 (by omega) (by omega)
          · by_cases cut12107 : i < 12107
            · exact checkRange_at step12106 (by omega) (by omega)
            · exact checkRange_at step12107 (by omega) (by omega)

end FreezeTag.Disk.Boundary.Certified.N12
