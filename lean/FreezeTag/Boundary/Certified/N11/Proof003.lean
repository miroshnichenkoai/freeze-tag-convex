import FreezeTag.Boundary.Certificate
import FreezeTag.Boundary.Certified.N11.Program

namespace FreezeTag.Disk.Boundary.Certified.N11
open FreezeTag.Disk.Boundary.Certificate

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

private theorem step7920 : checkRange pool (compiled 11) program 7920 48 = true := by
  decide +kernel

private theorem step7968 : checkRange pool (compiled 11) program 7968 48 = true := by
  decide +kernel

private theorem step8016 : checkRange pool (compiled 11) program 8016 1 = true := by
  decide +kernel

private theorem step8017 : checkRange pool (compiled 11) program 8017 1 = true := by
  decide +kernel

private theorem step8018 : checkRange pool (compiled 11) program 8018 1 = true := by
  decide +kernel

private theorem step8019 : checkRange pool (compiled 11) program 8019 1 = true := by
  decide +kernel

private theorem step8020 : checkRange pool (compiled 11) program 8020 1 = true := by
  decide +kernel

private theorem step8021 : checkRange pool (compiled 11) program 8021 1 = true := by
  decide +kernel

private theorem step8022 : checkRange pool (compiled 11) program 8022 1 = true := by
  decide +kernel

private theorem step8023 : checkRange pool (compiled 11) program 8023 5 = true := by
  decide +kernel

private theorem step8028 : checkRange pool (compiled 11) program 8028 2 = true := by
  decide +kernel

private theorem step8030 : checkRange pool (compiled 11) program 8030 1 = true := by
  decide +kernel

private theorem step8031 : checkRange pool (compiled 11) program 8031 1 = true := by
  decide +kernel

private theorem step8032 : checkRange pool (compiled 11) program 8032 1 = true := by
  decide +kernel

private theorem step8033 : checkRange pool (compiled 11) program 8033 1 = true := by
  decide +kernel

private theorem step8034 : checkRange pool (compiled 11) program 8034 3 = true := by
  decide +kernel

private theorem step8037 : checkRange pool (compiled 11) program 8037 1 = true := by
  decide +kernel

private theorem step8038 : checkRange pool (compiled 11) program 8038 2 = true := by
  decide +kernel

private theorem step8040 : checkRange pool (compiled 11) program 8040 2 = true := by
  decide +kernel

private theorem step8042 : checkRange pool (compiled 11) program 8042 1 = true := by
  decide +kernel

private theorem step8043 : checkRange pool (compiled 11) program 8043 1 = true := by
  decide +kernel

private theorem step8044 : checkRange pool (compiled 11) program 8044 4 = true := by
  decide +kernel

private theorem step8048 : checkRange pool (compiled 11) program 8048 1 = true := by
  decide +kernel

private theorem step8049 : checkRange pool (compiled 11) program 8049 1 = true := by
  decide +kernel

private theorem step8050 : checkRange pool (compiled 11) program 8050 5 = true := by
  decide +kernel

private theorem step8055 : checkRange pool (compiled 11) program 8055 1 = true := by
  decide +kernel

private theorem step8056 : checkRange pool (compiled 11) program 8056 1 = true := by
  decide +kernel

private theorem step8057 : checkRange pool (compiled 11) program 8057 1 = true := by
  decide +kernel

private theorem step8058 : checkRange pool (compiled 11) program 8058 2 = true := by
  decide +kernel

private theorem step8060 : checkRange pool (compiled 11) program 8060 1 = true := by
  decide +kernel

private theorem step8061 : checkRange pool (compiled 11) program 8061 3 = true := by
  decide +kernel

private theorem step8064 : checkRange pool (compiled 11) program 8064 1 = true := by
  decide +kernel

private theorem step8065 : checkRange pool (compiled 11) program 8065 3 = true := by
  decide +kernel

private theorem step8068 : checkRange pool (compiled 11) program 8068 2 = true := by
  decide +kernel

private theorem step8070 : checkRange pool (compiled 11) program 8070 2 = true := by
  decide +kernel

private theorem step8072 : checkRange pool (compiled 11) program 8072 1 = true := by
  decide +kernel

private theorem step8073 : checkRange pool (compiled 11) program 8073 1 = true := by
  decide +kernel

private theorem step8074 : checkRange pool (compiled 11) program 8074 1 = true := by
  decide +kernel

private theorem step8075 : checkRange pool (compiled 11) program 8075 1 = true := by
  decide +kernel

private theorem step8076 : checkRange pool (compiled 11) program 8076 6 = true := by
  decide +kernel

private theorem step8082 : checkRange pool (compiled 11) program 8082 1 = true := by
  decide +kernel

private theorem step8083 : checkRange pool (compiled 11) program 8083 3 = true := by
  decide +kernel

private theorem step8086 : checkRange pool (compiled 11) program 8086 1 = true := by
  decide +kernel

private theorem step8087 : checkRange pool (compiled 11) program 8087 1 = true := by
  decide +kernel

private theorem step8088 : checkRange pool (compiled 11) program 8088 1 = true := by
  decide +kernel

private theorem step8089 : checkRange pool (compiled 11) program 8089 1 = true := by
  decide +kernel

private theorem step8090 : checkRange pool (compiled 11) program 8090 2 = true := by
  decide +kernel

private theorem step8092 : checkRange pool (compiled 11) program 8092 1 = true := by
  decide +kernel

private theorem step8093 : checkRange pool (compiled 11) program 8093 1 = true := by
  decide +kernel

private theorem step8094 : checkRange pool (compiled 11) program 8094 1 = true := by
  decide +kernel

private theorem step8095 : checkRange pool (compiled 11) program 8095 1 = true := by
  decide +kernel

private theorem step8096 : checkRange pool (compiled 11) program 8096 1 = true := by
  decide +kernel

private theorem step8097 : checkRange pool (compiled 11) program 8097 4 = true := by
  decide +kernel

private theorem step8101 : checkRange pool (compiled 11) program 8101 2 = true := by
  decide +kernel

private theorem step8103 : checkRange pool (compiled 11) program 8103 1 = true := by
  decide +kernel

theorem valid7920 (i : ℕ) (lo : 7920 ≤ i) (hi : i < 8104) :
    valid pool (compiled 11) program i = true := by
  by_cases cut8057 : i < 8057
  · by_cases cut8032 : i < 8032
    · by_cases cut8020 : i < 8020
      · by_cases cut8017 : i < 8017
        · by_cases cut7968 : i < 7968
          · exact checkRange_at step7920 (by omega) (by omega)
          · by_cases cut8016 : i < 8016
            · exact checkRange_at step7968 (by omega) (by omega)
            · exact checkRange_at step8016 (by omega) (by omega)
        · by_cases cut8018 : i < 8018
          · exact checkRange_at step8017 (by omega) (by omega)
          · by_cases cut8019 : i < 8019
            · exact checkRange_at step8018 (by omega) (by omega)
            · exact checkRange_at step8019 (by omega) (by omega)
      · by_cases cut8023 : i < 8023
        · by_cases cut8021 : i < 8021
          · exact checkRange_at step8020 (by omega) (by omega)
          · by_cases cut8022 : i < 8022
            · exact checkRange_at step8021 (by omega) (by omega)
            · exact checkRange_at step8022 (by omega) (by omega)
        · by_cases cut8030 : i < 8030
          · by_cases cut8028 : i < 8028
            · exact checkRange_at step8023 (by omega) (by omega)
            · exact checkRange_at step8028 (by omega) (by omega)
          · by_cases cut8031 : i < 8031
            · exact checkRange_at step8030 (by omega) (by omega)
            · exact checkRange_at step8031 (by omega) (by omega)
    · by_cases cut8043 : i < 8043
      · by_cases cut8037 : i < 8037
        · by_cases cut8033 : i < 8033
          · exact checkRange_at step8032 (by omega) (by omega)
          · by_cases cut8034 : i < 8034
            · exact checkRange_at step8033 (by omega) (by omega)
            · exact checkRange_at step8034 (by omega) (by omega)
        · by_cases cut8040 : i < 8040
          · by_cases cut8038 : i < 8038
            · exact checkRange_at step8037 (by omega) (by omega)
            · exact checkRange_at step8038 (by omega) (by omega)
          · by_cases cut8042 : i < 8042
            · exact checkRange_at step8040 (by omega) (by omega)
            · exact checkRange_at step8042 (by omega) (by omega)
      · by_cases cut8049 : i < 8049
        · by_cases cut8044 : i < 8044
          · exact checkRange_at step8043 (by omega) (by omega)
          · by_cases cut8048 : i < 8048
            · exact checkRange_at step8044 (by omega) (by omega)
            · exact checkRange_at step8048 (by omega) (by omega)
        · by_cases cut8055 : i < 8055
          · by_cases cut8050 : i < 8050
            · exact checkRange_at step8049 (by omega) (by omega)
            · exact checkRange_at step8050 (by omega) (by omega)
          · by_cases cut8056 : i < 8056
            · exact checkRange_at step8055 (by omega) (by omega)
            · exact checkRange_at step8056 (by omega) (by omega)
  · by_cases cut8083 : i < 8083
    · by_cases cut8070 : i < 8070
      · by_cases cut8061 : i < 8061
        · by_cases cut8058 : i < 8058
          · exact checkRange_at step8057 (by omega) (by omega)
          · by_cases cut8060 : i < 8060
            · exact checkRange_at step8058 (by omega) (by omega)
            · exact checkRange_at step8060 (by omega) (by omega)
        · by_cases cut8065 : i < 8065
          · by_cases cut8064 : i < 8064
            · exact checkRange_at step8061 (by omega) (by omega)
            · exact checkRange_at step8064 (by omega) (by omega)
          · by_cases cut8068 : i < 8068
            · exact checkRange_at step8065 (by omega) (by omega)
            · exact checkRange_at step8068 (by omega) (by omega)
      · by_cases cut8074 : i < 8074
        · by_cases cut8072 : i < 8072
          · exact checkRange_at step8070 (by omega) (by omega)
          · by_cases cut8073 : i < 8073
            · exact checkRange_at step8072 (by omega) (by omega)
            · exact checkRange_at step8073 (by omega) (by omega)
        · by_cases cut8076 : i < 8076
          · by_cases cut8075 : i < 8075
            · exact checkRange_at step8074 (by omega) (by omega)
            · exact checkRange_at step8075 (by omega) (by omega)
          · by_cases cut8082 : i < 8082
            · exact checkRange_at step8076 (by omega) (by omega)
            · exact checkRange_at step8082 (by omega) (by omega)
    · by_cases cut8093 : i < 8093
      · by_cases cut8088 : i < 8088
        · by_cases cut8086 : i < 8086
          · exact checkRange_at step8083 (by omega) (by omega)
          · by_cases cut8087 : i < 8087
            · exact checkRange_at step8086 (by omega) (by omega)
            · exact checkRange_at step8087 (by omega) (by omega)
        · by_cases cut8090 : i < 8090
          · by_cases cut8089 : i < 8089
            · exact checkRange_at step8088 (by omega) (by omega)
            · exact checkRange_at step8089 (by omega) (by omega)
          · by_cases cut8092 : i < 8092
            · exact checkRange_at step8090 (by omega) (by omega)
            · exact checkRange_at step8092 (by omega) (by omega)
      · by_cases cut8096 : i < 8096
        · by_cases cut8094 : i < 8094
          · exact checkRange_at step8093 (by omega) (by omega)
          · by_cases cut8095 : i < 8095
            · exact checkRange_at step8094 (by omega) (by omega)
            · exact checkRange_at step8095 (by omega) (by omega)
        · by_cases cut8101 : i < 8101
          · by_cases cut8097 : i < 8097
            · exact checkRange_at step8096 (by omega) (by omega)
            · exact checkRange_at step8097 (by omega) (by omega)
          · by_cases cut8103 : i < 8103
            · exact checkRange_at step8101 (by omega) (by omega)
            · exact checkRange_at step8103 (by omega) (by omega)

end FreezeTag.Disk.Boundary.Certified.N11
