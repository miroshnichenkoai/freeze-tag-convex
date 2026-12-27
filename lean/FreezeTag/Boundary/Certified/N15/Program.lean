import FreezeTag.Boundary.Certified.N15.Atoms
import FreezeTag.Boundary.Certified.N15.Data000
import FreezeTag.Boundary.Certified.N15.Data001
import FreezeTag.Boundary.Certified.N15.Data002
import FreezeTag.Boundary.Certified.N15.Data003
import FreezeTag.Boundary.Certified.N15.Data004
import FreezeTag.Boundary.Certified.N15.Data005
import FreezeTag.Boundary.Certified.N15.Data006
import FreezeTag.Boundary.Certified.N15.Data007
import FreezeTag.Boundary.Certified.N15.Data008
import FreezeTag.Boundary.Certified.N15.Data009
import FreezeTag.Boundary.Certified.N15.Data010
import FreezeTag.Boundary.Certified.N15.Data011
import FreezeTag.Boundary.Certified.N15.Data012
import FreezeTag.Boundary.Certified.N15.Data013
import FreezeTag.Boundary.Certified.N15.Data014
import FreezeTag.Boundary.Certified.N15.Data015
import FreezeTag.Boundary.Certified.N15.Data016
import FreezeTag.Boundary.Certified.N15.Data017
import FreezeTag.Boundary.Certified.N15.Data018
import FreezeTag.Boundary.Certified.N15.Data019
import FreezeTag.Boundary.Certified.N15.Data020
import FreezeTag.Boundary.Certified.N15.Data021
import FreezeTag.Boundary.Certified.N15.Data022
import FreezeTag.Boundary.Certified.N15.Data023
import FreezeTag.Boundary.Certified.N15.Data024
import FreezeTag.Boundary.Certified.N15.Data025
import FreezeTag.Boundary.Certified.N15.Data026

namespace FreezeTag.Disk.Boundary.Certified.N15
open FreezeTag.Disk.Boundary.Certificate

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

noncomputable def sectionAt : Nat → Array Step
  | 0 => part0
  | 1 => part1
  | 2 => part2
  | 3 => part3
  | 4 => part4
  | 5 => part5
  | 6 => part6
  | 7 => part7
  | 8 => part8
  | 9 => part9
  | 10 => part10
  | 11 => part11
  | 12 => part12
  | 13 => part13
  | 14 => part14
  | 15 => part15
  | 16 => part16
  | 17 => part17
  | 18 => part18
  | 19 => part19
  | 20 => part20
  | 21 => part21
  | 22 => part22
  | 23 => part23
  | 24 => part24
  | 25 => part25
  | 26 => part26
  | 27 => part27
  | 28 => part28
  | 29 => part29
  | 30 => part30
  | 31 => part31
  | 32 => part32
  | 33 => part33
  | 34 => part34
  | 35 => part35
  | 36 => part36
  | 37 => part37
  | 38 => part38
  | 39 => part39
  | 40 => part40
  | 41 => part41
  | 42 => part42
  | 43 => part43
  | 44 => part44
  | 45 => part45
  | 46 => part46
  | 47 => part47
  | 48 => part48
  | 49 => part49
  | 50 => part50
  | 51 => part51
  | 52 => part52
  | 53 => part53
  | 54 => part54
  | 55 => part55
  | 56 => part56
  | 57 => part57
  | 58 => part58
  | 59 => part59
  | 60 => part60
  | 61 => part61
  | 62 => part62
  | 63 => part63
  | 64 => part64
  | 65 => part65
  | 66 => part66
  | 67 => part67
  | 68 => part68
  | 69 => part69
  | 70 => part70
  | 71 => part71
  | 72 => part72
  | 73 => part73
  | 74 => part74
  | 75 => part75
  | 76 => part76
  | 77 => part77
  | 78 => part78
  | 79 => part79
  | 80 => part80
  | 81 => part81
  | 82 => part82
  | 83 => part83
  | 84 => part84
  | 85 => part85
  | 86 => part86
  | 87 => part87
  | 88 => part88
  | 89 => part89
  | 90 => part90
  | 91 => part91
  | 92 => part92
  | 93 => part93
  | 94 => part94
  | 95 => part95
  | 96 => part96
  | 97 => part97
  | 98 => part98
  | 99 => part99
  | 100 => part100
  | 101 => part101
  | 102 => part102
  | 103 => part103
  | 104 => part104
  | 105 => part105
  | 106 => part106
  | 107 => part107
  | 108 => part108
  | 109 => part109
  | 110 => part110
  | 111 => part111
  | 112 => part112
  | 113 => part113
  | 114 => part114
  | 115 => part115
  | 116 => part116
  | 117 => part117
  | 118 => part118
  | 119 => part119
  | 120 => part120
  | 121 => part121
  | 122 => part122
  | 123 => part123
  | 124 => part124
  | 125 => part125
  | 126 => part126
  | 127 => part127
  | 128 => part128
  | 129 => part129
  | 130 => part130
  | 131 => part131
  | 132 => part132
  | 133 => part133
  | 134 => part134
  | 135 => part135
  | 136 => part136
  | 137 => part137
  | 138 => part138
  | 139 => part139
  | 140 => part140
  | 141 => part141
  | 142 => part142
  | 143 => part143
  | 144 => part144
  | 145 => part145
  | 146 => part146
  | 147 => part147
  | 148 => part148
  | 149 => part149
  | 150 => part150
  | 151 => part151
  | 152 => part152
  | 153 => part153
  | 154 => part154
  | 155 => part155
  | 156 => part156
  | 157 => part157
  | _ => #[]

noncomputable def program (i : Nat) : Step := (sectionAt (i/256))[i%256]?.getD default

end FreezeTag.Disk.Boundary.Certified.N15
