import FreezeTag.Boundary.Certified.N10.Atoms
import FreezeTag.Boundary.Certified.N10.Data000
import FreezeTag.Boundary.Certified.N10.Data001
import FreezeTag.Boundary.Certified.N10.Data002
import FreezeTag.Boundary.Certified.N10.Data003
import FreezeTag.Boundary.Certified.N10.Data004

namespace FreezeTag.Disk.Boundary.Certified.N10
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
  | _ => #[]

noncomputable def program (i : Nat) : Step := (sectionAt (i/256))[i%256]?.getD default

end FreezeTag.Disk.Boundary.Certified.N10
