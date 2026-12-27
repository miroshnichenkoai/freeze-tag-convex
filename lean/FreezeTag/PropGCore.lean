namespace FreezeTag.PropG

def ladd {α : Type} (f : α → α → α) : List α → List α → List α
  | a :: as, b :: bs => f a b :: ladd f as bs
  | a :: as, [] => a :: as
  | [], bs => bs

def lsmul {α : Type} (g : Int → α → α) (c : Int) : List α → List α
  | [] => []
  | a :: as => g c a :: lsmul g c as

def mulLin {α : Type} (f : α → α → α) (g : Int → α → α) (p s : Int) : List α → List α
  | [] => []
  | r :: rs => g p r :: ladd f (lsmul g p rs) (lsmul g s (r :: rs))

def horner {α : Type} (f : α → α → α) (g : Int → α → α) (p s Q : Int) : Nat → List α → List α
  | _, [] => []
  | 0, a :: _ => [a]
  | d + 1, a :: rest => ladd f [g (Q ^ (d + 1)) a] (mulLin f g p s (horner f g p s Q d rest))

abbrev T1 := List Int
abbrev T2 := List T1
abbrev T3 := List T2
abbrev T4 := List T3

def add0 (a b : Int) : Int := a + b
def smul0 (c a : Int) : Int := c * a
def add1 : T1 → T1 → T1 := ladd add0
def smul1 : Int → T1 → T1 := lsmul smul0
def add2 : T2 → T2 → T2 := ladd add1
def smul2 : Int → T2 → T2 := lsmul smul1
def add3 : T3 → T3 → T3 := ladd add2
def smul3 : Int → T3 → T3 := lsmul smul2
def add4 : T4 → T4 → T4 := ladd add3
def smul4 : Int → T4 → T4 := lsmul smul3

def trim1 (l : T1) : T1 := (l.reverse.dropWhile (fun x => x == 0)).reverse
def trim2 (l : T2) : T2 := ((l.map trim1).reverse.dropWhile (fun x => x.isEmpty)).reverse
def trim3 (l : T3) : T3 := ((l.map trim2).reverse.dropWhile (fun x => x.isEmpty)).reverse
def trim4 (l : T4) : T4 := ((l.map trim3).reverse.dropWhile (fun x => x.isEmpty)).reverse

def shapeOk (T : T4) : Bool :=
  decide (T.length ≤ 4) && T.all (fun x => decide (x.length ≤ 4) &&
    x.all (fun y => decide (y.length ≤ 3) && y.all (fun z => decide (z.length ≤ 3))))

structure Aff where
  p : Int
  s : Int
  Q : Nat
deriving DecidableEq, Repr

def substAll (aL aA aa ab : Aff) (T : T4) : T4 :=
  let T := horner add3 smul3 aL.p aL.s aL.Q 3 T
  let T := T.map (horner add2 smul2 aA.p aA.s aA.Q 3)
  let T := T.map (List.map (horner add1 smul1 aa.p aa.s aa.Q 2))
  T.map (List.map (List.map (horner add0 smul0 ab.p ab.s ab.Q 2)))

def cls (c i : Nat) : Nat := if i = 0 then c else if i % 2 = 1 then 2 else if c = 2 then 2 else 1

def lb0 (c : Nat) (q : Int) : Int := if c = 0 then q else if c = 1 then min q 0 else -(q.natAbs : Int)

def lbL {α : Type} (lbE : Nat → α → Int) (c : Nat) : Nat → List α → Int
  | _, [] => 0
  | i, a :: as => lbE (cls c i) a + lbL lbE c (i + 1) as

def lb1 (c : Nat) (l : T1) : Int := lbL lb0 c 0 l
def lb2 (c : Nat) (l : T2) : Int := lbL lb1 c 0 l
def lb3 (c : Nat) (l : T3) : Int := lbL lb2 c 0 l

def lowerB (T : T4) : Int := lbL lb3 0 0 T

structure QQ where
  num : Int
  den : Nat
deriving DecidableEq, Repr

def QQ.ofInt (n : Int) : QQ := ⟨n, 1⟩
def QQ.add (a b : QQ) : QQ := ⟨a.num * b.den + b.num * a.den, a.den * b.den⟩
def QQ.sub (a b : QQ) : QQ := ⟨a.num * b.den - b.num * a.den, a.den * b.den⟩
def QQ.mul (a b : QQ) : QQ := ⟨a.num * b.num, a.den * b.den⟩
def QQ.abs (a : QQ) : QQ := ⟨(a.num.natAbs : Int), a.den⟩
def QQ.le (a b : QQ) : Bool := decide (a.num * b.den ≤ b.num * a.den)
def QQ.lt (a b : QQ) : Bool := decide (a.num * b.den < b.num * a.den)
def QQ.min (a b : QQ) : QQ := if a.le b then a else b
def QQ.max (a b : QQ) : QQ := if a.le b then b else a

structure Stmt where
  axL : Aff
  axA : Aff
  axa : Aff
  axb : Aff
deriving DecidableEq, Repr

structure DBox where
  kL : Nat
  jL : Nat
  kA : Nat
  jA : Nat
  ka : Nat
  ja : Nat
  kb : Nat
  jb : Nat
deriving DecidableEq, Repr

def sideLo (a : Aff) (k j : Nat) : QQ := ⟨a.p * 2 ^ j + a.s * k, a.Q * 2 ^ j⟩
def sideHi (a : Aff) (k j : Nat) : QQ := ⟨a.p * 2 ^ j + a.s * (k + 1), a.Q * 2 ^ j⟩

def leafAff (a : Aff) (k j : Nat) : Aff :=
  ⟨a.p * 2 ^ (j + 1) + a.s * (2 * (k : Int) + 1), a.s, a.Q * 2 ^ (j + 1)⟩

def Llo (st : Stmt) (b : DBox) : QQ := sideLo st.axL b.kL b.jL
def Lhi (st : Stmt) (b : DBox) : QQ := sideHi st.axL b.kL b.jL
def Alo (st : Stmt) (b : DBox) : QQ := sideLo st.axA b.kA b.jA
def Ahi (st : Stmt) (b : DBox) : QQ := sideHi st.axA b.kA b.jA
def salo (st : Stmt) (b : DBox) : QQ := sideLo st.axa b.ka b.ja
def sahi (st : Stmt) (b : DBox) : QQ := sideHi st.axa b.ka b.ja
def sblo (st : Stmt) (b : DBox) : QQ := sideLo st.axb b.kb b.jb
def sbhi (st : Stmt) (b : DBox) : QQ := sideHi st.axb b.kb b.jb

def cmin (st : Stmt) (b : DBox) : QQ := (QQ.ofInt 2).sub ((Lhi st b).sub (Alo st b))
def cmax (st : Stmt) (b : DBox) : QQ := (QQ.ofInt 2).sub ((Llo st b).sub (Ahi st b))

def beLo (st : Stmt) (b : DBox) : QQ := QQ.min ((cmin st b).mul (sblo st b)) ((cmax st b).mul (sblo st b))
def beHi (st : Stmt) (b : DBox) : QQ := QQ.max ((cmin st b).mul (sbhi st b)) ((cmax st b).mul (sbhi st b))
def alHi (st : Stmt) (b : DBox) : QQ := ((QQ.ofInt 2).sub (Alo st b)).mul (sahi st b)
def alLo (st : Stmt) (b : DBox) : QQ := ((QQ.ofInt 2).sub (Ahi st b)).mul (salo st b)

def tLo (st : Stmt) (b : DBox) : QQ :=
  ((beLo st b).add ((Llo st b).sub ((QQ.ofInt 2).mul (Ahi st b)))).sub (alHi st b)
def tHi (st : Stmt) (b : DBox) : QQ :=
  ((beHi st b).add ((Lhi st b).sub ((QQ.ofInt 2).mul (Alo st b)))).sub (alLo st b)
def tpLo (st : Stmt) (b : DBox) : QQ :=
  ((((QQ.ofInt 2).mul (Alo st b)).sub (Lhi st b)).sub (alHi st b)).add (beLo st b)
def tpHi (st : Stmt) (b : DBox) : QQ :=
  ((((QQ.ofInt 2).mul (Ahi st b)).sub (Llo st b)).sub (alLo st b)).add (beHi st b)

def sbPos (st : Stmt) (b : DBox) : Bool := (QQ.ofInt 0).le (sblo st b)
def sbNeg (st : Stmt) (b : DBox) : Bool := (sbhi st b).le (QQ.ofInt 0)
def beSmall (st : Stmt) (b : DBox) : Bool :=
  (QQ.ofInt 0).lt ((Llo st b).sub (Ahi st b)) &&
    ((cmax st b).mul (QQ.max (sblo st b).abs (sbhi st b).abs)).le ((Llo st b).sub (Ahi st b))
def alSmall (st : Stmt) (b : DBox) : Bool := (alHi st b).le (Alo st b)
def tPos (st : Stmt) (b : DBox) : Bool := (QQ.ofInt 0).le (tLo st b)
def tNeg (st : Stmt) (b : DBox) : Bool := (tHi st b).le (QQ.ofInt 0)
def tpPos (st : Stmt) (b : DBox) : Bool := (QQ.ofInt 0).le (tpLo st b)
def tpNeg (st : Stmt) (b : DBox) : Bool := (tpHi st b).le (QQ.ofInt 0)

def mask10 (sp sn bs : Bool) : List Nat :=
  if sp then (if bs then [0] else [0, 2])
  else if sn then (if bs then [1] else [1, 3])
  else (if bs then [0, 1] else [0, 1, 2, 3])
def mask01 (as : Bool) : List Nat := if as then [0] else [0, 1]
def mask1m (tp tn : Bool) : List Nat := if tp then [1] else if tn then [0] else [0, 1]
def mask11 (tp tn : Bool) : List Nat := if tp then [0] else if tn then [1] else [0, 1]

def pidx (i10 j01 i1m i11 : Nat) : Nat := ((i10 * 2 + j01) * 2 + i1m) * 2 + i11

def relevant (st : Stmt) (b : DBox) : List Nat :=
  (mask10 (sbPos st b) (sbNeg st b) (beSmall st b)).flatMap (fun i10 =>
    (mask01 (alSmall st b)).flatMap (fun j01 =>
      (mask1m (tpPos st b) (tpNeg st b)).flatMap (fun i1m =>
        (mask11 (tPos st b) (tNeg st b)).map (fun i11 => pidx i10 j01 i1m i11))))

def leafOk (st : Stmt) (pcs : List T4) (b : DBox) : Bool :=
  let aL := leafAff st.axL b.kL b.jL
  let aA := leafAff st.axA b.kA b.jA
  let aa := leafAff st.axa b.ka b.ja
  let ab := leafAff st.axb b.kb b.jb
  (relevant st b).all (fun k => decide (0 < lowerB (substAll aL aA aa ab (pcs.getD k []))))

def emptyOk (st : Stmt) (b : DBox) : Bool :=
  ((QQ.ofInt 2).mul (sideHi st.axA b.kA b.jA)).lt (sideLo st.axL b.kL b.jL)

def half (b : DBox) (v h : Nat) : DBox :=
  match v with
  | 0 => { b with kL := 2 * b.kL + h, jL := b.jL + 1 }
  | 1 => { b with kA := 2 * b.kA + h, jA := b.jA + 1 }
  | 2 => { b with ka := 2 * b.ka + h, ja := b.ja + 1 }
  | _ => { b with kb := 2 * b.kb + h, jb := b.jb + 1 }

def run (st : Stmt) (pcs : List T4) : Nat → DBox → List Nat → Option (List Nat × List DBox)
  | _, _, [] => none
  | 0, b, t :: rest =>
    if t = 4 then (if leafOk st pcs b then some (rest, []) else none)
    else if t = 5 then (if emptyOk st b then some (rest, []) else none)
    else if t = 6 then some (rest, [b]) else none
  | f + 1, b, t :: rest =>
    if t = 4 then (if leafOk st pcs b then some (rest, []) else none)
    else if t = 5 then (if emptyOk st b then some (rest, []) else none)
    else if t = 6 then some (rest, [b])
    else if t < 4 then
      match run st pcs f (half b t 0) rest with
      | some (r, d1) =>
        match run st pcs f (half b t 1) r with
        | some (r2, d2) => some (r2, d1 ++ d2)
        | none => none
      | none => none
    else none

def checkAt (st : Stmt) (pcs : List T4) (b : DBox) (toks : List Nat) : Bool :=
  match run st pcs 64 b toks with
  | some ([], []) => true
  | _ => false

def checkTop (st : Stmt) (pcs : List T4) (b : DBox) (toks : List Nat) (ds : List DBox) : Bool :=
  match run st pcs 64 b toks with
  | some ([], d) => d == ds
  | _ => false

def rootBox : DBox := ⟨0, 0, 0, 0, 0, 0, 0, 0⟩

structure Base where
  LD : T4
  D : T4
  f10 : List T4
  f01 : List T4
  f1m : List T4
  f11 : List T4

def mkPiece (bs : Base) (c1 c0 cN : Int) (k : Nat) : T4 :=
  let i11 := k % 2
  let i1m := (k / 2) % 2
  let j01 := (k / 4) % 2
  let i10 := k / 8
  trim4 (add4 (add4 (smul4 c1 bs.LD) (smul4 c0 bs.D)) (smul4 (-cN)
    (add4 (add4 (bs.f10.getD i10 []) (bs.f01.getD (2 * j01) [])) (add4 (bs.f1m.getD i1m []) (bs.f11.getD i11 [])))))

def mkPieces (bs : Base) (c1 c0 cN : Int) : List T4 := (List.range 32).map (mkPiece bs c1 c0 cN)

end FreezeTag.PropG
