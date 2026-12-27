import FreezeTag.LinCore

namespace FreezeTag.Arc

open FreezeTag.Lin

structure Params where
  n : Nat
  g1Low : Int
  betaHigh : Int
  lamLow : Int
  lamHigh : Int
deriving Repr

def D : Int := 10000

structure Form where
  coef : List Int
  const : Int

def Form.add (a b : Form) : Form := ⟨addScaled 1 a.coef b.coef, a.const + b.const⟩
def Form.sub (a b : Form) : Form := ⟨addScaled (-1) a.coef b.coef, a.const - b.const⟩
def Form.cnst (c : Int) : Form := ⟨[], c⟩

def Form.var (k : Nat) : Form := ⟨List.replicate k 0 ++ [D], 0⟩

def Form.sumVars (ks : List Nat) : Form := ks.foldr (fun k f => (Form.var k).add f) (Form.cnst 0)

variable (P : Params)

def formL : Form := ⟨List.replicate P.n (D / 2), 0⟩
def formBeta : Form := Form.var P.n
def formLam : Form := (formL P).sub (formBeta P)
def formLamM2 : Form := (formLam P).sub (Form.cnst (2 * D))
def formG1 : Form := (formLamM2 P).sub (formBeta P)

def ccw (i o : Nat) : Form := Form.sumVars ((List.range o).map (fun l => (i + l) % P.n))

def cw (i o : Nat) : Form := Form.sumVars ((List.range o).map (fun l => (i + P.n - (l + 1) % P.n) % P.n))

def ge (a b : Form) (strict : Bool) : Row := ⟨(a.sub b).coef, (a.sub b).const, strict⟩

def base : List Row :=
  ((List.range P.n).map (fun k => ge (Form.var k) (Form.cnst 0) true)) ++
  [ge (formL P) (Form.cnst (3 * D)) false, ge (Form.cnst (4 * D)) (formL P) false,
   ge (formBeta P) (Form.cnst 0) false, ge (Form.cnst P.betaHigh) (formBeta P) false,
   ge (formLam P) (Form.cnst P.lamLow) false, ge (Form.cnst P.lamHigh) (formLam P) false,
   ge (formG1 P) (Form.cnst P.g1Low) false] ++
  ((List.range (P.n - 1)).map (fun k => ge (Form.var 0) (Form.var (k + 1)) false))

def windowCons (side i a b : Nat) : List Row :=
  let dist := if side = 0 then ccw P i else cw P i
  [ge (formLam P) (dist (a - 1)) false, ge (dist a) (formLam P) true] ++
  (if side = 0 then
    [ge (formL P) (dist b) false] ++ (if b ≤ P.n - 2 then [ge (dist (b + 1)) (formL P) true] else [])
  else
    [ge (formL P) (dist b) true] ++ (if b ≤ P.n - 2 then [ge (dist (b + 1)) (formL P) false] else []))

def sideGap (side i : Nat) : Form :=
  if side = 0 then Form.var i else Form.var ((i + P.n - 1) % P.n)

def splitCons (side i lo b : Nat) : List (List Row) :=
  let dist := if side = 0 then ccw P i else cw P i
  let c := (formLamM2 P).sub (sideGap P side i)
  (List.range (b + 2 - lo)).map (fun t =>
    let k0 := lo - 1 + t
    (if lo ≤ k0 then [ge ((dist b).sub (dist k0)) c true] else []) ++
    (if k0 + 1 ≤ b then [ge ((dist (k0 + 1)).sub (dist lo)) c true] else []))

def windows : List (Nat × Nat) :=
  (List.range P.n).flatMap (fun a =>
    (List.range P.n).filterMap (fun b => if 2 ≤ a ∧ a < b ∧ b ≤ P.n - 1 then some (a, b) else none))

def badSides (i : Nat) : List (List Row) :=
  [0, 1].flatMap (fun side =>
    (windows P).flatMap (fun ab =>
      let a := ab.1
      let b := ab.2
      if a = 2 ∧ b = 3 then []
      else
        let lo := if a = 2 then a + 1 else a
        (splitCons P side i lo b).map (fun extra => windowCons P side i a b ++ extra)))

def ub : List Int := List.replicate P.n 8 ++ [4]

end FreezeTag.Arc
