namespace FreezeTag.Lin

structure Row where
  coef : List Int
  const : Int
  strict : Bool
deriving DecidableEq, Repr

def addScaled (m : Int) : List Int → List Int → List Int
  | a :: as, b :: bs => (a + m * b) :: addScaled m as bs
  | as, [] => as
  | [], b :: bs => (m * b) :: addScaled m [] bs

def combine (rows : List Row) : List (Nat × Nat) → Option (List Int × Int × Bool)
  | [] => some ([], 0, false)
  | (i, m) :: rest =>
    match rows[i]?, combine rows rest with
    | some r, some (c, k, s) => some (addScaled m c r.coef, k + m * r.const, s || (r.strict && decide (0 < m)))
    | _, _ => none

def boxMax : List Int → List Int → Option Int
  | [], _ => some 0
  | _ :: _, [] => none
  | c :: cs, u :: us => (boxMax cs us).map (fun t => max c 0 * u + t)

def checkCert (rows : List Row) (ub : List Int) (cert : List (Nat × Nat)) : Bool :=
  match combine rows cert with
  | some (c, k, true) =>
    match boxMax c ub with
    | some t => decide (k + t ≤ 0)
    | none => false
  | _ => false

inductive Tok where
  | cert : List (Nat × Nat) → Tok
  | split : Tok
deriving DecidableEq, Repr

def runOpts (f : List Row → List Tok → Option (List Tok)) (cons : List Row) :
    List (List Row) → List Tok → Option (List Tok)
  | [], toks => some toks
  | o :: os, toks =>
    match f (cons ++ o) toks with
    | some rest => runOpts f cons os rest
    | none => none

def run (opts : Nat → List (List Row)) (ub : List Int) : Nat → Nat → List Row → List Tok → Option (List Tok)
  | _, _, cons, Tok.cert c :: rest => if checkCert cons ub c then some rest else none
  | 0, _, _, Tok.split :: _ => none
  | k + 1, i, cons, Tok.split :: rest => runOpts (run opts ub k (i + 1)) cons (opts i) rest
  | _, _, _, [] => none

def nodeCons (opts : Nat → List (List Row)) (base : List Row) (path : List Nat) : List Row :=
  base ++ (path.zipIdx.flatMap (fun p => (opts p.2).getD p.1 []))

def covers (opts : Nat → List (List Row)) (paths : List (List Nat)) (n : Nat) : Nat → List Nat → Bool
  | fuel, path =>
    paths.contains path ||
      match fuel with
      | 0 => false
      | f + 1 => decide (path.length < n) &&
          (List.range (opts path.length).length).all (fun j => covers opts paths n f (path ++ [j]))

def entriesOk (opts : Nat → List (List Row)) (ub : List Int) (n : Nat) (base : List Row)
    (entries : List (List Nat × List Tok)) : Bool :=
  entries.all (fun e => run opts ub (n - e.1.length) e.1.length (nodeCons opts base e.1) e.2 == some [])

theorem entriesOk_append (opts : Nat → List (List Row)) (ub : List Int) (n : Nat) (base : List Row)
    (a b : List (List Nat × List Tok)) :
    entriesOk opts ub n base (a ++ b) = (entriesOk opts ub n base a && entriesOk opts ub n base b) := by
  simp [entriesOk, List.all_append]

end FreezeTag.Lin
