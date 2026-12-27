import FreezeTag.ChordGen
import FreezeTag.LinCoreH

namespace FreezeTag.Chord

open FreezeTag.Lin

variable (P : Params)

def jList (s : Struct) : List Nat := if s.A = [] then [s.m] else (List.range (s.m + 1)).filter (1 ≤ ·)

def jwList (s : Struct) (J : Nat) : List Nat := if s.A = [] then [0] else List.range J

def k0List (s : Struct) (jw : Nat) : List Int :=
  (List.range (s.m + 1 - jw)).map (fun t => Int.ofNat t + Int.ofNat jw - 1)

structure St where
  chosen : List (Nat × (Nat × Nat × Nat))
  cur : Option (Nat × Struct × Option Nat × Nat)
  fin : Bool
  bad : Bool

def St.init : St := ⟨[], none, false, false⟩

def St.invalid (s : St) : St := { s with bad := true }

def step (st : St) (hj : Nat × Nat) : St :=
  let h := hj.1
  let j := hj.2
  if st.bad || st.fin then st.invalid
  else
    match st.cur with
    | none =>
      if st.chosen.length = P.n then (if j = 0 then { st with fin := true } else st.invalid)
      else if h < P.n ∧ !(st.chosen.any (·.1 == h)) then
        match (structures P h)[j]? with
        | some s => { st with cur := some (h, s, none, 0) }
        | none => st.invalid
      else st.invalid
    | some (i, s, none, _) =>
      match (jList s)[j]? with
      | some J => { st with cur := some (i, s, some J, 0) }
      | none => st.invalid
    | some (i, s, some J, t) =>
      if j < (k0List s ((jwList s J).getD t 0)).length then
        if t + 1 = (jwList s J).length then
          { st with chosen := st.chosen ++ [(i, (s.side, s.r, s.m))], cur := none }
        else { st with cur := some (i, s, some J, t + 1) }
      else st.invalid

def decode (path : List (Nat × Nat)) : St := path.foldl (step P) St.init

def chosenByPoint (st : St) : List (Nat × Nat × Nat) :=
  (List.range P.n).map (fun i => ((st.chosen.find? (·.1 == i)).map (·.2)).getD (0, 0, 0))

def chordOpts (path : List (Nat × Nat)) (h : Nat) : Option (List (List Row)) :=
  let st := decode P path
  if st.bad || st.fin then none
  else
    match st.cur with
    | none =>
      if st.chosen.length = P.n then
        some [((combOrder P (chosenByPoint P st)).bind (fullOrderRows P)).getD []]
      else if h < P.n ∧ !(st.chosen.any (·.1 == h)) then some ((structures P h).map (·.rows))
      else none
    | some (i, s, none, _) =>
      let T := walkerT P i s.A s.W
      some ((jList s).map (fun J => [ge (T.getD J Form.zero) (formK P) true]))
    | some (i, s, some J, t) =>
      let ta := walkerTA P i s.A
      let jw := (jwList s J).getD t 0
      some ((k0List s jw).map (fun k0 => serverLate P i s.A s.W ta jw k0))

end FreezeTag.Chord
