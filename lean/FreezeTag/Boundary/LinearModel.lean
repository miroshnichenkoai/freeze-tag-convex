import FreezeTag.ArcSem

namespace FreezeTag.Disk.Boundary.Model

open FreezeTag.Lin
open FreezeTag.Arc (Form evalF)

abbrev Block := List (List Row)

def scale : ℤ := 16800
def walk : ℤ := 7140
def early : ℤ := 2100
def half : ℤ := 8400
def reserve : ℤ := 105

def constant (n : ℕ) (c : ℤ) : Form := ⟨List.replicate n 0,c⟩
def site (n i : ℕ) : Form :=
  if i = 0 then constant n 0 else ⟨List.replicate i 0 ++ (1 :: List.replicate (n-i-1) 0),0⟩

def offset (n i j : ℕ) : Form :=
  ((site n ((i+j)%n)).sub (site n i)).add (constant n (if n ≤ i+j then scale else 0))
def reverseOffset (n i j : ℕ) : Form := (constant n scale).sub (offset n i (n-j))
def side (n i : ℕ) (forward : Bool) : ℕ → Form :=
  if forward then offset n i else reverseOffset n i

def le (f g : Form) : Row := FreezeTag.Arc.ge g f false
def lt (f g : Form) : Row := FreezeTag.Arc.ge g f true

def indices (n : ℕ) := List.range' 1 (n-1)

def sorted (n : ℕ) : Block :=
  [((List.range n).flatMap (fun i =>
    [le (constant n 0) (offset n i 1), le (offset n 0 1) (offset n i 1)]))]

def badSide (n i : ℕ) : Block :=
  [true,false].flatMap fun fwd =>
    let u := side n i fwd
    (indices n).flatMap fun j =>
      ((indices n).filter (j < ·)).map fun k =>
        [le (u 1) (constant n walk), lt (constant n walk) (u j),
         (if fwd then le else lt) (u k) (constant n half),
         lt (constant n (early-reserve)) (((u 1).add (u k)).sub (u j))]

def shortage (n i : ℕ) : Block :=
  (indices n).flatMap fun a =>
    ((indices n).filter (a ≤ ·)).flatMap fun b =>
      (List.range (b+1-a)).map fun j =>
        [lt (constant n walk) (offset n i a), lt (offset n i b) (constant n (scale-walk)),
         lt (constant n early) (offset n i (j+1)),
         lt (constant n early) (reverseOffset n i (b+1-a-j))]

def central (n i j : ℕ) (fwd : Bool) : Block :=
  let v := offset n i j
  let h := side n i fwd 1
  let bound := constant n (early-(half-walk)-reserve)
  [[le v (constant n walk)], [le (constant n (scale-walk)) v],
   [lt bound ((h.add v).sub (constant n half))],
   [lt bound ((h.add (constant n half)).sub v)]]

def sumForms (n : ℕ) (fs : List Form) : Form := fs.foldr Form.add (constant n 0)

def pairedFailure (start : ℕ) : Block :=
  let ids := (List.range 7).map (fun i => (start+2*i)%14)
  [[lt (constant 14 2400) (sumForms 14 (ids.map (fun i => offset 14 i 1)))]] ++
  ids.flatMap (fun i => [[lt (constant 14 672) (offset 14 i 1)], [lt (constant 14 2800) (offset 14 i 2)]])

def shortcutFailure : Block :=
  (List.range 14).flatMap fun i =>
    [[lt (constant 14 early) (offset 14 i 1)], [lt (constant 14 walk) (offset 14 i 5)],
     [lt (constant 14 7000) ((offset 14 i 4).add (offset 14 i 1))],
     [lt (constant 14 half) (offset 14 i 6)]]

def blocks (n : ℕ) : List Block :=
  [sorted n] ++ (List.range n).flatMap (fun i =>
    [badSide n i, shortage n i] ++ (indices n).flatMap (fun j => [central n i j true, central n i j false])) ++
  (if n = 14 then [pairedFailure 0, pairedFailure 1, shortcutFailure] else [])

def BlockHolds (x : ℕ → ℝ) (b : Block) : Prop := ∃ option ∈ b, AllHold option x

def Bad (n : ℕ) (x : ℕ → ℝ) : Prop := ∀ b ∈ blocks n, BlockHolds x b

theorem le_holds (f g : Form) (x : ℕ → ℝ) : (le f g).Holds x ↔ evalF f x ≤ evalF g x :=
  FreezeTag.Arc.holds_ge_false g f x

theorem lt_holds (f g : Form) (x : ℕ → ℝ) : (lt f g).Holds x ↔ evalF f x < evalF g x :=
  FreezeTag.Arc.holds_ge_true g f x

theorem eval_constant (n : ℕ) (v : ℤ) (x : ℕ → ℝ) : evalF (constant n v) x = v := by
  simp [evalF,constant,FreezeTag.Arc.dot_replicate]

theorem eval_site {n i : ℕ} (hi : i < n) (x : ℕ → ℝ) (zero : x 0 = 0) :
    evalF (site n i) x = x i := by
  by_cases h : i=0
  · subst i; simp [site,eval_constant,zero]
  · simp [site,h,evalF,FreezeTag.Arc.dot_replicate_zero_append,dot,FreezeTag.Arc.dot_replicate]

end FreezeTag.Disk.Boundary.Model
