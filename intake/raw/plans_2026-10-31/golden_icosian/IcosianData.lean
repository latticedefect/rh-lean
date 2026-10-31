import Mathlib
namespace GoldenIcosian
abbrev Z2 := ℤ × ℤ
def cm (x y : Z2) : Z2 := (x.1 * y.1 + x.2 * y.2, x.1 * y.2 + x.2 * y.1 + x.2 * y.2)
structure Q8 where
  (x0 x1 x2 x3 : Z2)
deriving DecidableEq, Repr
def Q8.mulRaw (p q : Q8) : Q8 where
  x0 := cm p.x0 q.x0 - cm p.x1 q.x1 - cm p.x2 q.x2 - cm p.x3 q.x3
  x1 := cm p.x0 q.x1 + cm p.x1 q.x0 + cm p.x2 q.x3 - cm p.x3 q.x2
  x2 := cm p.x0 q.x2 - cm p.x1 q.x3 + cm p.x2 q.x0 + cm p.x3 q.x1
  x3 := cm p.x0 q.x3 + cm p.x1 q.x2 - cm p.x2 q.x1 + cm p.x3 q.x0
def Q8.nrdRaw (p : Q8) : Z2 := cm p.x0 p.x0 + cm p.x1 p.x1 + cm p.x2 p.x2 + cm p.x3 p.x3
def halfZ (z : Z2) : Z2 := (z.1 / 2, z.2 / 2)
def Q8.half (p : Q8) : Q8 := ⟨halfZ p.x0, halfZ p.x1, halfZ p.x2, halfZ p.x3⟩
def Q8.twice (p : Q8) : Q8 := ⟨p.x0 + p.x0, p.x1 + p.x1, p.x2 + p.x2, p.x3 + p.x3⟩
def zero : Z2 := (0,0)
def one : Z2 := (2,0)
def hf : Z2 := (1,0)
def phiH : Z2 := (0,1)
def phiInvH : Z2 := (-1,1)
def sgn (s : Bool) (z : Z2) : Z2 := if s then z else -z
def bools : List Bool := [true, false]
def type1 : List Q8 :=
  [⟨one,zero,zero,zero⟩, ⟨-one,zero,zero,zero⟩, ⟨zero,one,zero,zero⟩, ⟨zero,-one,zero,zero⟩,
   ⟨zero,zero,one,zero⟩, ⟨zero,zero,-one,zero⟩, ⟨zero,zero,zero,one⟩, ⟨zero,zero,zero,-one⟩]
def type2 : List Q8 :=
  bools.flatMap fun a => bools.flatMap fun b => bools.flatMap fun c => bools.map fun d =>
    ⟨sgn a hf, sgn b hf, sgn c hf, sgn d hf⟩
def evenPerms : List (List Nat) :=
  [[0,1,2,3],[0,2,3,1],[0,3,1,2],[1,0,3,2],[1,2,0,3],[1,3,2,0],[2,0,1,3],[2,1,3,0],[2,3,0,1],[3,0,2,1],[3,1,0,2],[3,2,1,0]]
def mk (l : List Z2) : Q8 := ⟨l.getD 0 zero, l.getD 1 zero, l.getD 2 zero, l.getD 3 zero⟩
def type3 : List Q8 :=
  evenPerms.flatMap fun σ =>
    bools.flatMap fun s1 => bools.flatMap fun s2 => bools.map fun s3 =>
      let vals : List Z2 := [zero, sgn s1 hf, sgn s2 phiInvH, sgn s3 phiH]
      mk (σ.map fun i => vals.getD i zero)
def units : List Q8 := type1 ++ type2 ++ type3
def inv : List Nat → Nat
  | [] => 0
  | a :: l => (l.filter (· < a)).length + inv l
theorem evenPerms_even : evenPerms.all (fun σ => inv σ % 2 == 0) = true := by decide +kernel
theorem units_length : units.length = 120 := by decide +kernel
theorem units_nodup : units.Nodup := by decide +kernel
theorem units_nrd : ∀ u ∈ units, u.nrdRaw = (4, 0) := by decide +kernel
end GoldenIcosian
