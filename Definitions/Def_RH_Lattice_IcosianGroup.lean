-- GENERATED definitions from intake/raw/plans_2026-10-31/golden_icosian/IcosianGroup.lean@1fa2b209 (whole file; commit 1fa2b209, the 120 unit icosians as a finite subgroup of H, E8 twist trace (canonical; IcosianData is its first 46 lines, left out)) :: GoldenIcosian.Z2, GoldenIcosian.cm, GoldenIcosian.Q8.noConfusion, GoldenIcosian.Q8.rec, GoldenIcosian.Q8.mk, GoldenIcosian.Q8.casesOn, GoldenIcosian.Q8.mk.noConfusion, GoldenIcosian.Q8, GoldenIcosian.Q8.x1, GoldenIcosian.Q8.x3, GoldenIcosian.Q8.x0, GoldenIcosian.Q8.x2, GoldenIcosian.instDecidableEqQ8, GoldenIcosian.instDecidableEqQ8.decEq, GoldenIcosian.Q8.mulRaw, GoldenIcosian.Q8.nrdRaw, GoldenIcosian.halfZ, GoldenIcosian.Q8.half, GoldenIcosian.Q8.twice, GoldenIcosian.zero, GoldenIcosian.one, GoldenIcosian.hf, GoldenIcosian.phiH, GoldenIcosian.phiInvH, GoldenIcosian.sgn, GoldenIcosian.bools, GoldenIcosian.type1, GoldenIcosian.type2, GoldenIcosian.evenPerms, GoldenIcosian.mk, GoldenIcosian.type3, GoldenIcosian.units, GoldenIcosian.inv, GoldenIcosian.cv, GoldenIcosian.R, GoldenIcosian.Q8.conj, GoldenIcosian.one0, GoldenIcosian.genA, GoldenIcosian.genB, GoldenIcosian.gens, GoldenIcosian.evalWord, GoldenIcosian.wordR, GoldenIcosian.words, GoldenIcosian.Uset, GoldenIcosian.e8norm, GoldenIcosian.mulPhiZ, GoldenIcosian.Q8.mulPhi, GoldenIcosian.roots, GoldenIcosian.phiOne, GoldenIcosian.Q8.add
-- (intake copy intake/raw/plans_2026-10-31/golden_icosian/IcosianGroup.lean; laid out at the pin as module Plans.Oct31.IcosianGroup = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit40 (Stage 2 spans; namespaces `RH.Plans.GoldenDigamma` -> `RH.GoldenDigamma`, `RH.Plans.Hammer.WeilCohnElkies` -> `RH.Hammer.WeilCohnElkies`).
-- Do not edit; frozen at Gate A.
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Notation.Prod
import Mathlib.Algebra.Quaternion
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Defs
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Convert
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Set
import Mathlib.Tactic.SimpRw

namespace GoldenIcosian

section

abbrev Z2 := ℤ × ℤ

end

end GoldenIcosian

namespace GoldenIcosian

section

def cm (x y : Z2) : Z2 := (x.1 * y.1 + x.2 * y.2, x.1 * y.2 + x.2 * y.1 + x.2 * y.2)

end

end GoldenIcosian

namespace GoldenIcosian

section

structure Q8 where
  (x0 x1 x2 x3 : Z2)
deriving DecidableEq, Repr

end

end GoldenIcosian

namespace GoldenIcosian

section

def Q8.mulRaw (p q : Q8) : Q8 where
  x0 := cm p.x0 q.x0 - cm p.x1 q.x1 - cm p.x2 q.x2 - cm p.x3 q.x3
  x1 := cm p.x0 q.x1 + cm p.x1 q.x0 + cm p.x2 q.x3 - cm p.x3 q.x2
  x2 := cm p.x0 q.x2 - cm p.x1 q.x3 + cm p.x2 q.x0 + cm p.x3 q.x1
  x3 := cm p.x0 q.x3 + cm p.x1 q.x2 - cm p.x2 q.x1 + cm p.x3 q.x0

end

end GoldenIcosian

namespace GoldenIcosian

section

def Q8.nrdRaw (p : Q8) : Z2 := cm p.x0 p.x0 + cm p.x1 p.x1 + cm p.x2 p.x2 + cm p.x3 p.x3

end

end GoldenIcosian

namespace GoldenIcosian

section

def halfZ (z : Z2) : Z2 := (z.1 / 2, z.2 / 2)

end

end GoldenIcosian

namespace GoldenIcosian

section

def Q8.half (p : Q8) : Q8 := ⟨halfZ p.x0, halfZ p.x1, halfZ p.x2, halfZ p.x3⟩

end

end GoldenIcosian

namespace GoldenIcosian

section

def Q8.twice (p : Q8) : Q8 := ⟨p.x0 + p.x0, p.x1 + p.x1, p.x2 + p.x2, p.x3 + p.x3⟩

end

end GoldenIcosian

namespace GoldenIcosian

section

def zero : Z2 := (0,0)

end

end GoldenIcosian

namespace GoldenIcosian

section

def one : Z2 := (2,0)

end

end GoldenIcosian

namespace GoldenIcosian

section

def hf : Z2 := (1,0)

end

end GoldenIcosian

namespace GoldenIcosian

section

def phiH : Z2 := (0,1)

end

end GoldenIcosian

namespace GoldenIcosian

section

def phiInvH : Z2 := (-1,1)

end

end GoldenIcosian

namespace GoldenIcosian

section

def sgn (s : Bool) (z : Z2) : Z2 := if s then z else -z

end

end GoldenIcosian

namespace GoldenIcosian

section

def bools : List Bool := [true, false]

end

end GoldenIcosian

namespace GoldenIcosian

section

def type1 : List Q8 :=
  [⟨one,zero,zero,zero⟩, ⟨-one,zero,zero,zero⟩, ⟨zero,one,zero,zero⟩, ⟨zero,-one,zero,zero⟩,
   ⟨zero,zero,one,zero⟩, ⟨zero,zero,-one,zero⟩, ⟨zero,zero,zero,one⟩, ⟨zero,zero,zero,-one⟩]

end

end GoldenIcosian

namespace GoldenIcosian

section

def type2 : List Q8 :=
  bools.flatMap fun a => bools.flatMap fun b => bools.flatMap fun c => bools.map fun d =>
    ⟨sgn a hf, sgn b hf, sgn c hf, sgn d hf⟩

end

end GoldenIcosian

namespace GoldenIcosian

section

def evenPerms : List (List Nat) :=
  [[0,1,2,3],[0,2,3,1],[0,3,1,2],[1,0,3,2],[1,2,0,3],[1,3,2,0],[2,0,1,3],[2,1,3,0],[2,3,0,1],[3,0,2,1],[3,1,0,2],[3,2,1,0]]

end

end GoldenIcosian

namespace GoldenIcosian

section

def mk (l : List Z2) : Q8 := ⟨l.getD 0 zero, l.getD 1 zero, l.getD 2 zero, l.getD 3 zero⟩

end

end GoldenIcosian

namespace GoldenIcosian

section

def type3 : List Q8 :=
  evenPerms.flatMap fun σ =>
    bools.flatMap fun s1 => bools.flatMap fun s2 => bools.map fun s3 =>
      let vals : List Z2 := [zero, sgn s1 hf, sgn s2 phiInvH, sgn s3 phiH]
      mk (σ.map fun i => vals.getD i zero)

end

end GoldenIcosian

namespace GoldenIcosian

section

def units : List Q8 := type1 ++ type2 ++ type3

end

end GoldenIcosian

namespace GoldenIcosian

section

def inv : List Nat → Nat
  | [] => 0
  | a :: l => (l.filter (· < a)).length + inv l

end

end GoldenIcosian

namespace GoldenIcosian

section

noncomputable def cv (t : ℝ) (z : Z2) : ℝ := ((z.1 : ℝ) + z.2 * t) / 2

end

end GoldenIcosian

namespace GoldenIcosian

section

noncomputable def R (t : ℝ) (p : Q8) : Quaternion ℝ := ⟨cv t p.x0, cv t p.x1, cv t p.x2, cv t p.x3⟩

end

end GoldenIcosian

namespace GoldenIcosian

section

def Q8.conj (p : Q8) : Q8 := ⟨p.x0, -p.x1, -p.x2, -p.x3⟩

end

end GoldenIcosian

namespace GoldenIcosian

section

def one0 : Q8 := ⟨one, zero, zero, zero⟩

end

end GoldenIcosian

namespace GoldenIcosian

section

def genA : Q8 := ⟨(1, 0), (1, 0), (1, 0), (1, 0)⟩

end

end GoldenIcosian

namespace GoldenIcosian

section

def genB : Q8 := ⟨(-1, 0), (0, 0), (0, 1), (-1, 1)⟩

end

end GoldenIcosian

namespace GoldenIcosian

section

def gens : List Q8 := [genA, genB, one0]

end

end GoldenIcosian

namespace GoldenIcosian

section

/-- evaluation of a word: `i :: w` means `g_i * (value of w)`, each step required to be exact. -/
def evalWord : List Nat → Option Q8
  | [] => some one0
  | i :: w =>
    match evalWord w with
    | none => none
    | some r =>
      let raw := (gens.getD i one0).mulRaw r
      if raw = raw.half.twice then some raw.half else none

end

end GoldenIcosian

namespace GoldenIcosian

section

noncomputable def wordR (t : ℝ) : List Nat → Quaternion ℝ
  | [] => 1
  | i :: w => R t (gens.getD i one0) * wordR t w

end

end GoldenIcosian

namespace GoldenIcosian

section

def words : List (List Nat) := [[], [0, 0, 0], [0, 1, 1, 0, 0, 1, 0, 1], [0, 1, 0, 0, 1, 1, 0], [1, 0, 1, 1, 0], [0, 0, 1, 0, 0, 1, 1], [0, 1, 0, 1, 1], [1, 0, 0, 1, 1, 0, 0], [0], [1, 1, 0, 1, 1, 0, 0, 1], [1, 1, 0, 0, 1, 0, 1], [1, 0, 0, 1, 1, 0, 0, 0], [1, 0, 1, 1], [0, 1, 0, 0, 1, 1, 0, 0], [1, 1, 0, 1, 0, 0, 1], [0, 0, 0, 0, 0], [0, 0], [1, 0, 1, 1, 0, 0], [0, 0, 1, 0, 1, 1], [1, 0, 1, 1, 0, 0, 0], [1, 0, 0, 1, 1], [1, 0, 0, 1, 1, 0], [0, 1, 0, 0, 1, 1], [0, 0, 0, 0], [1, 0, 0, 1, 0], [0, 1, 0, 0, 1, 1, 0, 1], [1, 0, 1, 0, 0, 1, 1, 0], [0, 1, 1, 0, 0, 1, 1], [1, 0, 1, 0, 0], [0, 1, 1, 0, 0, 1, 0], [1, 0, 1, 1, 0, 0, 1, 0], [0, 0, 1, 1, 0, 1, 1], [1, 1, 0, 1, 1, 0, 1, 1], [1, 0, 1, 1, 0, 0, 1], [0, 1, 1, 0, 1], [1, 1, 0, 0, 1, 1, 0], [0, 0, 1, 0, 1], [1, 1, 0, 0, 1, 0, 0], [1, 1, 0, 1, 0, 0, 1, 1], [0, 1, 1, 0, 1, 1, 0], [0, 1, 0, 0, 1], [1, 1, 0, 0, 1, 0, 1, 1], [1, 1, 0, 1, 0], [1, 0, 1, 0, 1], [0, 1, 0, 1, 0], [0, 0, 1, 1, 0, 0, 1], [1, 0, 0, 1, 1, 0, 1], [1, 1, 0, 1, 1, 0, 0], [1, 1, 0, 0, 0], [1, 1, 0, 0, 1, 0, 0, 0], [1, 1, 0, 1], [1, 0, 0, 0], [1], [1, 1, 0, 1, 0, 0, 0], [1, 1, 0, 0, 1], [1, 1], [0, 1, 1, 0, 0], [1, 0, 0, 1, 0, 1, 1], [1, 0, 0, 1, 1, 0, 1, 1], [0, 1, 0, 0], [0, 1, 0, 0, 0, 0, 0], [1, 1, 0, 0, 1, 0], [0, 0, 1, 1, 0, 1], [1, 0, 1, 0, 0, 1], [0, 0, 1, 1, 0], [0, 0, 1, 1, 0, 0, 1, 0], [1, 0, 1, 0, 0, 1, 1], [0, 0, 1, 0], [0, 0, 1, 0, 0, 0, 0], [0, 1, 1, 0, 0, 1], [1, 1, 0, 1, 0, 0], [1, 0, 0, 1, 0, 1], [1, 0, 0, 0, 0, 0], [1, 0, 1, 0, 1, 0], [0, 1, 1, 0, 0, 0], [1, 0, 1, 0, 0, 0, 0], [1, 0, 1, 0], [0, 1, 1], [0, 1, 0, 1, 0, 0], [1, 0, 0], [0, 0, 1, 0, 0, 0], [1, 0, 1], [1, 1, 0, 0, 0, 0], [1, 1, 0, 0, 1, 1], [0, 1, 0, 1, 0, 1, 0], [1, 1, 0], [1, 0, 1, 0, 0, 0], [0, 0, 1], [0, 1, 0, 0, 0, 0], [0, 1, 0, 1, 0, 1], [0, 0, 1, 1, 0, 0], [0, 1, 0, 1, 0, 0, 0], [0, 1, 0, 1], [1, 0, 0, 1, 0, 1, 0], [0, 0, 1, 0, 1, 0], [0, 1, 0], [1, 0, 1, 1, 0, 1, 1, 0], [1, 0, 0, 1, 0, 0], [1, 0, 0, 0, 0], [0, 0, 1, 1, 0, 0, 0], [0, 0, 1, 1], [1, 0], [1, 1, 0, 1, 1, 0, 1], [0, 1, 1, 0, 1, 1], [1, 0, 0, 1], [1, 1, 0, 1, 1], [0, 1, 0, 0, 0], [1, 1, 0, 0, 0, 0, 0], [1, 1, 0, 0], [0, 1], [1, 1, 0, 1, 1, 0, 0, 0], [1, 0, 0, 1, 0, 0, 0], [0, 1, 1, 0, 1, 1, 0, 1], [0, 0, 1, 0, 0, 1], [0, 0, 1, 0, 0], [0, 1, 1, 0, 0, 0, 0], [0, 1, 1, 0], [1, 0, 1, 1, 0, 1], [1, 0, 1, 1, 0, 1, 1], [1, 1, 0, 1, 1, 0]]

end

end GoldenIcosian

namespace GoldenIcosian

section

/-- the real quaternions of the 120 icosians. -/
def Uset (t : ℝ) : Set (Quaternion ℝ) := {x | ∃ u ∈ units, R t u = x}

end

end GoldenIcosian

namespace GoldenIcosian

section

/-- Euclidean norm squared of the eight integer coordinates, over 2. -/
def e8norm (p : Q8) : ℤ :=
  (p.x0.1 ^ 2 + p.x0.2 ^ 2 + p.x1.1 ^ 2 + p.x1.2 ^ 2 + p.x2.1 ^ 2 + p.x2.2 ^ 2 + p.x3.1 ^ 2 + p.x3.2 ^ 2)

end

end GoldenIcosian

namespace GoldenIcosian

section

/-- multiplication by φ on a pair: `(a + bφ)φ = b + (a+b)φ`. -/
def mulPhiZ (z : Z2) : Z2 := (z.2, z.1 + z.2)

end

end GoldenIcosian

namespace GoldenIcosian

section

def Q8.mulPhi (p : Q8) : Q8 := ⟨mulPhiZ p.x0, mulPhiZ p.x1, mulPhiZ p.x2, mulPhiZ p.x3⟩

end

end GoldenIcosian

namespace GoldenIcosian

section

/-- the 240 candidate E8 roots: the 120 units (`N = 1`) and `φ·` the 120 units (`N = φ²`). -/
def roots : List Q8 := units ++ units.map Q8.mulPhi

end

end GoldenIcosian

namespace GoldenIcosian

section

/-- `φ` is the sum of two unit icosians (so `ℤ[φ] ⊂` the ℤ-span of the 120; hence `φ·u` is in the span too). -/
def phiOne : Q8 := ⟨(0, 2), zero, zero, zero⟩

end

end GoldenIcosian

namespace GoldenIcosian

section

def Q8.add (p q : Q8) : Q8 := ⟨p.x0 + q.x0, p.x1 + q.x1, p.x2 + q.x2, p.x3 + q.x3⟩

end

end GoldenIcosian
