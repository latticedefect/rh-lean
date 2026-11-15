-- VENDORED from intake/raw/plans_2026-11-11/qi_level_four/CheckComp.lean@5179c876 (whole file; commit 5179c876, plans 2026-11-11/qi level four: CheckComp): the module laid out at Gate A as Plans.Nov11.CheckComp, minus the
-- declarations frozen in [], namespaces {} applied, node theorems renamed `_vendored`.
-- Generator: scripts/pipeline/vendor.py unit63. Do not edit; regenerate.
import Mathlib.Data.Rat.Floor
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.List.Basic

-- rh-lean's own. The rational computation of the PFLevelK 4 checker (no proofs here): the transliteration of
-- `checker_proto.py`, evaluated by the kernel in `CheckTime.lean`.
set_option autoImplicit false

namespace RH.QiCheck

/-- The dyadic precision. -/
def P : ℕ := 2 ^ 120

/-- Round down to a multiple of `1/P`. -/
def dn (q : ℚ) : ℚ := ((q * P).floor : ℚ) / P
/-- Round up to a multiple of `1/P`. -/
def up (q : ℚ) : ℚ := -dn (-q)

/-- Outward-rounded interval product. -/
def imul (a b : ℚ × ℚ) : ℚ × ℚ :=
  let p1 := a.1 * b.1; let p2 := a.1 * b.2; let p3 := a.2 * b.1; let p4 := a.2 * b.2
  (dn (min (min p1 p2) (min p3 p4)), up (max (max p1 p2) (max p3 p4)))

def clamp (I : ℚ × ℚ) : ℚ × ℚ := (max I.1 (-1), min I.2 1)

/-- Halvings needed to bring `|x|` to `≤ 2⁻¹⁷`. -/
def nhalfAux : ℕ → ℚ → ℕ → ℕ
  | 0, _, m => m
  | f + 1, ax, m => if ax ≤ 1 / 2 ^ 17 then m else nhalfAux f (ax / 2) (m + 1)

def nhalf (x : ℚ) : ℕ := nhalfAux 64 |x| 0

/-- Taylor enclosures of `cos y`, `sin y` (`Real.cos_bound`, `Real.sin_bound`). -/
def csBase (y : ℚ) : (ℚ × ℚ) × (ℚ × ℚ) :=
  let ay := |y|
  let ce := ay ^ 4 * (5 / 96); let se := ay ^ 5 / 100
  ((dn (1 - y ^ 2 / 2 - ce), up (1 - y ^ 2 / 2 + ce)), (dn (y - y ^ 3 / 6 - se), up (y - y ^ 3 / 6 + se)))

/-- One doubling: `cos 2θ = 2cos²θ − 1`, `sin 2θ = 2 sin θ cos θ`. -/
def csStep (cs : (ℚ × ℚ) × (ℚ × ℚ)) : (ℚ × ℚ) × (ℚ × ℚ) :=
  let cc := imul cs.1 cs.1; let sc := imul cs.2 cs.1
  (clamp (dn (2 * cc.1 - 1), up (2 * cc.2 - 1)), clamp (dn (2 * sc.1), up (2 * sc.2)))

def csIter : ℕ → (ℚ × ℚ) × (ℚ × ℚ) → (ℚ × ℚ) × (ℚ × ℚ)
  | 0, cs => cs
  | n + 1, cs => csIter n (csStep cs)

/-- Enclosures of `cos x`, `sin x`. -/
def cosSin (x : ℚ) : (ℚ × ℚ) × (ℚ × ℚ) :=
  let m := nhalf x
  if |x / 2 ^ m| ≤ 1 then csIter m (csBase (x / 2 ^ m)) else ((-1, 1), (-1, 1))

/-- `termK n t` over `ℚ`. -/
def tq (n : ℕ) (t : ℚ) : ℚ :=
  1 / ((n : ℚ) + 1 / 4) - ((n : ℚ) + 1 / 4) / (((n : ℚ) + 1 / 4) ^ 2 + (t / 2) ^ 2)

/-- A lower bound of `k(a)`: `k(0) > −5.381` plus 60 rounded-down series terms. -/
def kLow (a : ℚ) : ℚ := -5381 / 1000 + ((List.range 60).map fun n => dn (tq n a)).sum

def expUpAux : ℕ → ℚ → ℕ → ℚ × ℕ
  | 0, y, m => (y, m)
  | f + 1, y, m => if y ≤ 1 / 2 then (y, m) else expUpAux f (y / 2) (m + 1)

def sqIter : ℕ → ℚ → ℚ
  | 0, e => e
  | n + 1, e => sqIter n (up (e * e))

/-- An upper bound of `eˣ` for `x ≥ 0` (`Real.exp_bound`, `n = 3`, at `y ≤ 1/2`, then squaring). -/
def expUp (x : ℚ) : ℚ :=
  let ym := expUpAux 64 x 0
  sqIter ym.2 (up (1 + ym.1 + ym.1 ^ 2 / 2 + ym.1 ^ 3 * (4 / 18)))

/-- The exponent reduction is valid (`x = y · 2^m`, `0 ≤ y ≤ 1`): checked, so the bound needs no fuel argument. -/
def expGuard (x : ℚ) : Bool :=
  let ym := expUpAux 64 x 0
  decide (0 ≤ ym.1) && decide (ym.1 ≤ 1) && decide (ym.1 * 2 ^ ym.2 = x)

def LOG2L : ℚ := 6931471803 / 10 ^ 10
def LOG2H : ℚ := 6931471808 / 10 ^ 10
def LOG2M : ℚ := 69314718055 / 10 ^ 11
def PIL : ℚ := 3141592 / 10 ^ 6
def PIH : ℚ := 3141593 / 10 ^ 6
def SQ2L : ℚ := 141421356 / 10 ^ 8
def SQ2H : ℚ := 141421357 / 10 ^ 8

def cC : ℚ := -1387527 / 500000
def cS : List ℚ := [705647 / 500000, 893147 / 500000, 1305647 / 500000, 1793147 / 500000, 1805647 / 500000,
  2255647 / 500000, 2680647 / 500000]
def cD : List ℚ := [13524229 / 125000, -148232003 / 1000000, 49606041 / 1000000, -386433 / 40000, -1638867 / 1000000,
  1792009 / 500000, -837849 / 1000000]

/-- One cosine term `d cos(τ s)` on a piece with centre `t`, radius `r`: its centre value (rounded the safe way). -/
def s0f (t : ℚ) (ds : ℚ × ℚ) : ℚ :=
  let c := (cosSin (t * ds.2)).1
  if 0 ≤ ds.1 then ds.1 * c.1 else ds.1 * c.2

/-- An enclosure of `d s sin(t s)`. -/
def s1f (t : ℚ) (ds : ℚ × ℚ) : ℚ × ℚ := imul (ds.1 * ds.2, ds.1 * ds.2) (cosSin (t * ds.2)).2

/-- The second- and third-order remainder of the term. -/
def corrf (t r : ℚ) (ds : ℚ × ℚ) : ℚ :=
  let cs := cosSin (t * ds.2)
  let rs := r * ds.2
  |ds.1| * max |cs.1.1| |cs.1.2| * rs ^ 2 / 2 + |ds.1| * max |cs.2.1| |cs.2.2| * (rs ^ 3 / 6 + rs ^ 5 / 100)

/-- The terms `(d_j, s_j)`. -/
def cDS : List (ℚ × ℚ) := cD.zip cS

/-- The cosine-sum part on a piece with centre `t` and radius `r`: second-order centred form. -/
def cosPart (t r : ℚ) : ℚ :=
  let S0 := (cDS.map (s0f t)).sum
  let S1l := (cDS.map fun ds => (s1f t ds).1).sum
  let S1h := (cDS.map fun ds => (s1f t ds).2).sum
  let corr := (cDS.map (corrf t r)).sum
  dn S0 - r * max |S1l| |S1h| - up corr

def Wq (x : ℚ) : ℚ := (x ^ 2 + 1 / 4) ^ 2
def Qq (x : ℚ) : ℚ := x ^ 2 + 1 / 4

/-- The `2kW` part: `k(τ) ≥ kLow a`, `W` between `W(a)` and `W(b)`. -/
def partK (a b : ℚ) : ℚ := 2 * kLow a * (if 0 ≤ kLow a then Wq a else Wq b)

/-- The `W π sech(πτ)` part (`0` for `b > 2`). -/
def partSech (a b : ℚ) : ℚ :=
  if b ≤ 2 ∧ expGuard (PIH * b) = true then Wq a * dn (PIL / ((expUp (PIH * b) + 1) / 2)) else 0

/-- The `W log 4` part. -/
def partL4 (a : ℚ) : ℚ := 2 * LOG2L * Wq a

/-- An enclosure of `cos(τ log 2)` on `[a, b]`. -/
def encC1 (a b : ℚ) : ℚ × ℚ :=
  let c1 := (cosSin ((a + b) / 2 * LOG2M)).1
  let rad1 := (b - a) / 2 * LOG2H + (a + b) / 2 * (5 / 10 ^ 10)
  clamp (c1.1 - rad1, c1.2 + rad1)

/-- The `−W √2 log 2 cos(τ log 2)` part. -/
def partC1 (a b : ℚ) : ℚ := -(imul (imul (imul (SQ2L, SQ2H) (LOG2L, LOG2H)) (Wq a, Wq b)) (encC1 a b)).2

/-- Enclosures of `cos(τ log 4)`, `sin(τ log 4)` on `[a, b]`. -/
def encCS4 (a b : ℚ) : (ℚ × ℚ) × (ℚ × ℚ) :=
  let cs4 := cosSin ((a + b) / 2 * (2 * LOG2M))
  let rad4 := (b - a) / 2 * (2 * LOG2H) + (a + b) / 2 * (1 / 10 ^ 9)
  (clamp (cs4.1.1 - rad4, cs4.1.2 + rad4), clamp (cs4.2.1 - rad4, cs4.2.2 + rad4))

/-- An enclosure of `(3/4) cos(τ log 4) + (5/2) τ sin(τ log 4)` on `[a, b]`. -/
def encP (a b : ℚ) : ℚ × ℚ :=
  let C4 := (encCS4 a b).1
  let tS := imul (a, b) (encCS4 a b).2
  (dn (3 / 4 * C4.1 + 5 / 2 * tS.1), up (3 / 4 * C4.2 + 5 / 2 * tS.2))

/-- The photon part `c (τ² + ¼)((3/4) cos(τ log 4) + (5/2) τ sin(τ log 4))`. -/
def partPh (a b : ℚ) : ℚ := (imul (imul (cC, cC) (Qq a, Qq b)) (encP a b)).1

/-- The rational lower bound of the certificate function `F` on `[a, b]`. -/
def pieceLB (a b : ℚ) : ℚ :=
  partK a b + partSech a b + partL4 a + partC1 a b + partPh a b + cosPart ((a + b) / 2) ((b - a) / 2)

/-- The checks on one piece. -/
def checkPiece (p : ℚ × ℚ) : Bool :=
  decide (0 ≤ p.1) && decide (p.1 < p.2) && decide (p.2 ≤ 20) && decide ((p.2 - p.1) / 2 * (2680647 / 500000) ≤ 1)
    && decide (0 < pieceLB p.1 p.2)

end RH.QiCheck
