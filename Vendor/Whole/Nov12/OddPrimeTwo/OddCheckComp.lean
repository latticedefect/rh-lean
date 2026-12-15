-- MOVED from intake/raw/plans_2026-11-12/odd_prime_two/check/OddCheckComp.lean@b75b7a677 (whole file, raw).
-- rh-lean's own. The rational computation of the odd-sector certificate checker (no proofs here): the transliteration
-- of `checker_proto.py`. The interval primitives (`dn`, `up`, `imul`, `clamp`, the cos/sin enclosures `cosSin`) are
-- level 4's `CheckComp` (`intake/raw/plans_2026-11-11/qi_level_four/CheckComp.lean`), verbatim; the enclosures of the
-- 29 certificate cosines come from two of them by rotation (`rot`, `encAll`). The certificate data is repeated here as
-- `certTerms` so that the chunks import only this file; `OddCheckSound` ties it to `OddCertDefs`.
import Mathlib.Data.Rat.Floor
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.List.Basic

set_option autoImplicit false

namespace RH.OddPrimeTwo.Check

/-! ## Interval primitives (level 4's `CheckComp`) -/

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

/-! ## Constants -/

def LOG2L : ℚ := 6931471803 / 10 ^ 10
def LOG2M : ℚ := 69314718055 / 10 ^ 11
def SQ2M : ℚ := 14142135624 / 10 ^ 10
/-- The rational stand-in for `√2 log 2`. -/
def RHO : ℚ := SQ2M * LOG2M
/-- `|√2 log 2 − RHO| ≤ ERHO`. -/
def ERHO : ℚ := 1 / 10 ^ 9
/-- `|log 2 − LOG2M| ≤ EL2`. -/
def EL2 : ℚ := 5 / 10 ^ 10
/-- A lower bound of `k(0)` (`k0_ge`). -/
def K0L : ℚ := -53721934738 / 10 ^ 10
/-- The margin `λ` (equal to `lam`). -/
def LAMq : ℚ := 7 / 1000
/-- The largest frequency. -/
def SMAX : ℚ := 3988457 / 1000000
/-- The number of series terms of `k`. -/
def NS : ℕ := 40

/-! ## The kernel `k` -/

/-- `termK n t` over `ℚ`. -/
def tq (n : ℕ) (t : ℚ) : ℚ :=
  1 / ((n : ℚ) + 1 / 4) - ((n : ℚ) + 1 / 4) / (((n : ℚ) + 1 / 4) ^ 2 + (t / 2) ^ 2)

def q1 (s : ℚ) : ℚ := 1 / ((4 + s) * (5 + s))
def q2 (s : ℚ) : ℚ := 1 / ((3 + s) * (4 + s) * (5 + s) * (6 + s))
def q3 (s : ℚ) : ℚ := 1 / ((2 + s) * (3 + s) * (4 + s) * (5 + s) * (6 + s) * (7 + s))
def q4 (s : ℚ) : ℚ := 1 / ((1 + s) * (2 + s) * (3 + s) * (4 + s) * (5 + s) * (6 + s) * (7 + s) * (8 + s))

/-- The sealed tail polynomial `tailLo s0 u 0` over `ℚ`. -/
def tlo (s0 u : ℚ) : ℚ :=
  u * (q1 s0 / 2 - q2 s0 / 4) - u ^ 2 * (q2 s0 / 4) + u ^ 3 * (q3 s0 / 6 - 14 * (q4 s0 / 8)) - u ^ 4 * (q4 s0 / 8)

/-- A lower bound of `k(a)`: `K0L`, `NS` rounded-down series terms, and the sealed tail polynomial. -/
def kLow (a : ℚ) : ℚ :=
  K0L + ((List.range NS).map fun n => dn (tq n a)).sum + dn (tlo ((NS : ℚ) - 19 / 4) ((a / 2) ^ 2))

/-- The `n`-th slope term `c / (4 (c² + a²/4)(c² + b²/4))`, `c = n + 1/4`. -/
def kt (n : ℕ) (a b : ℚ) : ℚ :=
  ((n : ℚ) + 1 / 4) / (4 * (((n : ℚ) + 1 / 4) ^ 2 + a ^ 2 / 4) * (((n : ℚ) + 1 / 4) ^ 2 + b ^ 2 / 4))

/-- The slope `κ` with `k(τ) ≥ k(a) + κ (τ² − a²)` on `[a, b]`. -/
def kap (a b : ℚ) : ℚ := ((List.range NS).map fun n => dn (kt n a b)).sum

/-- The `τ²` coefficient `α = k(a)⁻ − κ a² − λ`, rounded down. -/
def alph (a b : ℚ) : ℚ := dn (kLow a - kap a b * a ^ 2 - LAMq)

/-! ## The terms `(β + γ τ²) cos(τ σ)` and their cos/sin enclosures -/

/-- The smallest certificate frequency; the others are `S1 + m/10`. -/
def S1 : ℚ := 888457 / 1000000

/-- The 29 certificate terms `(d_j, e_j, m_j)`, frequency `s_j = S1 + m_j/10`. -/
def certTerms : List (ℚ × ℚ × ℕ) :=
  [(47956034 / 1000000, 407382 / 1000000, 0), (-40155556 / 1000000, -215917 / 1000000, 1),
   (-70095620 / 1000000, 0, 2), (143888572 / 1000000, 0, 3), (-210342710 / 1000000, 0, 4),
   (266091346 / 1000000, 0, 5), (-151960924 / 1000000, 0, 6), (-69386531 / 1000000, 0, 7),
   (121377562 / 1000000, 0, 8), (-67417608 / 1000000, 0, 10), (46243246 / 1000000, 0, 11),
   (-36698830 / 1000000, 0, 12), (1529324 / 1000000, 0, 13), (95127357 / 1000000, 0, 14),
   (-135928391 / 1000000, 0, 15), (66158506 / 1000000, 0, 16), (-3309321 / 1000000, 0, 19),
   (-11962296 / 1000000, 0, 20), (5411131 / 1000000, 0, 21), (7250685 / 1000000, 0, 22),
   (19263504 / 1000000, 0, 23), (-68198058 / 1000000, 0, 24), (99323622 / 1000000, 0, 25),
   (-114120834 / 1000000, 0, 26), (122837407 / 1000000, 0, 27), (-111688458 / 1000000, 0, 28),
   (75130380 / 1000000, 0, 29), (-33101665 / 1000000, 0, 30), (7078851 / 1000000, 13524 / 1000000, 31)]

/-- One rotation: enclosures of `cos(θ + δ)`, `sin(θ + δ)` from those of `θ` and `δ`. -/
def rot (A B : (ℚ × ℚ) × (ℚ × ℚ)) : (ℚ × ℚ) × (ℚ × ℚ) :=
  let cc := imul A.1 B.1; let ss := imul A.2 B.2; let sc := imul A.2 B.1; let cs := imul A.1 B.2
  (clamp (dn (cc.1 - ss.2), up (cc.2 - ss.1)), clamp (dn (sc.1 + cs.1), up (sc.2 + cs.2)))

/-- The enclosures of `θ, θ + δ, …, θ + n δ`. -/
def encList : ℕ → (ℚ × ℚ) × (ℚ × ℚ) → (ℚ × ℚ) × (ℚ × ℚ) → List ((ℚ × ℚ) × (ℚ × ℚ))
  | 0, A, _ => [A]
  | n + 1, A, B => A :: encList n (rot A B) B

/-- The enclosures of `cos(t (S1 + m/10))`, `sin(t (S1 + m/10))` for `m = 0, …, 31`. -/
def encAll (t : ℚ) : List ((ℚ × ℚ) × (ℚ × ℚ)) := encList 31 (cosSin (t * S1)) (cosSin (t / 10))

/-- The trivial enclosure. -/
def encTop : (ℚ × ℚ) × (ℚ × ℚ) := ((-1, 1), (-1, 1))

/-- The terms at centre `t`: `(β, γ, σ, enclosure of cos(tσ), sin(tσ))`; first the prime term (`β = 0`, `γ = −RHO`,
`σ = LOG2M`), then the certificate terms. -/
def pTerms (t : ℚ) : List (ℚ × ℚ × ℚ × ((ℚ × ℚ) × (ℚ × ℚ))) :=
  (0, -RHO, LOG2M, cosSin (t * LOG2M)) ::
    certTerms.map fun c => (c.1, c.2.1, S1 + (c.2.2 : ℚ) / 10, (encAll t).getD c.2.2 encTop)

/-- The `C = cos(tσ)` coefficients of `(β + γ (t+u)²)(C (1 − y²/2 + y⁴/24) − S (y − y³/6))`, `y = σ u`, by power of `u`. -/
def xk (t : ℚ) (tm : ℚ × ℚ × ℚ × ((ℚ × ℚ) × (ℚ × ℚ))) (k : ℕ) : ℚ :=
  let p := tm.1 + tm.2.1 * t ^ 2; let q := 2 * tm.2.1 * t; let w := tm.2.1; let σ := tm.2.2.1
  match k with
  | 0 => p
  | 1 => q
  | 2 => -(p * σ ^ 2 / 2) + w
  | 3 => -(q * σ ^ 2 / 2)
  | 4 => p * σ ^ 4 / 24 - w * σ ^ 2 / 2
  | 5 => q * σ ^ 4 / 24
  | 6 => w * σ ^ 4 / 24
  | _ => 0

/-- The `S = sin(tσ)` coefficients, by power of `u`. -/
def yk (t : ℚ) (tm : ℚ × ℚ × ℚ × ((ℚ × ℚ) × (ℚ × ℚ))) (k : ℕ) : ℚ :=
  let p := tm.1 + tm.2.1 * t ^ 2; let q := 2 * tm.2.1 * t; let w := tm.2.1; let σ := tm.2.2.1
  match k with
  | 1 => -(p * σ)
  | 2 => -(q * σ)
  | 3 => p * σ ^ 3 / 6 - w * σ
  | 4 => q * σ ^ 3 / 6
  | 5 => w * σ ^ 3 / 6
  | _ => 0

/-- The least value of `x c` for `c ∈ I`. -/
def loM (x : ℚ) (I : ℚ × ℚ) : ℚ := if 0 ≤ x then x * I.1 else x * I.2
/-- The largest value of `x c` for `c ∈ I`. -/
def hiM (x : ℚ) (I : ℚ × ℚ) : ℚ := if 0 ≤ x then x * I.2 else x * I.1
/-- `max |I.1| |I.2|`. -/
def mx (I : ℚ × ℚ) : ℚ := max |I.1| |I.2|

/-- Lower end of the `u^k` coefficient of one term. -/
def cLo (k : ℕ) (t : ℚ) (tm : ℚ × ℚ × ℚ × ((ℚ × ℚ) × (ℚ × ℚ))) : ℚ :=
  dn (loM (xk t tm k) tm.2.2.2.1 + loM (yk t tm k) tm.2.2.2.2)
/-- Upper end of the `u^k` coefficient of one term. -/
def cHi (k : ℕ) (t : ℚ) (tm : ℚ × ℚ × ℚ × ((ℚ × ℚ) × (ℚ × ℚ))) : ℚ :=
  up (hiM (xk t tm k) tm.2.2.2.1 + hiM (yk t tm k) tm.2.2.2.2)
/-- The Taylor remainder of one term on `|u| ≤ r`, `|τ| ≤ b`. -/
def remT (r b : ℚ) (tm : ℚ × ℚ × ℚ × ((ℚ × ℚ) × (ℚ × ℚ))) : ℚ :=
  up ((|tm.1| + |tm.2.1| * b ^ 2) * (mx tm.2.2.2.1 * (r * tm.2.2.1) ^ 6 / 600
    + mx tm.2.2.2.2 * (r * tm.2.2.1) ^ 5 / 100))

/-- The `u^k` coefficient of `α (t+u)² + κ (t+u)⁴`. -/
def polyK (al ka t : ℚ) (k : ℕ) : ℚ :=
  match k with
  | 0 => al * t ^ 2 + ka * t ^ 4
  | 1 => 2 * al * t + 4 * ka * t ^ 3
  | 2 => al + 6 * ka * t ^ 2
  | 3 => 4 * ka * t
  | 4 => ka
  | _ => 0

/-- Lower end of the `u^k` coefficient of the whole lower bound on the piece `[a, b]`. -/
def Lo (a b : ℚ) (k : ℕ) : ℚ :=
  polyK (alph a b) (kap a b) ((a + b) / 2) k + ((pTerms ((a + b) / 2)).map (cLo k ((a + b) / 2))).sum
/-- Upper end of the `u^k` coefficient. -/
def Hi (a b : ℚ) (k : ℕ) : ℚ :=
  polyK (alph a b) (kap a b) ((a + b) / 2) k + ((pTerms ((a + b) / 2)).map (cHi k ((a + b) / 2))).sum
/-- `max |Lo| |Hi|`. -/
def Mk (a b : ℚ) (k : ℕ) : ℚ := max |Lo a b k| |Hi a b k|

/-- The least value of `L₂ v² − M₁ v` on `0 ≤ v ≤ r`. -/
def qmin (M1 L2 r : ℚ) : ℚ := if 0 < L2 ∧ M1 ≤ 2 * L2 * r then -(M1 ^ 2 / (4 * L2)) else L2 * r ^ 2 - M1 * r

/-- The error of replacing `√2 log 2` by `RHO` and `log 2` by `LOG2M` in the prime term, for `|τ| ≤ b`. -/
def epsP (b : ℚ) : ℚ := b ^ 2 * ERHO + RHO * b ^ 3 * EL2

/-- The rational lower bound of the certificate function on `[a, b]`. -/
def pieceLB (a b : ℚ) : ℚ :=
  let r := (b - a) / 2
  Lo a b 0 + qmin (Mk a b 1) (Lo a b 2) r
    - (Mk a b 3 * r ^ 3 + Mk a b 4 * r ^ 4 + Mk a b 5 * r ^ 5 + Mk a b 6 * r ^ 6)
    - ((pTerms ((a + b) / 2)).map (remT r b)).sum - epsP b

/-- The checks on one piece. -/
def checkPiece (p : ℚ × ℚ) : Bool :=
  decide (0 ≤ p.1) && decide (p.1 < p.2) && decide ((p.2 - p.1) / 2 * SMAX ≤ 1) && decide (0 < pieceLB p.1 p.2)

end RH.OddPrimeTwo.Check
