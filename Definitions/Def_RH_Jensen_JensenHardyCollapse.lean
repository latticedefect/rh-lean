-- GENERATED definitions from intake/raw/plans_2026-11-05/dimension_collapse/JensenHardyCollapse.lean@60ba0859 (lines 1-2648, 2668-2672, 2730-2788; commit 60ba0859, the Jensen-polynomial / Turan route and Hardy wired into the dimension collapse (lines 2649-2667, the three open declarations, and 2673-2729, the copy of the DimensionCollapse module, are cut)) :: RH.Plans.Hammer.JensenClosed.RH.Jensen.phiTerm, RH.Plans.Hammer.JensenClosed.RH.Jensen.b, RH.Plans.Hammer.JensenClosed.RH.Jensen.γ, RH.Plans.Hammer.JensenClosed.RH.Jensen.jensenPoly, RH.Plans.Hammer.JensenClosed.RH.Jensen.Hyperbolic, RH.Plans.Hammer.JensenClosed.RH.Jensen.jw, RH.Plans.Hammer.JensenClosed.RH.Jensen.jensenApprox, RH.Plans.Hammer.JensenClosed.RH.Jensen.jensenErr, RH.Plans.Hammer.JensenClosed.RH.Jensen.mom, RH.Plans.Hammer.JensenClosed.RH.Jensen.phiTermD, RH.Plans.Hammer.JensenClosed.RH.Jensen.PhiLogConcave, RH.Plans.Hammer.JensenClosed.RH.Jensen.LC.pl, RH.Plans.Hammer.JensenClosed.RH.Jensen.LC.plD, RH.Plans.Hammer.JensenClosed.RH.Jensen.LC.absL, RH.Plans.Hammer.JensenClosed.RH.Jensen.LC.plUp, RH.Plans.Hammer.JensenClosed.RH.Jensen.LC.gT, RH.Plans.Hammer.JensenClosed.RH.Jensen.LC.gS, RH.Plans.Hammer.JensenClosed.RH.Jensen.LC.cs, RH.Plans.Hammer.JensenClosed.RH.Jensen.LC.S, RH.Plans.Hammer.JensenClosed.RH.Jensen.LC.Yv, RH.Plans.Hammer.JensenClosed.RH.Jensen.LC.Kf, RH.Plans.Hammer.JensenClosed.RH.Jensen.LC.fN, RH.Plans.Hammer.JensenClosed.RH.Jensen.LC.Dfun, RH.Plans.Hammer.JensenClosed.RH.Jensen.LC.b1f, RH.Plans.Hammer.JensenClosed.RH.Jensen.LC.r0f, RH.Plans.Hammer.JensenClosed.RH.Jensen.LC.r1f, RH.Plans.Hammer.JensenClosed.RH.Jensen.LC.r2f, RH.Plans.Hammer.JensenClosed.RH.Jensen.LC.pa2f, RH.Plans.Hammer.JensenClosed.RH.Jensen.LC.K1f, RH.Plans.Hammer.JensenClosed.RH.Jensen.LC.K2f, RH.Plans.Hammer.JensenClosed.RH.Jensen.LC.Pf, RH.Plans.Hammer.JensenClosed.RH.Jensen.LC.Tf, RH.Plans.Hammer.JensenClosed.RH.Jensen.LC.Rf, RH.Plans.Hammer.JensenClosed.RH.Jensen.LC.a2f, RH.Plans.Hammer.JensenClosed.RH.Jensen.LC.u1, RH.Plans.Hammer.JensenClosed.RH.Jensen.LC.Chain, RH.Plans.Hammer.JensenClosed.RH.Jensen.LC.sUp, RH.Plans.Hammer.JensenClosed.RH.Jensen.LC.sLo, RH.Plans.Hammer.JensenClosed.RH.Jensen.LC.cb, RH.Plans.Hammer.JensenClosed.RH.Jensen.Rpk
-- (intake copy intake/raw/plans_2026-11-05/dimension_collapse/JensenHardyCollapse.lean; laid out at the pin as module Plans.Nov05.JensenHardyCollapse = config preamble + lines 1-2648, 2668-2672, 2730-2788 of the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit38 (Stage 2 spans; namespaces `RH.Plans.Hammer` -> `RH.Hammer`, `RH.Plans.DoorDeBruijn` -> `RH.DoorDeBruijn`).
-- Do not edit; frozen at Gate A.
import Definitions.Def_RH_Thesis_Polya
import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.Algebra.Hom
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Algebra.Order.Ring.Unbundled.Rat
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Finset.Range
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Defs
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Interval.Set.Defs
import Mathlib.Order.Monotone.Defs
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
import Mathlib.Topology.Algebra.InfiniteSum.Defs
import Mathlib.Topology.Algebra.InfiniteSum.SummationFilter
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs

namespace RH.Hammer.JensenClosed.RH.Jensen

section
open Complex Filter Topology MeasureTheory
open RH.Thesis.Polya

/-- The `n`-th term of Pólya's kernel (the summand of the frozen `Phi`). -/
noncomputable def phiTerm (u : ℝ) (n : ℕ) : ℝ :=
  (2 * Real.pi ^ 2 * (n : ℝ) ^ 4 * Real.exp (9 * u / 2)
      - 3 * Real.pi * (n : ℝ) ^ 2 * Real.exp (5 * u / 2)) *
    Real.exp (-(Real.pi * (n : ℝ) ^ 2 * Real.exp (2 * u)))

end

end RH.Hammer.JensenClosed.RH.Jensen

namespace RH.Hammer.JensenClosed.RH.Jensen

section
open Complex Filter Topology MeasureTheory
open RH.Thesis.Polya

/-- The moments of Pólya's kernel, `b m = ∫_0^∞ u^{2m} Φ(u) du`. -/
noncomputable def b (m : ℕ) : ℝ := ∫ u in Set.Ioi (0 : ℝ), u ^ (2 * m) * Phi u

end

end RH.Hammer.JensenClosed.RH.Jensen

namespace RH.Hammer.JensenClosed.RH.Jensen

section
open Complex Filter Topology MeasureTheory
open RH.Thesis.Polya

/-- The Jensen-normalised Taylor coefficients: `γ(m) = 4 b(m) m! / (2m)!`, so that `Ξ(z) = Σ γ(m) (-z²)^m / m!`
(this is the `γ` of Griffin–Ono–Rolen–Zagier, `ξ(1/2 + z) = Σ γ(m) z^{2m}/m!`). -/
noncomputable def γ (m : ℕ) : ℝ := 4 * b m * m.factorial / (2 * m).factorial

end

end RH.Hammer.JensenClosed.RH.Jensen

namespace RH.Hammer.JensenClosed.RH.Jensen

section
open Complex Filter Topology MeasureTheory
open RH.Thesis.Polya

open Polynomial in
/-- The Jensen polynomial of degree `d` and shift `n` of `Ξ`: `J^{d,n}(X) = Σ_{j=0}^{d} C(d,j) γ(n+j) X^j`. -/
noncomputable def jensenPoly (d n : ℕ) : ℝ[X] :=
  ∑ j ∈ Finset.range (d + 1), Polynomial.C ((d.choose j : ℝ) * γ (n + j)) * Polynomial.X ^ j

end

end RH.Hammer.JensenClosed.RH.Jensen

namespace RH.Hammer.JensenClosed.RH.Jensen

section
open Complex Filter Topology MeasureTheory
open RH.Thesis.Polya

/-- A real polynomial is *hyperbolic* when all its complex zeros are real. -/
def Hyperbolic (p : Polynomial ℝ) : Prop := ∀ z : ℂ, Polynomial.aeval z p = 0 → z.im = 0

end

end RH.Hammer.JensenClosed.RH.Jensen

namespace RH.Hammer.JensenClosed.RH.Jensen

section
open Complex Filter Topology MeasureTheory
open RH.Thesis.Polya

/-- The scaled binomial weight `C(d,j)/d^j`. -/
noncomputable def jw (d j : ℕ) : ℝ := (d.choose j : ℝ) * (1 / (d : ℝ)) ^ j

end

end RH.Hammer.JensenClosed.RH.Jensen

namespace RH.Hammer.JensenClosed.RH.Jensen

section
open Complex Filter Topology MeasureTheory
open RH.Thesis.Polya

/-- The `d`-th Jensen approximant `G d z = Σ_j C(d,j)/d^j γ(j) (-z²)^j = J^{d,0}(-z²/d)`. -/
noncomputable def jensenApprox (d : ℕ) (z : ℂ) : ℂ :=
  ∑ j ∈ Finset.range (d + 1), ((jw d j * γ j : ℝ) : ℂ) * (-z ^ 2) ^ j

end

end RH.Hammer.JensenClosed.RH.Jensen

namespace RH.Hammer.JensenClosed.RH.Jensen

section
open Complex Filter Topology MeasureTheory
open RH.Thesis.Polya

/-- The uniform error bound `E d R = Σ_j (1/j! - C(d,j)/d^j) γ(j) R^{2j}`. -/
noncomputable def jensenErr (d : ℕ) (R : ℝ) : ℝ :=
  ∑' j : ℕ, (1 / (j.factorial : ℝ) - jw d j) * γ j * (R ^ 2) ^ j

end

end RH.Hammer.JensenClosed.RH.Jensen

namespace RH.Hammer.JensenClosed.RH.Jensen

section
open Complex Filter Topology MeasureTheory
open RH.Thesis.Polya
variable (f : ℝ → ℝ)

/-- The even moments of a kernel on `(0, ∞)`. -/
noncomputable def mom (k : ℕ) : ℝ := ∫ t in Set.Ioi (0 : ℝ), t ^ (2 * k) * f t

end

end RH.Hammer.JensenClosed.RH.Jensen

namespace RH.Hammer.JensenClosed.RH.Jensen

section
open Complex Filter Topology MeasureTheory
open RH.Thesis.Polya

/-- The derivative of the `n`-th term:
`(15π²n⁴e^{9u/2} − (15/2)πn²e^{5u/2} − 4π³n⁶e^{13u/2}) e^{−πn²e^{2u}}`. -/
noncomputable def phiTermD (u : ℝ) (n : ℕ) : ℝ :=
  (15 * Real.pi ^ 2 * (n : ℝ) ^ 4 * Real.exp (9 * u / 2)
      - 15 / 2 * Real.pi * (n : ℝ) ^ 2 * Real.exp (5 * u / 2)
      - 4 * Real.pi ^ 3 * (n : ℝ) ^ 6 * Real.exp (13 * u / 2)) *
    Real.exp (-(Real.pi * (n : ℝ) ^ 2 * Real.exp (2 * u)))

end

end RH.Hammer.JensenClosed.RH.Jensen

namespace RH.Hammer.JensenClosed.RH.Jensen

section
open Complex Filter Topology MeasureTheory
open RH.Thesis.Polya

/-- **The one analytic input of the Turán route**: `q(t) = −Φ'(t)/(t Φ(t))` is monotone on `(0, ∞)`, equivalently
`s ↦ log Φ(√s)` is concave on `(0, ∞)`, equivalently `t Φ Φ'' − t Φ'² − Φ Φ' ≤ 0` there.  (A property of `Φ` alone; it is
not RH-strength.  Numerically `q` rises from `≈ 18.73` at `0⁺` to `≈ 41.8` at `t = 1`; see NOTES.md.) -/
def PhiLogConcave : Prop := MonotoneOn (fun t => -deriv Phi t / (t * Phi t)) (Set.Ioi 0)

end

end RH.Hammer.JensenClosed.RH.Jensen

namespace RH.Hammer.JensenClosed.RH.Jensen.LC

section
open Complex Filter Topology MeasureTheory
open RH.Thesis.Polya
open Filter Topology

/-- `pl [c₀, c₁, …] y = c₀ + c₁ y + c₂ y² + …` (Horner). -/
noncomputable def pl : List ℝ → ℝ → ℝ
  | [], _ => 0
  | c :: cs, y => c + y * pl cs y

end

end RH.Hammer.JensenClosed.RH.Jensen.LC

namespace RH.Hammer.JensenClosed.RH.Jensen.LC

section
open Complex Filter Topology MeasureTheory
open RH.Thesis.Polya
open Filter Topology

/-- The derivative of `pl cs`. -/
noncomputable def plD : List ℝ → ℝ → ℝ
  | [], _ => 0
  | _ :: cs, y => pl cs y + y * plD cs y

end

end RH.Hammer.JensenClosed.RH.Jensen.LC

namespace RH.Hammer.JensenClosed.RH.Jensen.LC

section
open Complex Filter Topology MeasureTheory
open RH.Thesis.Polya
open Filter Topology

/-- The absolute-value polynomial. -/
def absL (cs : List ℝ) : List ℝ := cs.map abs

end

end RH.Hammer.JensenClosed.RH.Jensen.LC

namespace RH.Hammer.JensenClosed.RH.Jensen.LC

section
open Complex Filter Topology MeasureTheory
open RH.Thesis.Polya
open Filter Topology

/-- An upper bound for `pl cs s` on `0 ≤ s ≤ w` (Horner with sign tracking). -/
noncomputable def plUp : List ℝ → ℝ → ℝ
  | [], _ => 0
  | c :: cs, w => c + max 0 (w * plUp cs w)

end

end RH.Hammer.JensenClosed.RH.Jensen.LC

namespace RH.Hammer.JensenClosed.RH.Jensen.LC

section
open Complex Filter Topology MeasureTheory
open RH.Thesis.Polya
open Filter Topology

/-- The generic term. -/
noncomputable def gT (p : ℝ → ℝ) (u : ℝ) (n : ℕ) : ℝ :=
  Real.pi * (n : ℝ) ^ 2 * Real.exp (5 * u / 2) * p (Real.pi * (n : ℝ) ^ 2 * Real.exp (2 * u)) *
    Real.exp (-(Real.pi * (n : ℝ) ^ 2 * Real.exp (2 * u)))

end

end RH.Hammer.JensenClosed.RH.Jensen.LC

namespace RH.Hammer.JensenClosed.RH.Jensen.LC

section
open Complex Filter Topology MeasureTheory
open RH.Thesis.Polya
open Filter Topology

/-- The generic series. -/
noncomputable def gS (p : ℝ → ℝ) (u : ℝ) : ℝ := ∑' n, gT p u n

end

end RH.Hammer.JensenClosed.RH.Jensen.LC

namespace RH.Hammer.JensenClosed.RH.Jensen.LC

section
open Complex Filter Topology MeasureTheory
open RH.Thesis.Polya
open Filter Topology

/-- The coefficient lists of `p₀ … p₆`, where `p₀ = 2y − 3` and `p_{k+1} = (5/2) p_k + 2y (p_k' − p_k)`. -/
noncomputable def cs : ℕ → List ℝ
  | 0 => [-3, 2]
  | 1 => [-15 / 2, 15, -4]
  | 2 => [-75 / 4, 165 / 2, -56, 8]
  | 3 => [-375 / 8, 1635 / 4, -529, 180, -16]
  | 4 => [-1875 / 16, 15465 / 8, -4256, 2588, -528, 32]
  | 5 => [-9375 / 32, 142935 / 16, -126121 / 4, 30510, -10720, 1456, -64]
  | 6 => [-46875 / 64, 1305165 / 32, -445627 / 2, 644791 / 2, -173580, 39640, -3840, 128]
  | _ => []

end

end RH.Hammer.JensenClosed.RH.Jensen.LC

namespace RH.Hammer.JensenClosed.RH.Jensen.LC

section
open Complex Filter Topology MeasureTheory
open RH.Thesis.Polya
open Filter Topology

/-- `S k = Φ^{(k)}` as a series. -/
noncomputable def S (k : ℕ) (u : ℝ) : ℝ := gS (pl (cs k)) u

end

end RH.Hammer.JensenClosed.RH.Jensen.LC

namespace RH.Hammer.JensenClosed.RH.Jensen.LC

section
open Complex Filter Topology MeasureTheory
open RH.Thesis.Polya
open Filter Topology

/-- `y = π e^{2u}`. -/
noncomputable def Yv (u : ℝ) : ℝ := Real.pi * Real.exp (2 * u)

end

end RH.Hammer.JensenClosed.RH.Jensen.LC

namespace RH.Hammer.JensenClosed.RH.Jensen.LC

section
open Complex Filter Topology MeasureTheory
open RH.Thesis.Polya
open Filter Topology

/-- The common factor `K = π e^{5u/2} e^{−y}`. -/
noncomputable def Kf (u : ℝ) : ℝ := Real.pi * Real.exp (5 * u / 2) * Real.exp (-Yv u)

end

end RH.Hammer.JensenClosed.RH.Jensen.LC

namespace RH.Hammer.JensenClosed.RH.Jensen.LC

section
open Complex Filter Topology MeasureTheory
open RH.Thesis.Polya
open Filter Topology

/-- The normalised term `n² p(n² y) e^{−(n²−1) y}`. -/
noncomputable def fN (p : ℝ → ℝ) (y : ℝ) (n : ℕ) : ℝ :=
  (n : ℝ) ^ 2 * p ((n : ℝ) ^ 2 * y) * Real.exp (-(((n : ℝ) ^ 2 - 1) * y))

end

end RH.Hammer.JensenClosed.RH.Jensen.LC

namespace RH.Hammer.JensenClosed.RH.Jensen.LC

section
open Complex Filter Topology MeasureTheory
open RH.Thesis.Polya
open Filter Topology

/-- `D(t) = t Φ Φ'' − t Φ'² − Φ Φ'`. -/
noncomputable def Dfun (t : ℝ) : ℝ := t * S 0 t * S 2 t - t * S 1 t ^ 2 - S 0 t * S 1 t

end

end RH.Hammer.JensenClosed.RH.Jensen.LC

namespace RH.Hammer.JensenClosed.RH.Jensen.LC

section
open Complex Filter Topology MeasureTheory
open RH.Thesis.Polya
open Filter Topology

/-- The explicit polynomials of the large-`t` certificate. -/
noncomputable def b1f (y : ℝ) : ℝ := 4 * y ^ 2 - 15 * y + 15 / 2

end

end RH.Hammer.JensenClosed.RH.Jensen.LC

namespace RH.Hammer.JensenClosed.RH.Jensen.LC

section
open Complex Filter Topology MeasureTheory
open RH.Thesis.Polya
open Filter Topology

noncomputable def r0f (y : ℝ) : ℝ := 4000 / 999 * (3 + 8 * y)

end

end RH.Hammer.JensenClosed.RH.Jensen.LC

namespace RH.Hammer.JensenClosed.RH.Jensen.LC

section
open Complex Filter Topology MeasureTheory
open RH.Thesis.Polya
open Filter Topology

noncomputable def r1f (y : ℝ) : ℝ := 4000 / 999 * (15 / 2 + 60 * y + 64 * y ^ 2)

end

end RH.Hammer.JensenClosed.RH.Jensen.LC

namespace RH.Hammer.JensenClosed.RH.Jensen.LC

section
open Complex Filter Topology MeasureTheory
open RH.Thesis.Polya
open Filter Topology

noncomputable def r2f (y : ℝ) : ℝ := 4000 / 999 * (75 / 4 + 330 * y + 896 * y ^ 2 + 512 * y ^ 3)

end

end RH.Hammer.JensenClosed.RH.Jensen.LC

namespace RH.Hammer.JensenClosed.RH.Jensen.LC

section
open Complex Filter Topology MeasureTheory
open RH.Thesis.Polya
open Filter Topology

noncomputable def pa2f (y : ℝ) : ℝ := 75 / 4 + 165 / 2 * y + 56 * y ^ 2 + 8 * y ^ 3

end

end RH.Hammer.JensenClosed.RH.Jensen.LC

namespace RH.Hammer.JensenClosed.RH.Jensen.LC

section
open Complex Filter Topology MeasureTheory
open RH.Thesis.Polya
open Filter Topology

noncomputable def K1f (y : ℝ) : ℝ :=
  (y - 3.141592) * (2 * b1f y * r1f y + (2 * y - 3) * r2f y + pa2f y * r0f y) +
    (y + 3.141593) * ((2 * y - 3) * r1f y + b1f y * r0f y)

end

end RH.Hammer.JensenClosed.RH.Jensen.LC

namespace RH.Hammer.JensenClosed.RH.Jensen.LC

section
open Complex Filter Topology MeasureTheory
open RH.Thesis.Polya
open Filter Topology

noncomputable def K2f (y : ℝ) : ℝ := (y - 3.141592) * (r0f y * r2f y) + (y + 3.141593) * (r0f y * r1f y)

end

end RH.Hammer.JensenClosed.RH.Jensen.LC

namespace RH.Hammer.JensenClosed.RH.Jensen.LC

section
open Complex Filter Topology MeasureTheory
open RH.Thesis.Polya
open Filter Topology

noncomputable def Pf (y : ℝ) : ℝ :=
  (y - 3.141593) * (16 * y ^ 3 - 48 * y ^ 2 + 60 * y) - (y + 3.141593) * ((2 * y - 3) * b1f y)

end

end RH.Hammer.JensenClosed.RH.Jensen.LC

namespace RH.Hammer.JensenClosed.RH.Jensen.LC

section
open Complex Filter Topology MeasureTheory
open RH.Thesis.Polya
open Filter Topology

noncomputable def Tf (x : ℝ) : ℝ := ∑ i ∈ Finset.range 12, x ^ i / (i.factorial : ℝ)

end

end RH.Hammer.JensenClosed.RH.Jensen.LC

namespace RH.Hammer.JensenClosed.RH.Jensen.LC

section
open Complex Filter Topology MeasureTheory
open RH.Thesis.Polya
open Filter Topology

noncomputable def Rf (y : ℝ) : ℝ := Pf y * Tf (3 * y) - K1f y - 2310611 / 1000000000000 * K2f y

end

end RH.Hammer.JensenClosed.RH.Jensen.LC

namespace RH.Hammer.JensenClosed.RH.Jensen.LC

section
open Complex Filter Topology MeasureTheory
open RH.Thesis.Polya
open Filter Topology

noncomputable def a2f (y : ℝ) : ℝ := 8 * y ^ 3 - 56 * y ^ 2 + 165 / 2 * y - 75 / 4

end

end RH.Hammer.JensenClosed.RH.Jensen.LC

namespace RH.Hammer.JensenClosed.RH.Jensen.LC

section
open Complex Filter Topology MeasureTheory
open RH.Thesis.Polya
open Filter Topology

/-- The cut. -/
noncomputable def u1 : ℝ := 4 / 25

end

end RH.Hammer.JensenClosed.RH.Jensen.LC

namespace RH.Hammer.JensenClosed.RH.Jensen.LC

section
open Complex Filter Topology MeasureTheory
open RH.Thesis.Polya
open Filter Topology

/-- The sign chain on `[0, u1]`, from `S 6 ≤ 0` there and `S 4 u1 > 0`, `S 2 u1 < 0`. -/
structure Chain : Prop where
  S0_anti : AntitoneOn (S 0) (Set.Icc 0 u1)
  S1_nonpos : ∀ x ∈ Set.Icc 0 u1, S 1 x ≤ 0
  S3_nonneg : ∀ x ∈ Set.Icc 0 u1, 0 ≤ S 3 x
  S4_le : ∀ x ∈ Set.Icc 0 u1, S 4 x ≤ S 4 0
  S5_nonpos : ∀ x ∈ Set.Icc 0 u1, S 5 x ≤ 0

end

end RH.Hammer.JensenClosed.RH.Jensen.LC

namespace RH.Hammer.JensenClosed.RH.Jensen.LC

section
open Complex Filter Topology MeasureTheory
open RH.Thesis.Polya
open Filter Topology

/-- The upper end of the `σ` enclosure. -/
noncomputable def sUp (c : List ℝ) (ylo yhi Xlo Xhi : ℝ) : ℝ :=
  (pl c ylo + (yhi - ylo) * plD (absL c) yhi) +
    4 * max ((pl c (4 * ylo) + (4 * yhi - 4 * ylo) * plD (absL c) (4 * yhi)) * Xlo ^ 3)
      ((pl c (4 * ylo) + (4 * yhi - 4 * ylo) * plD (absL c) (4 * yhi)) * Xhi ^ 3) +
    18 * pl (absL c) (9 * yhi) * Xhi ^ 8

end

end RH.Hammer.JensenClosed.RH.Jensen.LC

namespace RH.Hammer.JensenClosed.RH.Jensen.LC

section
open Complex Filter Topology MeasureTheory
open RH.Thesis.Polya
open Filter Topology

/-- The lower end of the `σ` enclosure. -/
noncomputable def sLo (c : List ℝ) (ylo yhi Xlo Xhi : ℝ) : ℝ :=
  (pl c ylo - (yhi - ylo) * plD (absL c) yhi) +
    4 * min ((pl c (4 * ylo) - (4 * yhi - 4 * ylo) * plD (absL c) (4 * yhi)) * Xlo ^ 3)
      ((pl c (4 * ylo) - (4 * yhi - 4 * ylo) * plD (absL c) (4 * yhi)) * Xhi ^ 3) -
    18 * pl (absL c) (9 * yhi) * Xhi ^ 8

end

end RH.Hammer.JensenClosed.RH.Jensen.LC

namespace RH.Hammer.JensenClosed.RH.Jensen.LC

section
open Complex Filter Topology MeasureTheory
open RH.Thesis.Polya
open Filter Topology

/-- The list of `a p₂ − p₁`. -/
noncomputable def cb (a : ℝ) : List ℝ := [-75 / 4 * a + 15 / 2, 165 / 2 * a - 15, -56 * a + 4, 8 * a]

end

end RH.Hammer.JensenClosed.RH.Jensen.LC

namespace RH.Hammer.JensenClosed.RH.Jensen

section
open Complex Filter Topology MeasureTheory
open RH.Thesis.Polya

/-- **The prime packet over the free packet**: `R(s) = Φ(√s) e^{s}`. -/
noncomputable def Rpk (s : ℝ) : ℝ := Phi (s ^ (1 / 2 : ℝ)) * Real.exp s

end

end RH.Hammer.JensenClosed.RH.Jensen
