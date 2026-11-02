-- GENERATED definitions from intake/raw/plans_2026-11-02/arch_enclosure/ArchEnclosure.lean@63c5216e (whole file except lines 642-685, the Band namespace's pasted copy of BandHM's definitions; commit 63c5216e, the certified archimedean-kernel enclosure) :: RH.ArchEnclosure.Q1, RH.ArchEnclosure.Q2, RH.ArchEnclosure.Q3, RH.ArchEnclosure.Q4, RH.ArchEnclosure.eTerm, RH.ArchEnclosure.tailLo, RH.ArchEnclosure.tailHi, RH.ArchEnclosure.uTop, RH.ArchEnclosure.vOf, RH.ArchEnclosure.headE, RH.ArchEnclosure.N0, RH.ArchEnclosure.lowerK, RH.ArchEnclosure.upperK, RH.ArchEnclosure.Band.ell, RH.ArchEnclosure.Band.ellUp
-- (intake copy intake/raw/plans_2026-11-02/arch_enclosure/ArchEnclosure.lean; laid out at the pin as module Plans.Nov02.ArchEnclosure = config preamble + lines 1-641, 686-854 of the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit28 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Range
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Real.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Defs
import Mathlib.Order.Filter.Basic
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
import Mathlib.Topology.Defs.Filter

namespace RH.ArchEnclosure

section
open Filter Topology

noncomputable def Q1 (s : ℝ) : ℝ := 1 / ((4 + s) * (5 + s))

end

end RH.ArchEnclosure

namespace RH.ArchEnclosure

section
open Filter Topology

noncomputable def Q2 (s : ℝ) : ℝ := 1 / ((3 + s) * (4 + s) * (5 + s) * (6 + s))

end

end RH.ArchEnclosure

namespace RH.ArchEnclosure

section
open Filter Topology

noncomputable def Q3 (s : ℝ) : ℝ := 1 / ((2 + s) * (3 + s) * (4 + s) * (5 + s) * (6 + s) * (7 + s))

end

end RH.ArchEnclosure

namespace RH.ArchEnclosure

section
open Filter Topology

noncomputable def Q4 (s : ℝ) : ℝ :=
  1 / ((1 + s) * (2 + s) * (3 + s) * (4 + s) * (5 + s) * (6 + s) * (7 + s) * (8 + s))

end

end RH.ArchEnclosure

namespace RH.ArchEnclosure

section
open Filter Topology

/-- `e_n(u,v) = A/(A²+v) - A/(A²+u)`, `A = n + 1/4` (`= termK n 45 - termK n τ` for `u = (45/2)²`, `v = (τ/2)²`). -/
noncomputable def eTerm (u v : ℝ) (n : ℕ) : ℝ :=
  ((n : ℝ) + 1 / 4) / (((n : ℝ) + 1 / 4) ^ 2 + v) - ((n : ℝ) + 1 / 4) / (((n : ℝ) + 1 / 4) ^ 2 + u)

end

end RH.ArchEnclosure

namespace RH.ArchEnclosure

section
open Filter Topology

/-- lower/upper tail polynomials (in `v`, with `u` the top value). -/
noncomputable def tailLo (s0 u v : ℝ) : ℝ :=
  (u - v) * (Q1 s0 / 2 - Q2 s0 / 4) - (u ^ 2 - v ^ 2) * (Q2 s0 / 4)
    + (u ^ 3 - v ^ 3) * (Q3 s0 / 6 - 14 * (Q4 s0 / 8)) - u ^ 4 * (Q4 s0 / 8)

end

end RH.ArchEnclosure

namespace RH.ArchEnclosure

section
open Filter Topology

noncomputable def tailHi (s0 u v : ℝ) : ℝ :=
  (u - v) * (Q1 s0 / 2 - Q2 s0 / 4 + 5 * (Q3 s0 / 6)) - (u ^ 2 - v ^ 2) * (Q2 s0 / 4 - 5 * (Q3 s0 / 6))
    + (u ^ 3 - v ^ 3) * (Q3 s0 / 6) + v ^ 4 * (Q4 s0 / 8)

end

end RH.ArchEnclosure

namespace RH.ArchEnclosure

section
open Filter Topology

/-- the top value `u = (45/2)²` and the variable `v = (τ/2)²`. -/
noncomputable def uTop : ℝ := (45 / 2) ^ 2

end

end RH.ArchEnclosure

namespace RH.ArchEnclosure

section
open Filter Topology

noncomputable def vOf (τ : ℝ) : ℝ := (τ / 2) ^ 2

end

end RH.ArchEnclosure

namespace RH.ArchEnclosure

section
open Filter Topology

/-- the exact head `Σ_{n<N} e_n`. -/
noncomputable def headE (N : ℕ) (τ : ℝ) : ℝ := ∑ n ∈ Finset.range N, eTerm uTop (vOf τ) n

end

end RH.ArchEnclosure

namespace RH.ArchEnclosure

section
open Filter Topology

/-- The cut: `N = 1000` terms. -/
def N0 : ℕ := 1000

end

end RH.ArchEnclosure

namespace RH.ArchEnclosure

section
open Filter Topology

/-- lower function bound for `k(τ) - k(45)`. -/
noncomputable def lowerK (τ : ℝ) : ℝ := -headE N0 τ - tailHi ((N0 : ℝ) - 19 / 4) uTop (vOf τ)

end

end RH.ArchEnclosure

namespace RH.ArchEnclosure

section
open Filter Topology

/-- upper function bound for `k(τ) - k(45)`. -/
noncomputable def upperK (τ : ℝ) : ℝ := -headE N0 τ - tailLo ((N0 : ℝ) - 19 / 4) uTop (vOf τ)

end

end RH.ArchEnclosure

namespace RH.ArchEnclosure.Band

section
open Filter Topology
open ArithmeticFunction

/-- the explicit minorant `ℓ = lowerK + 2S(1 - cos(τ log 2))`. -/
noncomputable def ell (τ : ℝ) : ℝ :=
  lowerK τ + 2 * (Real.log 2 / Real.sqrt 2) * (1 - Real.cos (τ * Real.log 2))

end

end RH.ArchEnclosure.Band

namespace RH.ArchEnclosure.Band

section
open Filter Topology
open ArithmeticFunction

/-- the matching explicit majorant. -/
noncomputable def ellUp (τ : ℝ) : ℝ :=
  upperK τ + 2 * (Real.log 2 / Real.sqrt 2) * (1 - Real.cos (τ * Real.log 2))

end

end RH.ArchEnclosure.Band
