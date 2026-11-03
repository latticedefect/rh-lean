-- GENERATED definitions from intake/raw/plans_2026-11-02/lp_margin/LPMargin.lean@4cba156e (whole file; commit 4cba156e, the Lax-Phillips margin: a negative result) :: RH.Plans.LPMargin.kpair, RH.Plans.LPMargin.energy, RH.Plans.LPMargin.bpair, RH.Plans.LPMargin.margin, RH.Plans.LPMargin.phi, RH.Plans.LPMargin.archOdd
-- (intake copy intake/raw/plans_2026-11-02/lp_margin/LPMargin.lean; laid out at the pin as module Plans.Nov02.LPMargin = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit30 (Stage 2 spans; namespaces `RH.Plans.BerryKeating` -> `RH.BerryKeating`, `RH.Plans.LaxMilgram` -> `RH.LaxMilgram`, `RH.Plans.LPMargin` -> `RH.LPMargin`).
-- Do not edit; frozen at Gate A.
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Algebra.Star.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Defs
import Mathlib.NumberTheory.LSeries.RiemannZeta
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

namespace RH.LPMargin

section
open Complex
variable {ι : Type*} [Fintype ι]

/-- `⟨k_i, k_j⟩ = 1/(w_j + conj w_i)` for the reproducing kernels `k_i(w) = 1/(w + conj w_i)` of the
Hardy space of the right half-plane. -/
noncomputable def kpair (w : ι → ℂ) (i j : ι) : ℂ := (w j + (starRingEnd ℂ) (w i))⁻¹

end

end RH.LPMargin

namespace RH.LPMargin

section
open Complex
variable {ι : Type*} [Fintype ι]

/-- `‖Σ c_i k_i‖²`. -/
noncomputable def energy (w c : ι → ℂ) : ℂ :=
  ∑ i, ∑ j, c i * (starRingEnd ℂ) (c j) * kpair w i j

end

end RH.LPMargin

namespace RH.LPMargin

section
open Complex
variable {ι : Type*} [Fintype ι]

/-- `⟨B f, f⟩` for `f = Σ c_i k_i`, `B k_i = −conj(w_i) k_i`. -/
noncomputable def bpair (w c : ι → ℂ) : ℂ :=
  ∑ i, ∑ j, c i * (starRingEnd ℂ) (c j) * (-(starRingEnd ℂ) (w i)) * kpair w i j

end

end RH.LPMargin

namespace RH.LPMargin

section
open Complex
variable {ι : Type*} [Fintype ι]

/-- The literal margin form `Q_a(f) = −Re⟨Bf,f⟩ − a‖f‖²` on resonance states. -/
noncomputable def margin (a : ℝ) (w c : ι → ℂ) : ℝ := -(bpair w c).re - a * (energy w c).re

end

end RH.LPMargin

namespace RH.LPMargin

section
open Complex
open ArithmeticFunction Real

/-- The scattering coefficient `φ(s) = Λ(2s−1)/Λ(2s)` (same definition as `Scattering.lean`). -/
noncomputable def phi (s : ℂ) : ℂ := completedRiemannZeta (2 * s - 1) / completedRiemannZeta (2 * s)

end

end RH.LPMargin

namespace RH.LPMargin

section
open Complex
open Real

/-- The archimedean kernel of the odd sector (`Γℝ(s+1)`): `Re ψ(¾ + iτ/2) − log π`. -/
noncomputable def archOdd (τ : ℝ) : ℝ :=
  (Complex.digamma (3 / 4 + (τ : ℂ) / 2 * Complex.I)).re - Real.log π

end

end RH.LPMargin
