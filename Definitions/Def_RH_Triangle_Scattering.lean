-- GENERATED definitions from intake/raw/plans_2026-11-01/scattering/Scattering.lean@a36218d5 (lines 1-1040, 1050-1212, 1224-1226; commit a36218d5, zeta zeros as resonances of the modular surface: phi, rh_iff_resonances_quarter, eisensteinE_constantTerm, Lax-Phillips equivalences (hypLap_eisensteinE and laxPhillips_modular_exists, the two open declarations, are cut)) :: RH.Paths.Scattering.phi, RH.Paths.Scattering.IsPole, RH.Paths.Scattering.hypLap, RH.Paths.Scattering.eisSummandS, RH.Paths.Scattering.eisensteinE, RH.Paths.Scattering.eisensteinStar, RH.Paths.Scattering.archKernel, RH.Paths.Scattering.rowFun, RH.Paths.Scattering.archConst, RH.Paths.Scattering.colTerm, RH.Paths.Scattering.LaxPhillips.rec, RH.Paths.Scattering.LaxPhillips.noConfusion, RH.Paths.Scattering.LaxPhillips.casesOn, RH.Paths.Scattering.LaxPhillips, RH.Paths.Scattering.LaxPhillips.mk, RH.Paths.Scattering.LaxPhillips.mk.noConfusion, RH.Paths.Scattering.LaxPhillips.U, RH.Paths.Scattering.LaxPhillips.Dp, RH.Paths.Scattering.LaxPhillips.Dm, RH.Paths.Scattering.LaxPhillips.K, RH.Paths.Scattering.LaxPhillips.Z, RH.Paths.Scattering.LaxPhillips.IsEigen, RH.Paths.Scattering.LaxPhillips.ModularSpectrum
-- (intake copy intake/raw/plans_2026-11-01/scattering/Scattering.lean; laid out at the pin as module Plans.Nov01.Scattering = config preamble + lines 1-1040, 1050-1212, 1224-1226 of the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit41 (Stage 2 spans; namespaces `RH.Plans.RHCurves` -> `RH.RHCurves`, `RH.Plans.Horn` -> `RH.Horn`, `RH.Plans.HornWick` -> `RH.HornWick`, `RH.Plans.SheetSwap` -> `RH.SheetSwap`, `RH.Plans.StepanovChase` -> `RH.StepanovChase`, `RH.Plans.Screw` -> `RH.Screw`, `RH.Plans.Companion` -> `RH.Companion`, `RH.Plans.TriangleFamily` -> `RH.TriangleFamily`, `RH.Plans.TriangleGeometric` -> `RH.TriangleGeometric`).
-- Do not edit; frozen at Gate A.
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.GroupWithZero.Action.Defs
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.Hom
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.Submodule.Defs
import Mathlib.Algebra.Module.Submodule.Lattice
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Algebra.Order.Group.Unbundled.Basic
import Mathlib.Algebra.Order.GroupWithZero.Defs
import Mathlib.Algebra.Order.Monoid.Defs
import Mathlib.Algebra.Order.Monoid.Unbundled.Basic
import Mathlib.Algebra.Order.Monoid.Unbundled.Defs
import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Algebra.Order.Ring.Unbundled.Basic
import Mathlib.Algebra.Order.Star.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Order.Sub.Defs
import Mathlib.Algebra.Order.ZeroLEOne
import Mathlib.Algebra.Ring.CompTypeclasses
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Algebra.Ring.Nat
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.Orthogonal
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.MulAction
import Mathlib.Analysis.Normed.Operator.LinearIsometry
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.FunLike.Equiv
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.Data.Real.Star
import Mathlib.Data.Set.CoeSort
import Mathlib.Data.Set.Defs
import Mathlib.Data.Set.Operations
import Mathlib.Data.SetLike.Basic
import Mathlib.Data.ZMod.Defs
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.Defs
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Defs
import Mathlib.Order.Defs.LinearOrder
import Mathlib.Order.Defs.PartialOrder
import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Filter.Defs
import Mathlib.Order.Lattice
import Mathlib.Order.Notation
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
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic
import Mathlib.Topology.Defs.Basic
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Basic
import Mathlib.Topology.UniformSpace.Cauchy
import Mathlib.Topology.UniformSpace.Defs
import Mathlib.Topology.UniformSpace.UniformEmbedding

namespace RH.Paths.Scattering

noncomputable section
open Complex Filter Topology Matrix

/-- **The scattering matrix of `SL₂(ℤ)\ℍ`** (one cusp, so a scalar): `φ(s) = Λ(2s − 1)/Λ(2s)`,
`Λ = completedRiemannZeta = π^{-s/2}Γ(s/2)ζ(s)`. Lean's `x/0 = 0` makes `φ` total; at the genuine poles
(`Λ(2s) = 0`, and `s = 1`) the Lean value is junk, which is why poles are defined analytically
(`IsPole`) and never read off the value. -/
def phi (s : ℂ) : ℂ := completedRiemannZeta (2 * s - 1) / completedRiemannZeta (2 * s)

end

end RH.Paths.Scattering

namespace RH.Paths.Scattering

noncomputable section
open Complex Filter Topology Matrix

/-- `f` has a pole at `s`: `‖f z‖ → ∞` as `z → s`, `z ≠ s`. Value-free, so junk values never matter. -/
def IsPole (f : ℂ → ℂ) (s : ℂ) : Prop := Tendsto (fun z => ‖f z‖) (𝓝[≠] s) atTop

end

end RH.Paths.Scattering

namespace RH.Paths.Scattering

noncomputable section
open Complex Filter Topology Matrix

/-- The hyperbolic Laplacian `Δ F = −y²(∂ₓ²F + ∂ᵧ²F)` at `z = x + iy`, on `F : ℂ → ℂ` (partial derivatives
taken along real lines). Sign convention: `Δ ≥ 0`, continuous spectrum `[¼, ∞)`. -/
def hypLap (F : ℂ → ℂ) (z : ℂ) : ℂ :=
  -((z.im : ℂ) ^ 2) * (deriv (fun x : ℝ => deriv (fun x' : ℝ => F (x' + z.im * I)) x) z.re +
    deriv (fun y : ℝ => deriv (fun y' : ℝ => F (z.re + y' * I)) y) z.im)

end

end RH.Paths.Scattering

namespace RH.Paths.Scattering

noncomputable section
open Complex Filter Topology Matrix

/-- The lattice summand `Im(γz)^s = (y/|cz + d|²)^s` for the bottom row `v = (c, d)`. -/
def eisSummandS (s z : ℂ) (v : Fin 2 → ℤ) : ℂ :=
  ((z.im / Complex.normSq ((v 0 : ℂ) * z + v 1) : ℝ) : ℂ) ^ s

end

end RH.Paths.Scattering

namespace RH.Paths.Scattering

noncomputable section
open Complex Filter Topology Matrix

/-- **The non-holomorphic Eisenstein series of `SL₂(ℤ)`**, as the lattice sum
`E(z, s) = Σ_{Γ∞\Γ} Im(γz)^s = ½ Σ_{gcd(c,d)=1} y^s/|cz + d|^{2s}` (convergent for `Re s > 1`). -/
def eisensteinE (s z : ℂ) : ℂ := (1 / 2) * ∑' v : EisensteinSeries.gammaSet 1 1 0, eisSummandS s z v

end

end RH.Paths.Scattering

namespace RH.Paths.Scattering

noncomputable section
open Complex Filter Topology Matrix

/-- The completed series over all nonzero lattice vectors, `E*(z, s) = ½ Σ_{(m,n)≠0} y^s/|mz + n|^{2s}`
(the `v = 0` term is `0^s = 0`). -/
def eisensteinStar (s z : ℂ) : ℂ := (1 / 2) * ∑' v : Fin 2 → ℤ, eisSummandS s z v

end

end RH.Paths.Scattering

namespace RH.Paths.Scattering

noncomputable section
open Complex Filter Topology Matrix

/-- The Gamma–Fubini kernel `t^{s−1} e^{−t(x² + y²)}`. -/
def archKernel (s : ℂ) (y t x : ℝ) : ℂ :=
  (t : ℂ) ^ (s - 1) * Complex.exp (-(((x ^ 2 + y ^ 2 : ℝ) : ℂ) * t))

end

end RH.Paths.Scattering

namespace RH.Paths.Scattering

noncomputable section
open Complex Filter Topology Matrix

/-- The `m`-th row profile `u ↦ (y/(u² + m²y²))^s`; the `(m, n)` summand at `x + iy` is its value at `mx + n`. -/
def rowFun (s : ℂ) (y m u : ℝ) : ℂ := (((y / (u ^ 2 + (m * y) ^ 2)) : ℝ) : ℂ) ^ s

end

end RH.Paths.Scattering

namespace RH.Paths.Scattering

noncomputable section
open Complex Filter Topology Matrix

/-- The constant `K(s) = √π Γ(s − ½)/Γ(s)` of the archimedean integral. -/
def archConst (s : ℂ) : ℂ := (Real.pi : ℂ) ^ (1 / 2 : ℂ) * Complex.Gamma (s - 1 / 2) / Complex.Gamma s

end

end RH.Paths.Scattering

namespace RH.Paths.Scattering

noncomputable section
open Complex Filter Topology Matrix

/-- The column sum `Σ_m b_m` with `b_0 = 2ζ(2s)y^s`, `b_m = y^s K (|m|y)^{1−2s}`. -/
def colTerm (s : ℂ) (y : ℝ) (m : ℤ) : ℂ :=
  if m = 0 then 2 * riemannZeta (2 * s) * (y : ℂ) ^ s
  else (y : ℂ) ^ s * (archConst s * ((|(m : ℝ)| * y : ℝ) : ℂ) ^ (1 - 2 * s))

end

end RH.Paths.Scattering

namespace RH.Paths.Scattering

noncomputable section
open Complex Filter Topology Matrix

/-- Abstract Lax–Phillips scattering data on a complex Hilbert space. -/
structure LaxPhillips (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] where
  /-- the unitary wave group -/
  U : ℝ → H ≃ₗᵢ[ℂ] H
  U_zero : ∀ x, U 0 x = x
  U_add : ∀ t s x, U (t + s) x = U t (U s x)
  /-- outgoing and incoming subspaces -/
  Dp : Submodule ℂ H
  Dm : Submodule ℂ H
  Dp_closed : IsClosed (Dp : Set H)
  outgoing : ∀ t, 0 ≤ t → ∀ x ∈ Dp, U t x ∈ Dp
  incoming : ∀ t, t ≤ 0 → ∀ x ∈ Dm, U t x ∈ Dm
  orth : Dp ≤ Dmᗮ

end

end RH.Paths.Scattering

namespace RH.Paths.Scattering.LaxPhillips

noncomputable section
open Complex Filter Topology Matrix
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (L : LaxPhillips H)

/-- `K = (D₊ ⊕ D₋)^⊥`, the interaction space. -/
abbrev K : Submodule ℂ H := (L.Dp ⊔ L.Dm)ᗮ

end

end RH.Paths.Scattering.LaxPhillips

namespace RH.Paths.Scattering.LaxPhillips

noncomputable section
open Complex Filter Topology Matrix
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (L : LaxPhillips H)

/-- The Lax–Phillips compression `Z(t) = P_K U(t)`. -/
def Z (t : ℝ) (x : H) : H := L.K.starProjection (L.U t x)

end

end RH.Paths.Scattering.LaxPhillips

namespace RH.Paths.Scattering.LaxPhillips

noncomputable section
open Complex Filter Topology Matrix
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (L : LaxPhillips H)

/-- `μ` is an eigenvalue of the Lax–Phillips generator: an eigenmode `Z(t)x = e^{μt}x` in `K`. -/
def IsEigen (μ : ℂ) : Prop :=
  ∃ x ∈ L.K, x ≠ 0 ∧ ∀ t : ℝ, 0 ≤ t → L.Z t x = Complex.exp (μ * t) • x

end

end RH.Paths.Scattering.LaxPhillips

namespace RH.Paths.Scattering.LaxPhillips

noncomputable section
open Complex Filter Topology Matrix
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (L : LaxPhillips H)

/-- **The Lax–Phillips identification for `SL₂(ℤ)\ℍ`** (the deep input, LP 1976 Thm 7.x / Pavlov–Faddeev):
the eigenvalues of the generator (on the complement of the cusp forms) are exactly `s − ½`, `s` a pole of
`φ` in the strip `0 < Re s < ½`. As a property of a given LP system. -/
def ModularSpectrum : Prop :=
  ∀ μ : ℂ, L.IsEigen μ ↔ ∃ s : ℂ, 0 < s.re ∧ s.re < 1 / 2 ∧ IsPole phi s ∧ μ = s - 1 / 2

end

end RH.Paths.Scattering.LaxPhillips
