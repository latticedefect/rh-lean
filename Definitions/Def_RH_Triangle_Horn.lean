-- GENERATED definitions from intake/raw/plans_2026-11-03/horn/Horn.lean@4d851361 (whole file; commit 4d851361, the Horn route: spectral triple, trace data, pile-up, rh_of_hornLimit (Part S is a copy kept because Parts 1-7 use it)) :: RH.Plans.Horn.Scattering.Lam, RH.Plans.Horn.Scattering.phi, RH.Plans.Horn.SpectralTriple.noConfusion, RH.Plans.Horn.SpectralTriple.casesOn, RH.Plans.Horn.SpectralTriple.rec, RH.Plans.Horn.SpectralTriple, RH.Plans.Horn.SpectralTriple.mk, RH.Plans.Horn.SpectralTriple.mk.noConfusion, RH.Plans.Horn.SpectralTriple.lam, RH.Plans.Horn.SpectralTriple.dEig, RH.Plans.Horn.SpectralTriple.spar, RH.Plans.Horn.SpectralTriple.trace, RH.Plans.Horn.hOf, RH.Plans.Horn.PosOnSpec, RH.Plans.Horn.cosS, RH.Plans.Horn.cosTr, RH.Plans.Horn.pd, RH.Plans.Horn.g0, RH.Plans.Horn.TraceData.mk.noConfusion, RH.Plans.Horn.TraceData.rec, RH.Plans.Horn.TraceData.noConfusion, RH.Plans.Horn.TraceData, RH.Plans.Horn.TraceData.casesOn, RH.Plans.Horn.TraceData.mk, RH.Plans.Horn.TraceData.K, RH.Plans.Horn.TraceData.disc, RH.Plans.Horn.TraceData.cont, RH.Plans.Horn.TraceData.hyp, RH.Plans.Horn.TraceData.par, RH.Plans.Horn.TraceData.Trace, RH.Plans.Horn.TraceData.IsCompact, RH.Plans.Horn.TraceData.IsSpectrum, RH.Plans.Horn.GeomIntegrable, RH.Plans.Horn.muN, RH.Plans.Horn.HornLimit, RH.Plans.Horn.HypConverges, RH.Plans.Horn.reDigammaHalf, RH.Plans.Horn.ellDensity, RH.Plans.Horn.GeomLimit, RH.Plans.Horn.limitPairing, RH.Plans.Horn.contDensityGamma, RH.Plans.Horn.contDensityZeta, RH.Plans.Horn.zetaPart, RH.Plans.Horn.ContIsScattering, RH.Plans.Horn.AdmOK, RH.Plans.Horn.PosTest, RH.Plans.Horn.HornPositivity, RH.Plans.Horn.gFun, RH.Plans.Horn.ZetaPartIsPrimeSum, RH.Plans.Horn.archOne, RH.Plans.Horn.lefschetzOne, RH.Plans.Horn.archKernelC, RH.Plans.Horn.PositivityDescends, RH.Plans.Horn.HornBridge
-- (intake copy intake/raw/plans_2026-11-03/horn/Horn.lean; laid out at the pin as module Plans.Nov03.Horn = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit41 (Stage 2 spans; namespaces `RH.Plans.RHCurves` -> `RH.RHCurves`, `RH.Plans.Horn` -> `RH.Horn`, `RH.Plans.HornWick` -> `RH.HornWick`, `RH.Plans.SheetSwap` -> `RH.SheetSwap`, `RH.Plans.StepanovChase` -> `RH.StepanovChase`, `RH.Plans.Screw` -> `RH.Screw`, `RH.Plans.Companion` -> `RH.Companion`, `RH.Plans.TriangleFamily` -> `RH.TriangleFamily`, `RH.Plans.TriangleGeometric` -> `RH.TriangleGeometric`).
-- Do not edit; frozen at Gate A.
import Definitions.Def_RH_Thesis_PhotonFree
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Algebra.Order.Monoid.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Nat
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.Normed.Order.Lattice
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.NumberTheory.ArithmeticFunction.Defs
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Order.Defs.LinearOrder
import Mathlib.Order.Defs.PartialOrder
import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Filter.Defs
import Mathlib.Order.Lattice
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
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.SummationFilter
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs

namespace RH.Horn.Scattering

section
open Complex
open scoped ComplexConjugate Real

/-- The completed zeta function `Λ(s)` (Mathlib's `completedRiemannZeta`). -/
noncomputable def Lam (s : ℂ) : ℂ := completedRiemannZeta s

end

end RH.Horn.Scattering

namespace RH.Horn.Scattering

section
open Complex
open scoped ComplexConjugate Real

/-- The scattering determinant of `PSL₂(ℤ)`: `φ(s) = Λ(2s-1)/Λ(2s)`. -/
noncomputable def phi (s : ℂ) : ℂ := Lam (2 * s - 1) / Lam (2 * s)

end

end RH.Horn.Scattering

namespace RH.Horn

section
open Filter Topology MeasureTheory Set
open scoped Real

/-- The spectral triple `(C(X), L²(X), √Δ)` of a compact orbifold, reduced to the spectrum of `Δ`. -/
structure SpectralTriple where
  /-- eigenvalues of the Laplacian, with multiplicity -/
  lam : ℕ → ℝ
  /-- positivity of the Laplacian: `D² = Δ ≥ 0` -/
  lam_nonneg : ∀ j, 0 ≤ lam j
  /-- compact resolvent (discrete spectrum) -/
  lam_tendsto : Tendsto lam atTop atTop

end

end RH.Horn

namespace RH.Horn.SpectralTriple

section
open Filter Topology MeasureTheory Set
open scoped Real
variable (T : SpectralTriple)

/-- The eigenvalues of `D = √Δ`. -/
noncomputable def dEig (j : ℕ) : ℝ := Real.sqrt (T.lam j)

end

end RH.Horn.SpectralTriple

namespace RH.Horn.SpectralTriple

section
open Filter Topology MeasureTheory Set
open scoped Real
variable (T : SpectralTriple)

/-- `r_j² = λ_j − ¼`. -/
noncomputable def spar (j : ℕ) : ℝ := T.lam j - 1 / 4

end

end RH.Horn.SpectralTriple

namespace RH.Horn.SpectralTriple

section
open Filter Topology MeasureTheory Set
open scoped Real
variable (T : SpectralTriple)

/-- **The Connes trace pairing of the triple**: `Tr H(r²) = Σ_j H(r_j²)`. -/
noncomputable def trace (H : ℝ → ℝ) : ℝ := ∑' j, H (T.spar j)

end

end RH.Horn.SpectralTriple

namespace RH.Horn

section
open Filter Topology MeasureTheory Set
open scoped Real

/-- The even test function `h_H(r) = H(r²)`. -/
def hOf (H : ℝ → ℝ) : ℝ → ℝ := fun r => H (r ^ 2)

end

end RH.Horn

namespace RH.Horn

section
open Filter Topology MeasureTheory Set
open scoped Real

/-- Positive on the spectral range `s ≥ −¼` of a positive Laplacian. -/
def PosOnSpec (H : ℝ → ℝ) : Prop := ∀ s : ℝ, -(1 / 4 : ℝ) ≤ s → 0 ≤ H s

end

end RH.Horn

namespace RH.Horn

section
open Filter Topology MeasureTheory Set
open scoped Real

/-- `cos(√s w)` for `s ≥ 0`, `cosh(√(−s) w)` for `s < 0`: the cosine transform kernel, as an entire function of `s = r²`. -/
noncomputable def cosS (s w : ℝ) : ℝ :=
  if 0 ≤ s then Real.cos (Real.sqrt s * w) else Real.cosh (Real.sqrt (-s) * w)

end

end RH.Horn

namespace RH.Horn

section
open Filter Topology MeasureTheory Set
open scoped Real

/-- `ĝ(r) = ∫ g(w) cos(rw) dw`, as a function of `s = r²`. -/
noncomputable def cosTr (g : ℝ → ℝ) (s : ℝ) : ℝ := ∫ w, g w * cosS s w

end

end RH.Horn

namespace RH.Horn

section
open Filter Topology MeasureTheory Set
open scoped Real

/-- **Positive-definite test functions** (the squares of cosine transforms of real windows `g`, i.e. the Fourier transforms
of the autocorrelations `g ⋆ g̃`): `pd g (r²) = ĝ(r)²`. -/
noncomputable def pd (g : ℝ → ℝ) : ℝ → ℝ := fun s => cosTr g s ^ 2

end

end RH.Horn

namespace RH.Horn

section
open Filter Topology MeasureTheory Set
open scoped Real

/-- `g₀(h) = (1/2π) ∫ h`: the mass of the test function (the Weyl-law functional). -/
noncomputable def g0 (h : ℝ → ℝ) : ℝ := (1 / (2 * π)) * ∫ r, h r

end

end RH.Horn

namespace RH.Horn

section
open Filter Topology MeasureTheory Set
open scoped Real

structure TraceData where
  K : ℝ → ℝ
  disc : (ℝ → ℝ) → ℝ
  cont : (ℝ → ℝ) → ℝ
  hyp : (ℝ → ℝ) → ℝ
  par : (ℝ → ℝ) → ℝ

end

end RH.Horn

namespace RH.Horn

section
open Filter Topology MeasureTheory Set
open scoped Real

/-- **The Selberg trace formula** (not in Mathlib; a Prop): `disc + cont = ∫ h K + hyp + par` for admissible `h`. -/
def TraceData.Trace (adm : (ℝ → ℝ) → Prop) (D : TraceData) : Prop :=
  ∀ h, adm h → D.disc h + D.cont h = (∫ r, h r * D.K r) + D.hyp h + D.par h

end

end RH.Horn

namespace RH.Horn

section
open Filter Topology MeasureTheory Set
open scoped Real

/-- Compact orbifold: no continuous spectrum, no parabolic term. -/
def TraceData.IsCompact (D : TraceData) : Prop := (∀ h, D.cont h = 0) ∧ (∀ h, D.par h = 0)

end

end RH.Horn

namespace RH.Horn

section
open Filter Topology MeasureTheory Set
open scoped Real

/-- `D.disc` is the Connes trace pairing of the triple `T`, on the test functions `h_H`, `adm (h_H)`. -/
def TraceData.IsSpectrum (adm : (ℝ → ℝ) → Prop) (D : TraceData) (T : SpectralTriple) : Prop :=
  ∀ H, adm (hOf H) → D.disc (hOf H) = T.trace H

end

end RH.Horn

namespace RH.Horn

section
open Filter Topology MeasureTheory Set
open scoped Real

/-- `h · K_n` and `h · K_∞` are integrable for admissible `h` (proved for `nhKernel` in `TriangleFamily.integrable_h_nhKernel`). -/
def GeomIntegrable (adm : (ℝ → ℝ) → Prop) (Dn : ℕ → TraceData) (Dc : TraceData) : Prop :=
  ∀ h, adm h → Integrable (fun r => h r * Dc.K r) ∧ ∀ n, Integrable (fun r => h r * (Dn n).K r)

end

end RH.Horn

namespace RH.Horn

section
open Filter Topology MeasureTheory Set
open scoped Real

/-- **The dissolving spectrum, as a measure.**  `μ_n(h) = Σ_j h(r_j^{(n)}) − ∫ h (K_n − K_∞) + Par_∞(h)`: the eigenvalue
measure of `X_n` minus the Weyl and elliptic terms of `X_n` relative to `PSL₂(ℤ)` (the order-`n` corner is the one that
becomes the cusp), plus the cusp's own parabolic term. -/
noncomputable def muN (Dn : ℕ → TraceData) (Dc : TraceData) (n : ℕ) (h : ℝ → ℝ) : ℝ :=
  (Dn n).disc h - (∫ r, h r * ((Dn n).K r - Dc.K r)) + Dc.par h

end

end RH.Horn

namespace RH.Horn

section
open Filter Topology MeasureTheory Set
open scoped Real

/-- **`HornLimit`.**  The regularised eigenvalue measures `μ_n` of the spectral triples `X_n = Δ(2,3,n)` converge, against every
admissible test function, to the spectral measure of the limit `PSL₂(ℤ)`: discrete spectrum plus continuous spectrum
(`Cont_∞(h) = (1/4π) ∫ h(r) (−φ'/φ)(½+ir) dr`, see `ContIsScattering`).  Named analytic input: not proved here. -/
def HornLimit (adm : (ℝ → ℝ) → Prop) (Dn : ℕ → TraceData) (Dc : TraceData) : Prop :=
  ∀ h, adm h → Tendsto (fun n : ℕ => muN Dn Dc n h) atTop (𝓝 (Dc.disc h + Dc.cont h))

end

end RH.Horn

namespace RH.Horn

section
open Filter Topology MeasureTheory Set
open scoped Real

/-- The closed-geodesic terms converge: `Hyp_n(h) − Hyp_∞(h) → 0`. -/
def HypConverges (adm : (ℝ → ℝ) → Prop) (Dn : ℕ → TraceData) (Dc : TraceData) : Prop :=
  ∀ h, adm h → Tendsto (fun n : ℕ => (Dn n).hyp h - Dc.hyp h) atTop (𝓝 0)

end

end RH.Horn

namespace RH.Horn

section
open Filter Topology MeasureTheory Set
open scoped Real

/-- `Re ψ(½ + ir)`. -/
noncomputable def reDigammaHalf (r : ℝ) : ℝ := (Complex.digamma ((1 / 2 : ℂ) + r * Complex.I)).re

end

end RH.Horn

namespace RH.Horn

section
open Filter Topology MeasureTheory Set
open scoped Real

/-- The limit density of the order-`n` corner against the cusp: `−(Re ψ(½+ir) + log 2π)/(2π)`. -/
noncomputable def ellDensity (r : ℝ) : ℝ := -(reDigammaHalf r + Real.log (2 * π)) / (2 * π)

end

end RH.Horn

namespace RH.Horn

section
open Filter Topology MeasureTheory Set
open scoped Real

/-- The geometric limit of the smooth kernels (named input; proved for `nhKernel` in `TriangleFamily`). -/
def GeomLimit (adm : (ℝ → ℝ) → Prop) (Dn : ℕ → TraceData) (Dc : TraceData) : Prop :=
  ∀ h, adm h → Tendsto (fun n : ℕ => (∫ r, h r * ((Dn n).K r - Dc.K r)) - Real.log n * g0 h) atTop
    (𝓝 (∫ r, h r * ellDensity r))

end

end RH.Horn

namespace RH.Horn

section
open Filter Topology MeasureTheory Set
open scoped Real

/-- The regularised trace pairing of the limit: `Tr_∞ h − Par_∞ h + ∫ h · ellDensity`. -/
noncomputable def limitPairing (Dc : TraceData) (h : ℝ → ℝ) : ℝ :=
  Dc.disc h + Dc.cont h - Dc.par h + ∫ r, h r * ellDensity r

end

end RH.Horn

namespace RH.Horn

section
open Filter Topology MeasureTheory Set
open scoped Real

/-- The Γ-part `(1/2π)(Re ψ(½+ir) − log π)` of the continuous density. -/
noncomputable def contDensityGamma (r : ℝ) : ℝ := (1 / (2 * π)) * (reDigammaHalf r - Real.log π)

end

end RH.Horn

namespace RH.Horn

section
open Filter Topology MeasureTheory Set
open scoped Real

/-- The ζ-part `(1/π) Re ζ'/ζ(1+2ir)` of the continuous density. -/
noncomputable def contDensityZeta (r : ℝ) : ℝ :=
  (1 / π) * (logDeriv riemannZeta (1 + 2 * (r : ℂ) * Complex.I)).re

end

end RH.Horn

namespace RH.Horn

section
open Filter Topology MeasureTheory Set
open scoped Real

/-- `ζ-part(h) = ∫ h(r) (1/π) Re ζ'/ζ(1+2ir) dr`. -/
noncomputable def zetaPart (h : ℝ → ℝ) : ℝ := ∫ r, h r * contDensityZeta r

end

end RH.Horn

namespace RH.Horn

section
open Filter Topology MeasureTheory Set
open scoped Real

/-- **OPEN (named): `PSL₂(ℤ)`'s continuous term is the scattering term.** -/
def ContIsScattering (adm : (ℝ → ℝ) → Prop) (Dc : TraceData) : Prop :=
  ∀ h, adm h → Dc.cont h
    = ∫ r, h r * (-(1 / (4 * π)) * (logDeriv Scattering.phi (1 / 2 + (r : ℂ) * Complex.I)).re)

end

end RH.Horn

namespace RH.Horn

section
open Filter Topology MeasureTheory Set
open scoped Real

/-- Integrability of `h`, `h · Re ψ(½+ir)` (a theorem in `TriangleFamily`, Parts 4-5) and `h · (ζ-density)`
(classical: `ζ'/ζ(1+it)` grows slowly; not proved here). -/
def AdmOK (adm : (ℝ → ℝ) → Prop) : Prop :=
  ∀ h, adm h → Integrable h ∧ Integrable (fun r => h r * reDigammaHalf r)
    ∧ Integrable (fun r => h r * contDensityZeta r)

end

end RH.Horn

namespace RH.Horn

section
open Filter Topology MeasureTheory Set
open scoped Real

/-- A positive test function: admissible, and positive on the spectral range `s ≥ −¼`. -/
def PosTest (adm : (ℝ → ℝ) → Prop) (H : ℝ → ℝ) : Prop := adm (hOf H) ∧ PosOnSpec H

end

end RH.Horn

namespace RH.Horn

section
open Filter Topology MeasureTheory Set
open scoped Real

/-- **`HornPositivity`: the conclusion the horn route would need** — the regularised trace pairing of the limit is positive on
positive test functions.  NOT implied by `HornLimit` + the positivity of the triples (`pileup_vacuous`); a separate named Prop. -/
def HornPositivity (adm : (ℝ → ℝ) → Prop) (Dc : TraceData) : Prop :=
  ∀ H, PosTest adm H → 0 ≤ limitPairing Dc (hOf H)

end

end RH.Horn

namespace RH.Horn

section
open Filter Topology MeasureTheory Set
open scoped Real

/-- `g(u) = (1/2π) ∫ h(r) cos(ru) dr`. -/
noncomputable def gFun (h : ℝ → ℝ) (u : ℝ) : ℝ := (1 / (2 * π)) * ∫ r, h r * Real.cos (r * u)

end

end RH.Horn

namespace RH.Horn

section
open Filter Topology MeasureTheory Set
open scoped Real

/-- **OPEN (named): the ζ-part is the von Mangoldt sum on `Re = 1`.**
`(1/π) ∫ h Re ζ'/ζ(1+2ir) dr = −2 Σ_m Λ(m) m^{−1} g(2 log m)` (conditionally convergent at `Re s = 1`). -/
def ZetaPartIsPrimeSum (adm : (ℝ → ℝ) → Prop) : Prop :=
  ∀ h, adm h → zetaPart h
    = -2 * ∑' m : ℕ, (ArithmeticFunction.vonMangoldt m : ℝ) / m * gFun h (2 * Real.log m)

end

end RH.Horn

namespace RH.Horn

section
open Filter Topology MeasureTheory Set
open scoped Real

/-- The archimedean-and-discrete part of the limit pairing (everything that is not a prime sum). -/
noncomputable def archOne (Dc : TraceData) (h : ℝ → ℝ) : ℝ :=
  Dc.disc h - g0 h * Real.log (2 * π ^ 2) - Dc.par h

end

end RH.Horn

namespace RH.Horn

section
open Filter Topology MeasureTheory Set
open scoped Real

/-- The prime sum of the limit pairing: `2 Σ_m Λ(m) m^{−1} g(2 log m)`. -/
noncomputable def lefschetzOne (h : ℝ → ℝ) : ℝ :=
  2 * ∑' m : ℕ, (ArithmeticFunction.vonMangoldt m : ℝ) / m * gFun h (2 * Real.log m)

end

end RH.Horn

namespace RH.Horn

section
open Filter Topology MeasureTheory Set
open scoped Real

/-- Weil's archimedean kernel `k(τ) = Re ψ(¼ + iτ/2) − log π`, for complex `τ` (the repo's `archKernel` is the real case). -/
noncomputable def archKernelC (τ : ℂ) : ℝ :=
  (Complex.digamma (1 / 4 + τ / 2 * Complex.I)).re - Real.log π

end

end RH.Horn

namespace RH.Horn

section
open Filter Topology MeasureTheory Set
open scoped Real

/-- **Gap 1.** The positivity of the triples descends to the regularised limit pairing. -/
def PositivityDescends (adm : (ℝ → ℝ) → Prop) (Dn : ℕ → TraceData) (Dc : TraceData) : Prop :=
  HornLimit adm Dn Dc → HornPositivity adm Dc

end

end RH.Horn

namespace RH.Horn

section
open Filter Topology MeasureTheory Set
open scoped Real

/-- **Gap 2.** The limit pairing's positivity is photon-free Weil positivity. -/
def HornBridge (adm : (ℝ → ℝ) → Prop) (Dc : TraceData) : Prop :=
  HornPositivity adm Dc → RH.Thesis.PhotonFree.PhotonFreePositivity

end

end RH.Horn
