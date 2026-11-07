-- GENERATED definitions from intake/raw/plans_2026-11-03/triangle_family/TriangleFamily.lean@5cdbf16b (whole file; commit 5cdbf16b, the non-hyperbolic kernel of every (p,q,r) triangle group: nh_geometric_limit, Bring/Klein/Bolza closed forms, Part 8 named structures (Parts 0 and S are verbatim copies that stay as unnoded helpers under RH.TriangleFamily)) :: RH.Plans.TriangleFamily.ellipticKernel, RH.Plans.TriangleFamily.ellipticTerm, RH.Plans.TriangleFamily.identityKernel, RH.Plans.TriangleFamily.triangleArea, RH.Plans.TriangleFamily.psl2Area, RH.Plans.TriangleFamily.triKernel, RH.Plans.TriangleFamily.pslKernel, RH.Plans.TriangleFamily.defect, RH.Plans.TriangleFamily.reDigammaHalf, RH.Plans.TriangleFamily.reDigammaOne, RH.Plans.TriangleFamily.cuspDiff, RH.Plans.TriangleFamily.cuspPsiTerm, RH.Plans.TriangleFamily.invOrd, RH.Plans.TriangleFamily.ellTerm, RH.Plans.TriangleFamily.groupArea, RH.Plans.TriangleFamily.nhKernel, RH.Plans.TriangleFamily.TriType.noConfusion, RH.Plans.TriangleFamily.TriType, RH.Plans.TriangleFamily.TriType.rec, RH.Plans.TriangleFamily.TriType.casesOn, RH.Plans.TriangleFamily.TriType.mk, RH.Plans.TriangleFamily.TriType.mk.noConfusion, RH.Plans.TriangleFamily.TriType.p, RH.Plans.TriangleFamily.TriType.q, RH.Plans.TriangleFamily.TriType.r, RH.Plans.TriangleFamily.TriType.IsHyperbolic, RH.Plans.TriangleFamily.surfaceArea, RH.Plans.TriangleFamily.Scattering.Lam, RH.Plans.TriangleFamily.Scattering.phi, RH.Plans.TriangleFamily.gFun, RH.Plans.TriangleFamily.g0, RH.Plans.TriangleFamily.hypSummand, RH.Plans.TriangleFamily.HyperbolicData, RH.Plans.TriangleFamily.HyperbolicData.rec, RH.Plans.TriangleFamily.HyperbolicData.noConfusion, RH.Plans.TriangleFamily.HyperbolicData.casesOn, RH.Plans.TriangleFamily.HyperbolicData.mk.noConfusion, RH.Plans.TriangleFamily.HyperbolicData.mk, RH.Plans.TriangleFamily.HyperbolicData.term, RH.Plans.TriangleFamily.SpectralData.casesOn, RH.Plans.TriangleFamily.SpectralData, RH.Plans.TriangleFamily.SpectralData.rec, RH.Plans.TriangleFamily.SpectralData.noConfusion, RH.Plans.TriangleFamily.SpectralData.mk.noConfusion, RH.Plans.TriangleFamily.SpectralData.mk, RH.Plans.TriangleFamily.SpectralData.hyp, RH.Plans.TriangleFamily.SpectralData.disc, RH.Plans.TriangleFamily.SpectralData.cont, RH.Plans.TriangleFamily.SpectralData.par, RH.Plans.TriangleFamily.IsCompactData, RH.Plans.TriangleFamily.TraceFormula, RH.Plans.TriangleFamily.AdmIntegrable, RH.Plans.TriangleFamily.ladderLimit, RH.Plans.TriangleFamily.contDensityGamma, RH.Plans.TriangleFamily.contDensityZeta, RH.Plans.TriangleFamily.zetaPart, RH.Plans.TriangleFamily.SpectralDifferenceLimit, RH.Plans.TriangleFamily.ContIsScattering, RH.Plans.TriangleFamily.ZetaDensityIntegrable, RH.Plans.TriangleFamily.SpectralLimitIsLocal, RH.Plans.TriangleFamily.ZetaPartIsPrimeSum, RH.Plans.TriangleFamily.HypDifferenceCarriesPrimes
-- (intake copy intake/raw/plans_2026-11-03/triangle_family/TriangleFamily.lean; laid out at the pin as module Plans.Nov03.TriangleFamily = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit41 (Stage 2 spans; namespaces `RH.Plans.RHCurves` -> `RH.RHCurves`, `RH.Plans.Horn` -> `RH.Horn`, `RH.Plans.HornWick` -> `RH.HornWick`, `RH.Plans.SheetSwap` -> `RH.SheetSwap`, `RH.Plans.StepanovChase` -> `RH.StepanovChase`, `RH.Plans.Screw` -> `RH.Screw`, `RH.Plans.Companion` -> `RH.Companion`, `RH.Plans.TriangleFamily` -> `RH.TriangleFamily`, `RH.Plans.TriangleGeometric` -> `RH.TriangleGeometric`).
-- Do not edit; frozen at Gate A.
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Fourier.Notation
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.ENat.Basic
import Mathlib.Data.ENat.Defs
import Mathlib.Data.Finite.Defs
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Defs
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.NumberTheory.ArithmeticFunction.Defs
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Filter.Defs
import Mathlib.Order.Interval.Finset.Defs
import Mathlib.Order.Interval.Finset.Nat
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
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs

namespace RH.TriangleFamily

section
open Filter Topology Real MeasureTheory Set
open scoped FourierTransform

noncomputable def ellipticKernel (n : ℕ) (r : ℝ) : ℝ :=
  (∑ k ∈ Finset.Ioo 0 n, Real.cosh ((π - 2 * π * k / n) * r) / (2 * n * Real.sin (π * k / n))) / Real.cosh (π * r)

end

end RH.TriangleFamily

namespace RH.TriangleFamily

section
open Filter Topology Real MeasureTheory Set
open scoped FourierTransform

/-- The Selberg elliptic term of one elliptic point of order `m`, as a kernel against `h(r)`:
`Σ_{k=1}^{m-1} cosh((π - 2πk/m) r) / (4 m sin(πk/m) cosh πr)`. -/
noncomputable def ellipticTerm (m : ℕ) (r : ℝ) : ℝ := ellipticKernel m r / 2

end

end RH.TriangleFamily

namespace RH.TriangleFamily

section
open Filter Topology Real MeasureTheory Set
open scoped FourierTransform

/-- Identity-term density `(Area / 4π) · r tanh(π r)`. -/
noncomputable def identityKernel (A r : ℝ) : ℝ := A / (4 * π) * (r * Real.tanh (π * r))

end

end RH.TriangleFamily

namespace RH.TriangleFamily

section
open Filter Topology Real MeasureTheory Set
open scoped FourierTransform

/-- Area of the `(2,3,n)` triangle orbifold: `2π (1 - 1/2 - 1/3 - 1/n) = 2π (1/6 - 1/n)`. -/
noncomputable def triangleArea (n : ℕ) : ℝ := 2 * π * (1 / 6 - 1 / (n : ℝ))

end

end RH.TriangleFamily

namespace RH.TriangleFamily

section
open Filter Topology Real MeasureTheory Set
open scoped FourierTransform

/-- Area of `PSL₂(ℤ) \ ℍ` (the `(2,3,∞)` orbifold). -/
noncomputable def psl2Area : ℝ := π / 3

end

end RH.TriangleFamily

namespace RH.TriangleFamily

section
open Filter Topology Real MeasureTheory Set
open scoped FourierTransform

/-- Non-hyperbolic, non-parabolic geometric density of `(2,3,n)`: identity + elliptic orders 2, 3, n. -/
noncomputable def triKernel (n : ℕ) (r : ℝ) : ℝ :=
  identityKernel (triangleArea n) r + ellipticTerm 2 r + ellipticTerm 3 r + ellipticTerm n r

end

end RH.TriangleFamily

namespace RH.TriangleFamily

section
open Filter Topology Real MeasureTheory Set
open scoped FourierTransform

/-- Non-hyperbolic, non-parabolic geometric density of `PSL₂(ℤ)`: identity + elliptic orders 2, 3. -/
noncomputable def pslKernel (r : ℝ) : ℝ :=
  identityKernel psl2Area r + ellipticTerm 2 r + ellipticTerm 3 r

end

end RH.TriangleFamily

namespace RH.TriangleFamily

section
open Filter Topology Real MeasureTheory Set
open scoped FourierTransform

/-- The defect `K_n(0) - K_n(r)`. -/
noncomputable def defect (n : ℕ) (r : ℝ) : ℝ :=
  ((1 / (n:ℝ)) * ∑ k ∈ Finset.Ioo 0 n,
      Real.sinh (r*(π*k/n)) * Real.sinh (r*(π - π*k/n)) / Real.sin (π*k/n)) / Real.cosh (π*r)

end

end RH.TriangleFamily

namespace RH.TriangleFamily

section
open Filter Topology Real MeasureTheory Set
open scoped FourierTransform

/-- `Re ψ(½ + ir)`. -/
noncomputable def reDigammaHalf (r : ℝ) : ℝ := (Complex.digamma ((1 / 2 : ℂ) + r * Complex.I)).re

end

end RH.TriangleFamily

namespace RH.TriangleFamily

section
open Filter Topology Real MeasureTheory Set
open scoped FourierTransform

/-- `Re ψ(1 + ir)`. -/
noncomputable def reDigammaOne (r : ℝ) : ℝ := (Complex.digamma ((1 : ℂ) + r * Complex.I)).re

end

end RH.TriangleFamily

namespace RH.TriangleFamily

section
open Filter Topology Real MeasureTheory Set
open scoped FourierTransform

/-- The pointwise difference of the cusp's archimedean density `-(1/2π) Re ψ(1 + ir) - (1/2π) log 2`
and the `(2,3,n)` limit density `-(1/2π)(Re ψ(½ + ir) + log 2π)`, up to the factor `1/2π`. -/
noncomputable def cuspDiff (r : ℝ) : ℝ := reDigammaOne r - reDigammaHalf r - Real.log π

end

end RH.TriangleFamily

namespace RH.TriangleFamily

section
open Filter Topology Real MeasureTheory Set
open scoped FourierTransform

/-- `ψ`-part of the parabolic term of `PSL₂(ℤ)`: `-g(0) log 2 - (1/2π) ∫ h Re ψ(1 + ir)`. -/
noncomputable def cuspPsiTerm (h : ℝ → ℝ) : ℝ :=
  -((1 / (2 * π)) * ∫ r, h r) * Real.log 2 - (1 / (2 * π)) * ∫ r, h r * reDigammaOne r

end

end RH.TriangleFamily

namespace RH.TriangleFamily

section
open Filter Topology Real MeasureTheory Set
open scoped FourierTransform

/-- `1/m`, with `1/⊤ = 0`. -/
noncomputable def invOrd (m : ℕ∞) : ℝ := ((m.toNat : ℕ) : ℝ)⁻¹

end

end RH.TriangleFamily

namespace RH.TriangleFamily

section
open Filter Topology Real MeasureTheory Set
open scoped FourierTransform

/-- Selberg elliptic term of one point of order `m`; `0` at a cusp `m = ⊤`. -/
noncomputable def ellTerm (m : ℕ∞) (r : ℝ) : ℝ := ellipticTerm m.toNat r

end

end RH.TriangleFamily

namespace RH.TriangleFamily

section
open Filter Topology Real MeasureTheory Set
open scoped FourierTransform

/-- Area of the `(p,q,s)` orbifold, `2π (1 - 1/p - 1/q - 1/s)`; a cusp has `1/⊤ = 0`. -/
noncomputable def groupArea (p q s : ℕ∞) : ℝ := 2 * π * (1 - invOrd p - invOrd q - invOrd s)

end

end RH.TriangleFamily

namespace RH.TriangleFamily

section
open Filter Topology Real MeasureTheory Set
open scoped FourierTransform

/-- Non-hyperbolic geometric density of the `(p,q,s)` triangle group: identity term + the three corner terms.
With `s = ⊤` it is the non-hyperbolic, non-parabolic density of the group with one cusp (as `pslKernel` for `(2,3,⊤)`). -/
noncomputable def nhKernel (p q s : ℕ∞) (r : ℝ) : ℝ :=
  identityKernel (groupArea p q s) r + ellTerm p r + ellTerm q r + ellTerm s r

end

end RH.TriangleFamily

namespace RH.TriangleFamily

section
open Filter Topology Real MeasureTheory Set
open scoped FourierTransform

/-- A triple of orders (`⊤` = cusp). -/
structure TriType where
  p : ℕ∞
  q : ℕ∞
  r : ℕ∞

end

end RH.TriangleFamily

namespace RH.TriangleFamily

section
open Filter Topology Real MeasureTheory Set
open scoped FourierTransform

/-- Hyperbolic triangle group: all orders `≥ 2` and `1/p + 1/q + 1/r < 1`. -/
def TriType.IsHyperbolic (T : TriType) : Prop :=
  2 ≤ T.p ∧ 2 ≤ T.q ∧ 2 ≤ T.r ∧ invOrd T.p + invOrd T.q + invOrd T.r < 1

end

end RH.TriangleFamily

namespace RH.TriangleFamily

section
open Filter Topology Real MeasureTheory Set
open scoped FourierTransform

/-- The area of a closed surface of genus `g`, `4π(g − 1)` (Gauss–Bonnet, curvature `−1`). -/
noncomputable def surfaceArea (g : ℕ) : ℝ := 4 * π * ((g : ℝ) - 1)

end

end RH.TriangleFamily

namespace RH.TriangleFamily.Scattering

section
open Filter Topology Real MeasureTheory Set
open scoped FourierTransform
open Complex
open scoped ComplexConjugate

/-- The completed zeta function `Λ(s)` (Mathlib's `completedRiemannZeta`). -/
noncomputable def Lam (s : ℂ) : ℂ := completedRiemannZeta s

end

end RH.TriangleFamily.Scattering

namespace RH.TriangleFamily.Scattering

section
open Filter Topology Real MeasureTheory Set
open scoped FourierTransform
open Complex
open scoped ComplexConjugate

/-- The scattering determinant of `PSL₂(ℤ)`: `φ(s) = Λ(2s-1)/Λ(2s)`. -/
noncomputable def phi (s : ℂ) : ℂ := Lam (2 * s - 1) / Lam (2 * s)

end

end RH.TriangleFamily.Scattering

namespace RH.TriangleFamily

section
open Filter Topology Real MeasureTheory Set
open scoped FourierTransform

/-- `g(u) = (1/2π) ∫ h(r) cos(ru) dr` (`= (1/2π) ∫ h(r) e^{-iru} dr` for even `h`). -/
noncomputable def gFun (h : ℝ → ℝ) (u : ℝ) : ℝ := (1 / (2 * π)) * ∫ r, h r * Real.cos (r * u)

end

end RH.TriangleFamily

namespace RH.TriangleFamily

section
open Filter Topology Real MeasureTheory Set
open scoped FourierTransform

/-- `g(0) = (1/2π) ∫ h`. -/
noncomputable def g0 (h : ℝ → ℝ) : ℝ := (1 / (2 * π)) * ∫ r, h r

end

end RH.TriangleFamily

namespace RH.TriangleFamily

section
open Filter Topology Real MeasureTheory Set
open scoped FourierTransform

/-- One term `ℓ/(2 sinh(kℓ/2)) · g(kℓ)` of the hyperbolic side (the `k`-th power of a primitive class of length `ℓ`). -/
noncomputable def hypSummand (ℓ : ℝ) (h : ℝ → ℝ) (k : ℕ) : ℝ :=
  ℓ / (2 * Real.sinh (k * ℓ / 2)) * gFun h (k * ℓ)

end

end RH.TriangleFamily

namespace RH.TriangleFamily

section
open Filter Topology Real MeasureTheory Set
open scoped FourierTransform

/-- **Hyperbolic data of a triangle group**: the primitive closed-geodesic length spectrum (one index per primitive
hyperbolic conjugacy class, so repeated lengths are multiplicities), discrete with finite multiplicities, and the
hyperbolic term of the trace formula as a functional of `h`, equal to the sum over primitive classes and powers. -/
structure HyperbolicData (T : TriType) where
  ι : Type
  len : ι → ℝ
  len_pos : ∀ i, 0 < len i
  finite_below : ∀ L : ℝ, {i | len i ≤ L}.Finite
  term : (ℝ → ℝ) → ℝ
  term_spec : ∀ h, term h = ∑' i, ∑' k : ℕ, hypSummand (len i) h (k + 1)

end

end RH.TriangleFamily

namespace RH.TriangleFamily

section
open Filter Topology Real MeasureTheory Set
open scoped FourierTransform

/-- The spectral and parabolic data that accompany a `HyperbolicData` in the trace formula: the discrete-spectrum sum
`Σ_j h(r_j)`, the continuous-spectrum term and the parabolic term (both zero for a compact group). -/
structure SpectralData (T : TriType) where
  hyp : HyperbolicData T
  disc : (ℝ → ℝ) → ℝ
  cont : (ℝ → ℝ) → ℝ
  par : (ℝ → ℝ) → ℝ

end

end RH.TriangleFamily

namespace RH.TriangleFamily

section
open Filter Topology Real MeasureTheory Set
open scoped FourierTransform

/-- Compact group: no continuous spectrum, no parabolic term. -/
def IsCompactData {T : TriType} (D : SpectralData T) : Prop :=
  (∀ h, D.cont h = 0) ∧ (∀ h, D.par h = 0)

end

end RH.TriangleFamily

namespace RH.TriangleFamily

section
open Filter Topology Real MeasureTheory Set
open scoped FourierTransform

/-- **The Selberg trace formula for `T`, as a Prop** (not proved, not in Mathlib): for admissible `h`,
`Σ_j h(r_j) + Cont(h) = ∫ h · nhKernel + Hyp(h) + Par(h)`.  `adm` is the (abstract) class of admissible test functions. -/
def TraceFormula (adm : (ℝ → ℝ) → Prop) {T : TriType} (D : SpectralData T) : Prop :=
  ∀ h, adm h → D.disc h + D.cont h
    = (∫ r, h r * nhKernel T.p T.q T.r r) + D.hyp.term h + D.par h

end

end RH.TriangleFamily

namespace RH.TriangleFamily

section
open Filter Topology Real MeasureTheory Set
open scoped FourierTransform

/-- The class `adm` consists of `h` with `h` and `r h(r)` integrable (true for the Schwartz class). -/
def AdmIntegrable (adm : (ℝ → ℝ) → Prop) : Prop :=
  ∀ h, adm h → Integrable h ∧ Integrable (fun r => r * h r)

end

end RH.TriangleFamily

namespace RH.TriangleFamily

section
open Filter Topology Real MeasureTheory Set
open scoped FourierTransform

/-- `L(h) = ∫ h(r) · (−(Re ψ(½+ir) + log 2π)/(2π)) dr`, the limit of `triangle_geometric_limit`, for every `(p,q)`. -/
noncomputable def ladderLimit (h : ℝ → ℝ) : ℝ :=
  ∫ r, h r * (-((Complex.digamma ((1 / 2 : ℂ) + r * Complex.I)).re + Real.log (2 * π)) / (2 * π))

end

end RH.TriangleFamily

namespace RH.TriangleFamily

section
open Filter Topology Real MeasureTheory Set
open scoped FourierTransform

/-- The Γ-part `(1/2π)(Re ψ(½+ir) − log π)` of the continuous-spectrum density of `PSL₂(ℤ)`. -/
noncomputable def contDensityGamma (r : ℝ) : ℝ := (1 / (2 * π)) * (reDigammaHalf r - Real.log π)

end

end RH.TriangleFamily

namespace RH.TriangleFamily

section
open Filter Topology Real MeasureTheory Set
open scoped FourierTransform

/-- The ζ-part `(1/π) Re ζ'/ζ(1+2ir)` of the continuous-spectrum density of `PSL₂(ℤ)`. -/
noncomputable def contDensityZeta (r : ℝ) : ℝ :=
  (1 / π) * (logDeriv riemannZeta (1 + 2 * (r : ℂ) * Complex.I)).re

end

end RH.TriangleFamily

namespace RH.TriangleFamily

section
open Filter Topology Real MeasureTheory Set
open scoped FourierTransform

/-- `ζ-part(h) = ∫ h(r) (1/π) Re ζ'/ζ(1+2ir) dr`. -/
noncomputable def zetaPart (h : ℝ → ℝ) : ℝ := ∫ r, h r * contDensityZeta r

end

end RH.TriangleFamily

namespace RH.TriangleFamily

section
open Filter Topology Real MeasureTheory Set
open scoped FourierTransform

/-- **OPEN (named, not claimed): the accumulating spectrum.**  The discrete spectra of the rungs, relative to the cusp
group's discrete spectrum and renormalised by `g(0) log n`, converge to a functional `σ`:
`S_n(h) − S_∞^disc(h) − g(0) log n → σ(h)`. -/
def SpectralDifferenceLimit (adm : (ℝ → ℝ) → Prop) {p q : ℕ∞}
    (Dn : ∀ n : ℕ, SpectralData ⟨p, q, (n : ℕ∞)⟩) (Dc : SpectralData ⟨p, q, ⊤⟩)
    (σ : (ℝ → ℝ) → ℝ) : Prop :=
  ∀ h, adm h → Tendsto (fun n : ℕ => ((Dn n).disc h - Dc.disc h) - Real.log n * g0 h) atTop (𝓝 (σ h))

end

end RH.TriangleFamily

namespace RH.TriangleFamily

section
open Filter Topology Real MeasureTheory Set
open scoped FourierTransform

/-- **OPEN (named, not claimed): `PSL₂(ℤ)`'s continuous term is the scattering term.**  For the cusp group `(2,3,∞)`,
`Cont_∞(h) = −(1/4π) ∫ h(r) Re φ'/φ(½+ir) dr` (`φ(s) = Λ(2s−1)/Λ(2s)`). -/
def ContIsScattering (adm : (ℝ → ℝ) → Prop) (Dc : SpectralData ⟨2, 3, ⊤⟩) : Prop :=
  ∀ h, adm h → Dc.cont h
    = ∫ r, h r * (-(1 / (4 * π)) * (logDeriv Scattering.phi (1 / 2 + (r : ℂ) * Complex.I)).re)

end

end RH.TriangleFamily

namespace RH.TriangleFamily

section
open Filter Topology Real MeasureTheory Set
open scoped FourierTransform

/-- `h · (ζ-density)` is integrable for admissible `h` (true if `Re ζ'/ζ(1+2ir)` grows at most polynomially, as it does
classically; not proved here). -/
def ZetaDensityIntegrable (adm : (ℝ → ℝ) → Prop) : Prop :=
  ∀ h, adm h → Integrable (fun r => h r * contDensityZeta r)

end

end RH.TriangleFamily

namespace RH.TriangleFamily

section
open Filter Topology Real MeasureTheory Set
open scoped FourierTransform

/-- **OPEN (named, not claimed): the spectral limit is local.**  `σ(h) = a g(0) + b h(0)`: the accumulating spectrum,
relative to the cusp group's, carries only the two evaluation functionals that do not see the primes. -/
def SpectralLimitIsLocal (adm : (ℝ → ℝ) → Prop) (σ : (ℝ → ℝ) → ℝ) (a b : ℝ) : Prop :=
  ∀ h, adm h → σ h = a * g0 h + b * h 0

end

end RH.TriangleFamily

namespace RH.TriangleFamily

section
open Filter Topology Real MeasureTheory Set
open scoped FourierTransform

/-- **OPEN (named, not claimed): the ζ-part is the von Mangoldt sum.**
`(1/π) ∫ h Re ζ'/ζ(1+2ir) dr = −2 Σ_m Λ(m) m^{-1} g(2 log m)` (conditionally convergent at `Re s = 1`). -/
def ZetaPartIsPrimeSum (adm : (ℝ → ℝ) → Prop) : Prop :=
  ∀ h, adm h → zetaPart h
    = -2 * ∑' m : ℕ, (ArithmeticFunction.vonMangoldt m : ℝ) / m * gFun h (2 * Real.log m)

end

end RH.TriangleFamily

namespace RH.TriangleFamily

section
open Filter Topology Real MeasureTheory Set
open scoped FourierTransform

/-- **The target the hyperbolic difference would have to meet** (`HypDifferenceCarriesPrimes a b`): the rung–cusp
difference of the hyperbolic terms converges, for every admissible `h`, to
`a g(0) + b h(0) + Par_∞(h) + 2 Σ_m Λ(m) m^{-1} g(2 log m)`.  Not claimed. -/
def HypDifferenceCarriesPrimes (adm : (ℝ → ℝ) → Prop) {p q : ℕ∞}
    (Dn : ∀ n : ℕ, SpectralData ⟨p, q, (n : ℕ∞)⟩) (Dc : SpectralData ⟨p, q, ⊤⟩) (a b : ℝ) : Prop :=
  ∀ h, adm h → Tendsto (fun n : ℕ => (Dn n).hyp.term h - Dc.hyp.term h) atTop
    (𝓝 (a * g0 h + b * h 0 + Dc.par h
      + 2 * ∑' m : ℕ, (ArithmeticFunction.vonMangoldt m : ℝ) / m * gFun h (2 * Real.log m)))

end

end RH.TriangleFamily
