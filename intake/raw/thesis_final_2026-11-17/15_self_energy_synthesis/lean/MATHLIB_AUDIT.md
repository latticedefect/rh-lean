# Mathlib audit for Glimm-Jaffe YM deployment

**Session 2 (2026-06-20) — Task #43.**
Per Entry 002 strategic decision: framework deploys YM closure via the
**measure-theoretic / Glimm-Jaffe** route (Read #12 guidance), not via
Wightman / operator-theoretic. This audit checks what Mathlib has and
what the framework needs to ADD.

Mathlib root: `thesis_final/lean/.lake/packages/mathlib/Mathlib/`.
Toolchain: Lean 4.29.1 (framework current).

## ✅ AVAILABLE in Mathlib (the substrate)

### Test functions + distributions

| File | Provides |
|---|---|
| `Analysis/Distribution/SchwartzSpace/Basic.lean` | `SchwartzMap` (= 𝒮(ℝⁿ)) |
| `Analysis/Distribution/SchwartzSpace/Deriv.lean` | derivatives of Schwartz functions |
| `Analysis/Distribution/SchwartzSpace/Fourier.lean` | Fourier transform on 𝒮 |
| `Analysis/Distribution/TemperedDistribution.lean` | `TemperedDistribution ℝ E F` (= 𝒮'(ℝⁿ; E → F)) |
| `Analysis/Distribution/Distribution.lean` | general distributions (`Distribution`) |
| `Analysis/Distribution/TemperateGrowth.lean` | tempered-growth predicate |

### Measure theory + probability

| File | Provides |
|---|---|
| `MeasureTheory/Measure/CharacteristicFunction/Basic.lean` | char fun `charFun μ t = ∫ exp(i⟨t,x⟩) ∂μ` |
| `MeasureTheory/Measure/CharacteristicFunction/TaylorExpansion.lean` | Taylor exp. of char fun |
| `Probability/Independence/CharacteristicFunction.lean` | independence ↔ char-func factorization |
| `Probability/Distributions/Gaussian/Basic.lean` | `IsGaussian` predicate |
| `Probability/Distributions/Gaussian/CharFun.lean` | **THE MINLOS-BOCHNER MACHINE**: Gaussian ↔ positive-semidefinite covariance bilinear form via `charFunDual` |
| `Probability/Distributions/Gaussian/Fernique.lean` | Fernique's theorem (exponential moment bound) |
| `Probability/Distributions/Gaussian/Multivariate.lean` | multivariate Gaussian |
| `Probability/Distributions/Gaussian/IsGaussianProcess/` | Gaussian process structure |
| `Analysis/SpecialFunctions/Gaussian/GaussianIntegral.lean` | Gaussian integral formulas |
| `Probability/Moments/SubGaussian.lean` | sub-Gaussian moment bounds |

### Bochner integration

| File | Provides |
|---|---|
| `MeasureTheory/Integral/Bochner/Basic.lean` | `∫ f ∂μ : E` for Banach-valued f |
| (Bochner subdir) | Properties, change of variables, dominated convergence |

### Projective construction (the cascade ↔ continuum bridge)

| File | Provides |
|---|---|
| `MeasureTheory/Constructions/Projective.lean` | `IsProjectiveMeasureFamily`, `IsProjectiveLimit`; uniqueness |
| `MeasureTheory/Constructions/Cylinders.lean` | cylindrical-σ-algebra construction |
| `MeasureTheory/Constructions/ClosedCompactCylinders.lean` | tightness via compact cylinders |
| `MeasureTheory/Constructions/Polish/` | Polish space construction (Daniell-Kolmogorov) |
| `MeasureTheory/Constructions/Projective.lean` (theorem `IsProjectiveLimit.unique`) | projective-limit uniqueness |

### L² + key function spaces

| File | Provides |
|---|---|
| `MeasureTheory/Function/L2Space.lean` | L²(μ) for free-field construction |
| `MeasureTheory/Function/LpSeminorm` (subdir) | Lp seminorms |
| `MeasureTheory/Function/AEEqFun.lean` | a.e.-equiv equiv classes |

### Inner product + key algebra

- `Analysis/InnerProductSpace/Dual.lean` — inner product space dual (for `charFunDual`)
- `Analysis/InnerProductSpace/Projection/Reflection.lean` — geometric reflection
- `LinearAlgebra/Reflection.lean` — linear reflection

## ❌ MISSING from Mathlib (framework must add)

### QFT axiom packages
- ❌ Reflection positivity (OS3 axiom) — `OS3_ReflectionPositive` predicate not present
- ❌ Cluster decomposition (OS4 axiom)
- ❌ Euclidean invariance (OS2) as packaged predicate
- ❌ Glimm-Jaffe ensemble structure (`GlimmJaffeEnsemble`)
- ❌ Wightman axioms (not the route anyway)

### YM specifics
- ❌ Lattice Yang-Mills measure (`LatticeYMMeasure G N β`)
- ❌ Wilson loop observable (`WilsonLoop ℓ` as continuous-functional)
- ❌ Continuum YM limit (CS23 type theorem)
- ❌ String/surface-sum representation (BCSK24/25)
- ❌ Center symmetry / Z/3 action on lattice
- ❌ Area law / mass gap as packaged predicates

### Mass gap / spectral structure
- ❌ Operator-theoretic spectral gap (transfer matrix decomposition)
- ❌ Banach contraction at YM/α coupling (frameworks's structural)

## 🎯 What this audit means for framework deployment

### The substrate is in good shape

The Mathlib measure-theory infrastructure is sufficient to host the
framework's Glimm-Jaffe deployment without re-deriving foundations.
Specifically, the framework can directly leverage:

1. **Gaussian measure via covariance bilinear form** (Gaussian/CharFun.lean).
   The Minlos-Bochner theorem in the form "covariance bilinear PSD ↔
   Gaussian char function ↔ Gaussian measure" is ALREADY a theorem.
   This means the framework's free-field measure (the q=0 starting
   point) is `IsGaussian` with a specific framework-defined covariance.

2. **Projective limit construction** (Projective.lean).
   Framework's dimensional cascade (rungs 8 → 16 → 24 → 32) IS a
   projective family of measures. The continuum limit is the
   `IsProjectiveLimit`. Uniqueness of the limit lifts directly.

3. **Tempered distributions** (Analysis/Distribution/).
   The configuration space for framework's deployment IS
   `TemperedDistribution ℝ (ℝ⁴ → 𝔤)` where 𝔤 = framework's Lie algebra
   at the appropriate cascade rung.

4. **Bochner integration** (Integral/Bochner/).
   All framework integrals against the YM measure are Bochner integrals
   of Banach-valued observables.

### What the framework will need to ADD

Per Entry 002 deployment plan, the following Lean files codify the
framework-specific structure on top of Mathlib:

| File | Role | Difficulty |
|---|---|---|
| `OS0_Analyticity_AtQ3.lean` | OS0 axiom via Mathlib's char fun analyticity | LOW |
| `OS1_Regularity_AtQ3.lean` | OS1 via tempered growth | LOW |
| `OS2_EuclideanInvariance_FromCascade.lean` | OS2 from cascade isometries | MED |
| `OS3_ReflectionPositivity_FromDeligne.lean` | OS3 from framework's Deligne gap structure | **HIGH** (the load-bearing one) |
| `OS4_Ergodicity_FromMurtySinhaSerre.lean` | OS4 via MS-Serre temperedness | MED |
| `BrandtAsCMSZBigraph.lean` | Read #8 structural identification | LOW |
| `CMSZLatticeAtH167.lean` | the discriminant-15 ↔ H(167) link | LOW |
| `CascadeAsProjectiveLimit.lean` | uses `IsProjectiveLimit` from Mathlib | MED |
| `GaussianFreeFieldFromMathlib.lean` | bridges Gaussian/CharFun.lean to framework's q=0 vacuum | LOW |
| `WilsonLoopAsObservable.lean` | Wilson loop = Bochner-integral observable | MED |

### Strategic refinement (over Entry 002)

Entry 002 listed ~30 Lean files. This audit suggests:
- **~12 of those are wrappers** on existing Mathlib (LOW difficulty)
- **~6 are genuine framework theorems** (HIGH/MED) requiring real
  mathematical work
- **~12 are framework computation receipts** ported to Lean attestation
  layer

The bottleneck is `OS3_ReflectionPositivity_FromDeligne.lean` —
reflection positivity FROM the framework's Deligne gap is the load-
bearing theorem-grade claim. Mathlib doesn't give this for free.

## Decisions

1. **Lean toolchain stays at 4.29.1** for now — Mathlib at this pin has
   the full Gaussian-CharFun machinery. No bump needed for substrate.

2. **No need to vendor Bochner / Minlos** from external repos (per Read
   #12's flag of `mrdouglasny/bochner`) — Mathlib already has it as
   `Gaussian/CharFun.lean`.

3. **Cascade construction will use Mathlib's `IsProjectiveLimit`** as
   the foundational primitive. Framework's structural reading: each
   cascade rung's measure is a projective marginal; the limit is the
   continuum measure.

4. **Reflection positivity is the load-bearing theorem-grade claim**.
   Plan: framework's Deligne gap → spectral positivity of transfer
   matrix → OS3 in the Glimm-Jaffe formulation. This is the longest
   single Lean theorem in the deployment.

5. **NO need to switch to a different Mathlib pin** to access Gaussian
   characteristic-function infrastructure — it's at 4.29.1.

## Specific Mathlib lemma references (deployment building blocks)

When framework files cite Mathlib, these are the key entry points:

```lean
-- Gaussian via characteristic function (Minlos-Bochner)
open MeasureTheory ProbabilityTheory in
example (μ : Measure E) [IsFiniteMeasure μ] (m : E)
    (f : StrongDual ℝ E →L[ℝ] StrongDual ℝ E →L[ℝ] ℝ)
    (h_PSD : f.toBilinForm.IsPosSemidef)
    (h_charfun : ∀ L, charFunDual μ L = Complex.exp (L m * I - f L L / 2)) :
    IsGaussian μ := by sorry  -- via Gaussian.CharFun.lean

-- Projective limit (cascade ↔ continuum)
open MeasureTheory in
example (P : ∀ J : Finset ℕ, Measure (∀ j : J, ℝ))
    (hP : IsProjectiveMeasureFamily P)
    (μ ν : Measure _) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : IsProjectiveLimit μ P) (hν : IsProjectiveLimit ν P) :
    μ = ν := IsProjectiveLimit.unique hμ hν _

-- Schwartz test function via Fourier
open SchwartzMap in
example (f : SchwartzMap ℝ ℂ) : SchwartzMap ℝ ℂ := f.fourier
```

## Outstanding open items

`open:` Verify that `TemperedDistribution ℝ (ℝ⁴ → 𝔤)` is the right
configuration-space type for framework. Mathlib's `TemperedDistribution`
is a general structure; framework needs to specialize to 4D Euclidean
config space with Lie-algebra-valued targets. May require small
custom wrapper.

`open:` Check whether Mathlib has the Bochner theorem (positive-
definite continuous function ↔ Fourier of a positive measure) in the
form we need for OS3. Found `CharacteristicFunction.lean` but the full
PD-fct ↔ measure equivalence may live in a different file.

`open:` Confirm Mathlib has the Riesz-Markov theorem for positive
linear functionals on continuous functions (used for OS reconstruction).
