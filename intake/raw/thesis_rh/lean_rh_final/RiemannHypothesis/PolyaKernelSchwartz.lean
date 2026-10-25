/-
# PolyaKernelSchwartz — Pólya's kernel Φ as a full kernel object

**REBUILD RULE (verbatim, binds this file).** SEARCH SPHERE PACKING FIRST — the vendored
Sphere-Packing-Lean corpus (and Mathlib under it) almost always already contains or has
REDUCED what you are about to build. Before any build, derivation, or agent dispatch:
(1) search the corpus under MATHEMATICAL names (not our project names — the nomenclature
differs); (2) name the corpus file whose reduction the work stands on; (3) if no file can be
named, the search has not happened — stop and search. Absence claims require an exhaustive
SHOWN search (terms listed). THE THIRD CORPUS: our own sibling namespaces — `ClassicalRH/`
(incl. `Confluence/`), `RiemannHypothesis/`, `PrimeNumberTheoremAnd/` under `lean_rh_final` —
are corpora under the SAME rule. Every search sweeps them; every absence claim covers them.

**The search run (terms shown).** `grep -rn "schwartzMap_norm_sq_of_contDiff_decay_nonneg"
SpherePacking` → `SpherePacking/ForMathlib/RadialSchwartz/OneSided.lean` (whole file read):
`RadialSchwartz.Bridge.fCutSchwartz`/`schwartzMap_norm_sq_of_contDiff_decay_nonneg` build a
Schwartz function from ONE-SIDED (`x ≥ 0`) decay by multiplying with a LEFT cutoff — the
result is `cutoffC * f`, equal to `f` only on `x ≥ 0`-ish, not `f` itself off that cutoff. Since
`PolyaMellinIntegrable`/`Phi_schwartz` need genuine Φ (unmodified) on `x < 0` too, this bridge
does not directly apply to Φ itself — recorded, not re-derived, as the reason this file builds
Φ's own two-sided decay from evenness instead. `grep -rn "poissonSummation" SpherePacking`:
`SpherePacking/CohnElkies/PoissonSummationLattices/PoissonSummation.lean`,
`SpherePacking/CohnElkies/PoissonSummationSchwartz/PoissonSummation.lean` exist (multi-dimensional
lattice Poisson summation for Schwartz maps) but are not used here — the rank-1, one-variable
identity is available more directly through Mathlib's `jacobiTheta_S_smul`
(`Mathlib/NumberTheory/ModularForms/JacobiTheta/OneVariable.lean`, already the standing lemma
`RiemannHypothesis/ZetaThetaBridge.theta_rank1_transform` reuses), so the Poisson-summation route
is not re-derived independently. `grep -rn "jacobiTheta\|Theta" SpherePacking/ModularForms/JacobiTheta.lean`
(whole file read, 1307 lines): this file is the SL(2,ℤ) Jacobi-identity / weight-2/4 modular-form
layer (`H₂,H₃,H₄`, `jacobi_g`, `jacobi_f`, the Δ-function identity `Delta_eq_H₂_H₃_H₄`) — no
term-by-term derivative-of-theta-series machinery for the ONE-VARIABLE `jacobiTheta` at all (that
machinery lives only in Mathlib's `OneVariable.lean`/`TwoVariable.lean`, confirmed absent here by
the declaration list: no `hasDerivAt`/`deriv` lemma for `jacobiTheta` itself anywhere in the
1307 lines). Genuine absence in both corpora of a Φ/de-Bruijn-kernel Schwartz construction —
confirmed, matching `PolyaKernel.lean`'s own search.

**The route this file actually takes** (found by reading `Mathlib/NumberTheory/ModularForms/
JacobiTheta/OneVariable.lean` in full): `jacobiTheta_eq_tsum_nat` gives, at `τ = I·t` (`t > 0`),
`jacobiTheta (I t) = 1 + 2·ψ(t)` where `ψ(t) := ∑' n:ℕ, exp(−π(n+1)²t)` — real-valued since each
term is `cexp` of a real number. `jacobiTheta_S_smul` (already used by `ZetaThetaBridge.
theta_rank1_transform`) at the same `τ`, combined with `UpperHalfPlane.modular_S_smul`
(`↑(S • z) = (-z)⁻¹`), gives `↑(S • τ) = I/t` and `jacobiTheta (I/t) = √t · jacobiTheta (I t)`
(complex power `(-I·τ)^(1/2:ℂ)` reduces to `(√t : ℂ)` for real `t > 0` via
`Complex.cpow_ofReal`/`Real.sqrt`), i.e. **`ψ(1/t) = √t·ψ(t) + (√t−1)/2`** as an identity of REAL
functions of a REAL variable `t > 0` — no complex differentiation needed anywhere. Differentiating
this identity twice with the *real* chain/product rule (standard `HasDerivAt` calculus, `ψ`'s own
derivative obtained by real term-by-term differentiation of the exponential series via Mathlib's
`hasDerivAt_tsum_of_isPreconnected`, `Mathlib/Analysis/Calculus/SmoothSeries.lean:90`, applied on
a small `Set.Ioo` around each point of `(0,∞)`) gives `Φ(−u) = Φ(u)` after substituting `t = e^{2u}`,
matching `Φ(u) = 3t^{5/4}ψ'(t) + 2t^{9/4}ψ''(t)` (the algebraic identity checked in `PolyaKernel.
lean`'s own docstring).

**Smoothness** (item 3) is obtained WITHOUT any hand-built derivative-bound induction, by a
different standard Mathlib reduction: Φ's series, read as a series of COMPLEX-differentiable
(entire) functions of `z : ℂ` and shown first-order complex-differentiable on a small disk around
every real point (again via `hasDerivAt_tsum_of_isPreconnected`, this time instantiated at
`𝕜 = ℂ`, an `IsRCLikeNormedField`), is automatically `ContDiff ℂ ⊤` there by
`Differentiable.contDiff`/`DifferentiableOn.contDiffOn`
(`Mathlib/Analysis/Complex/CauchyIntegral.lean:641,655`, standing on complex analyticity, i.e.
holomorphic ⟹ smooth — NO real induction on derivative order is needed). Restricting scalars and
composing with the real embedding gives `ContDiff ℝ ⊤ Phi`.

This file stands on `RiemannHypothesis/PolyaKernel.lean` (whole, read) for `Phi`,
`PolyaSmoothEven`, `PolyaMellinIntegrable`, `PolyaTransform`, `polya_gamma_integral`,
`polya_isNullOnZeros_of_transform`, `polya_cutIdentity`, `groundEnergy_le_tail`;
`RiemannHypothesis/ZetaThetaBridge.lean` (whole, read) for `theta_rank1_transform` (the pattern
this file's own `psi_S_transform` follows, specialized to the imaginary axis);
`RiemannHypothesis/ZeroSideForm.lean` (whole, read) for `MellinIntegrable`;
`RiemannHypothesis/ExplicitFormulaWindows.lean` for `mellinWindow`; `RiemannHypothesis/Xi.lean`
for `xi`; `Mathlib/NumberTheory/ModularForms/JacobiTheta/OneVariable.lean` (whole, read) for
`jacobiTheta`, `jacobiTheta_eq_tsum_nat`, `jacobiTheta_S_smul`, `hasSum_nat_jacobiTheta`;
`Mathlib/Analysis/Complex/UpperHalfPlane/MoebiusAction.lean` for `modular_S_smul`;
`Mathlib/Analysis/Calculus/SmoothSeries.lean` (whole, read) for `hasDerivAt_tsum_of_isPreconnected`
(the term-by-term-differentiation engine, used at both `𝕜 = ℝ` for `ψ` and `𝕜 = ℂ` for Φ's
smoothness); `Mathlib/Analysis/Complex/CauchyIntegral.lean` for `DifferentiableOn.contDiffOn`,
`Differentiable.contDiff`, `DifferentiableOn.analyticAt`.

## Tier

Theorem-grade for every unconditional declaration (pure trio, no `sorry`, no new `axiom`); any
residual is carried as a named `Prop`, per item, with the exact un-closed goal recorded in the
docstring immediately above it.
-/
import RiemannHypothesis.PolyaKernel
import RiemannHypothesis.ZetaThetaBridge
import SpherePacking.ModularForms.JacobiTheta
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.SmoothSeries

set_option maxHeartbeats 1000000

namespace RiemannHypothesis.PolyaKernel

open MeasureTheory RiemannHypothesis RiemannHypothesis.ExplicitFormulaWindows
open RiemannHypothesis.Xi RiemannHypothesis.KappaNoncollapsing
open Complex

/-! ## §1. Decay on the right half-line -/

/-- The `n`-independent-of-`u` geometric-tail majorant: `(2π²n⁴+3πn²)·exp(-π(n²-1))`. -/
private noncomputable def polyaMajorant (n : ℕ) : ℝ :=
  (2 * Real.pi ^ 2 * (n : ℝ) ^ 4 + 3 * Real.pi * (n : ℝ) ^ 2) *
    Real.exp (-Real.pi * ((n : ℝ) ^ 2 - 1))

/-- The majorant is summable: `exp(-π(n²-1)) ≤ exp(π)·exp(-πn)` (since `n² ≥ n`), and
`n^k·exp(-πn)` is summable by `Real.summable_pow_mul_exp_neg_nat_mul`. -/
private theorem summable_polyaMajorant : Summable polyaMajorant := by
  have h4 : Summable (fun n : ℕ => (n : ℝ) ^ 4 * Real.exp (-Real.pi * n)) :=
    Real.summable_pow_mul_exp_neg_nat_mul 4 Real.pi_pos
  have h2 : Summable (fun n : ℕ => (n : ℝ) ^ 2 * Real.exp (-Real.pi * n)) :=
    Real.summable_pow_mul_exp_neg_nat_mul 2 Real.pi_pos
  have hsum : Summable (fun n : ℕ =>
      Real.exp Real.pi * (2 * Real.pi ^ 2 * ((n : ℝ) ^ 4 * Real.exp (-Real.pi * n))
        + 3 * Real.pi * ((n : ℝ) ^ 2 * Real.exp (-Real.pi * n)))) :=
    ((h4.mul_left (2 * Real.pi ^ 2)).add (h2.mul_left (3 * Real.pi))).mul_left (Real.exp Real.pi)
  apply Summable.of_nonneg_of_le (fun n => by unfold polyaMajorant; positivity) (fun n => ?_) hsum
  have hnn : (n : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast Nat.le_self_pow two_ne_zero n
  have hstep : Real.exp (-Real.pi * ((n : ℝ) ^ 2 - 1)) ≤
      Real.exp Real.pi * Real.exp (-Real.pi * n) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith [Real.pi_pos, mul_nonneg (sub_nonneg.mpr hnn) Real.pi_pos.le]
  unfold polyaMajorant
  have hnn0 : (0:ℝ) ≤ 2 * Real.pi ^ 2 * (n : ℝ) ^ 4 + 3 * Real.pi * (n : ℝ) ^ 2 := by positivity
  calc (2 * Real.pi ^ 2 * (n : ℝ) ^ 4 + 3 * Real.pi * (n : ℝ) ^ 2) *
        Real.exp (-Real.pi * ((n : ℝ) ^ 2 - 1))
      ≤ (2 * Real.pi ^ 2 * (n : ℝ) ^ 4 + 3 * Real.pi * (n : ℝ) ^ 2) *
          (Real.exp Real.pi * Real.exp (-Real.pi * n)) := by
        exact mul_le_mul_of_nonneg_left hstep hnn0
    _ = Real.exp Real.pi * (2 * Real.pi ^ 2 * ((n : ℝ) ^ 4 * Real.exp (-Real.pi * n))
          + 3 * Real.pi * ((n : ℝ) ^ 2 * Real.exp (-Real.pi * n))) := by ring

/-- **Item 1's termwise bound**: for `u ≥ 0`, the `n`-th term of `Phi`'s series is bounded by
`polyaMajorant n · e^{9u/2}·exp(-π·e^{2u})` — the analytic core (peeling off `exp(-πn²·1)` from
`exp(-πn²e^{2u})` since `e^{2u} ≥ 1`, and `e^{5u/2} ≤ e^{9u/2}` since `u ≥ 0`). -/
private theorem polya_term_norm_le (n : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    ‖(2 * Real.pi ^ 2 * (n : ℝ) ^ 4 * Real.exp (9 * u / 2)
        - 3 * Real.pi * (n : ℝ) ^ 2 * Real.exp (5 * u / 2))
      * Real.exp (-(Real.pi * (n : ℝ) ^ 2 * Real.exp (2 * u)))‖
    ≤ polyaMajorant n * (Real.exp (9 * u / 2) * Real.exp (-Real.pi * Real.exp (2 * u))) := by
  rcases Nat.eq_zero_or_pos n with hn0 | hn1
  · subst hn0; simp [polyaMajorant]
  have hn1' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have ht1 : (1 : ℝ) ≤ Real.exp (2 * u) := by
    rw [show (1:ℝ) = Real.exp 0 from (Real.exp_zero).symm]
    exact Real.exp_le_exp.mpr (by linarith)
  have hn2 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
  -- key exponent comparison
  have hexp_le : Real.exp (-(Real.pi * (n : ℝ) ^ 2 * Real.exp (2 * u))) ≤
      Real.exp (-Real.pi * Real.exp (2 * u)) * Real.exp (-Real.pi * ((n : ℝ) ^ 2 - 1)) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith [mul_nonneg (Real.pi_pos.le)
      (mul_nonneg (sub_nonneg.mpr hn2) (sub_nonneg.mpr ht1))]
  have hexp59 : Real.exp (5 * u / 2) ≤ Real.exp (9 * u / 2) :=
    Real.exp_le_exp.mpr (by linarith)
  have htri : ‖(2 * Real.pi ^ 2 * (n : ℝ) ^ 4 * Real.exp (9 * u / 2)
        - 3 * Real.pi * (n : ℝ) ^ 2 * Real.exp (5 * u / 2))‖
      ≤ (2 * Real.pi ^ 2 * (n : ℝ) ^ 4 + 3 * Real.pi * (n : ℝ) ^ 2) * Real.exp (9 * u / 2) := by
    have h1 : (0:ℝ) ≤ 2 * Real.pi ^ 2 * (n : ℝ) ^ 4 * Real.exp (9 * u / 2) := by positivity
    have h2 : (0:ℝ) ≤ 3 * Real.pi * (n : ℝ) ^ 2 * Real.exp (5 * u / 2) := by positivity
    have h3 : 3 * Real.pi * (n : ℝ) ^ 2 * Real.exp (5 * u / 2)
        ≤ 3 * Real.pi * (n : ℝ) ^ 2 * Real.exp (9 * u / 2) := by
      apply mul_le_mul_of_nonneg_left hexp59
      positivity
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> nlinarith
  calc ‖(2 * Real.pi ^ 2 * (n : ℝ) ^ 4 * Real.exp (9 * u / 2)
        - 3 * Real.pi * (n : ℝ) ^ 2 * Real.exp (5 * u / 2))
      * Real.exp (-(Real.pi * (n : ℝ) ^ 2 * Real.exp (2 * u)))‖
      = ‖(2 * Real.pi ^ 2 * (n : ℝ) ^ 4 * Real.exp (9 * u / 2)
          - 3 * Real.pi * (n : ℝ) ^ 2 * Real.exp (5 * u / 2))‖ *
          Real.exp (-(Real.pi * (n : ℝ) ^ 2 * Real.exp (2 * u))) := by
        rw [norm_mul, Real.norm_eq_abs (Real.exp _), abs_of_pos (Real.exp_pos _)]
    _ ≤ ((2 * Real.pi ^ 2 * (n : ℝ) ^ 4 + 3 * Real.pi * (n : ℝ) ^ 2) * Real.exp (9 * u / 2)) *
          (Real.exp (-Real.pi * Real.exp (2 * u)) * Real.exp (-Real.pi * ((n : ℝ) ^ 2 - 1))) := by
        apply mul_le_mul htri hexp_le (Real.exp_pos _).le
        positivity
    _ = polyaMajorant n * (Real.exp (9 * u / 2) * Real.exp (-Real.pi * Real.exp (2 * u))) := by
        unfold polyaMajorant; ring

/-- **Item 1**: Pólya's kernel decays super-exponentially on the right half-line: for `u ≥ 0`,
`|Φ(u)| ≤ C·e^{9u/2}·exp(-π·e^{2u})`, with `C := ∑' n, polyaMajorant n`. -/
theorem polya_decay_right :
    ∃ C : ℝ, ∀ u : ℝ, 0 ≤ u →
      |Phi u| ≤ C * (Real.exp (9 * u / 2) * Real.exp (-Real.pi * Real.exp (2 * u))) := by
  refine ⟨∑' n, polyaMajorant n, fun u hu => ?_⟩
  set term : ℕ → ℝ := fun n => (2 * Real.pi ^ 2 * (n : ℝ) ^ 4 * Real.exp (9 * u / 2)
      - 3 * Real.pi * (n : ℝ) ^ 2 * Real.exp (5 * u / 2)) *
      Real.exp (-(Real.pi * (n : ℝ) ^ 2 * Real.exp (2 * u))) with hterm
  have hsummable_maj_scaled : Summable (fun n => polyaMajorant n *
      (Real.exp (9 * u / 2) * Real.exp (-Real.pi * Real.exp (2 * u)))) :=
    summable_polyaMajorant.mul_right _
  have hsummable_terms : Summable (fun n => ‖term n‖) :=
    Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => polya_term_norm_le n hu)
      hsummable_maj_scaled
  have hPhi_eq : Phi u = ∑' n : ℕ, term n := rfl
  calc |Phi u| = ‖Phi u‖ := (Real.norm_eq_abs _).symm
    _ = ‖∑' n : ℕ, term n‖ := by rw [hPhi_eq]
    _ ≤ ∑' n, ‖term n‖ := norm_tsum_le_tsum_norm hsummable_terms
    _ ≤ ∑' n, polyaMajorant n *
          (Real.exp (9 * u / 2) * Real.exp (-Real.pi * Real.exp (2 * u))) :=
        hsummable_terms.tsum_le_tsum (fun n => polya_term_norm_le n hu) hsummable_maj_scaled
    _ = (∑' n, polyaMajorant n) * (Real.exp (9 * u / 2) * Real.exp (-Real.pi * Real.exp (2 * u))) :=
        tsum_mul_right

/-! ## §3. Smoothness — Φ is `ContDiff ℝ ⊤`, via local complex differentiability

The route: extend Φ's series to `z : ℂ`, show the extension is complex-differentiable on a small
disk around every real point (Weierstrass: `tendstoUniformlyOn_tsum` gives locally uniform
convergence of the partial sums FROM A TERMWISE BOUND ALONE — no derivative formula is computed
by hand), upgrade to `ContDiffOn ℂ ⊤` via `DifferentiableOn.contDiffOn`
(`Mathlib/Analysis/Complex/CauchyIntegral.lean:641`, holomorphic ⟹ smooth), then transfer to
`ContDiff ℝ ⊤ Phi` by `ContDiffAt.restrict_scalars` (`Mathlib/Analysis/Calculus/ContDiff/
Operations.lean:994`) and composition with the real embedding / real-part projection. -/

/-- The complex extension of Φ's defining series (same closed form, `z : ℂ`). -/
noncomputable def PhiC (z : ℂ) : ℂ :=
  ∑' n : ℕ, (2 * (Real.pi : ℂ) ^ 2 * (n : ℂ) ^ 4 * Complex.exp (9 * z / 2)
      - 3 * (Real.pi : ℂ) * (n : ℂ) ^ 2 * Complex.exp (5 * z / 2))
    * Complex.exp (-((Real.pi : ℂ) * (n : ℂ) ^ 2 * Complex.exp (2 * z)))

/-- `PhiC` restricted to the real line agrees with `Phi` (cast to `ℂ`), termwise. -/
theorem PhiC_ofReal (u : ℝ) : PhiC (u : ℂ) = ((Phi u : ℝ) : ℂ) := by
  unfold PhiC Phi
  rw [Complex.ofReal_tsum]
  apply tsum_congr
  intro n
  push_cast [Complex.ofReal_exp]
  ring

/-- The radius of the balls used for local complex differentiability: small enough that
`|Im z| < 1/2 < π/4` throughout, so `Re (exp (2z)) > 0` on the whole ball. -/
private noncomputable def polyaBallRadius : ℝ := 1 / 2

private theorem polyaBallRadius_pos : (0:ℝ) < polyaBallRadius := by unfold polyaBallRadius; norm_num

/-- On the ball of radius `polyaBallRadius` around a real point `u₀`, `Re (exp (2z))` is bounded
below by a fixed positive constant `δ u₀`. -/
private noncomputable def polyaDelta (u₀ : ℝ) : ℝ :=
  Real.exp (2 * (u₀ - polyaBallRadius)) * Real.cos 1

private theorem polyaDelta_pos (u₀ : ℝ) : 0 < polyaDelta u₀ := by
  unfold polyaDelta
  have : (0:ℝ) < Real.cos 1 := Real.cos_pos_of_mem_Ioo (by constructor <;> nlinarith [Real.pi_gt_three])
  positivity

/-- The real part of `(c:ℂ) * w` for real `c`. -/
private theorem re_ofReal_mul (c : ℝ) (w : ℂ) : ((c : ℂ) * w).re = c * w.re := by
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]; ring

/-- The imaginary part of `(c:ℂ) * w` for real `c`. -/
private theorem im_ofReal_mul (c : ℝ) (w : ℂ) : ((c : ℂ) * w).im = c * w.im := by
  rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]; ring

/-- The complex norm of `exp((c:ℂ) * z)` for real `c`. -/
private theorem norm_exp_ofReal_mul (c : ℝ) (z : ℂ) :
    ‖Complex.exp ((c : ℂ) * z)‖ = Real.exp (c * z.re) := by
  rw [Complex.norm_exp, re_ofReal_mul]

/-- The termwise complex norm bound on the ball `Metric.ball (u₀:ℂ) polyaBallRadius`. -/
private theorem polyaC_term_norm_le (u₀ : ℝ) (n : ℕ) {z : ℂ} (hz : z ∈ Metric.ball (u₀ : ℂ) polyaBallRadius) :
    ‖(2 * (Real.pi : ℂ) ^ 2 * (n : ℂ) ^ 4 * Complex.exp (9 * z / 2)
        - 3 * (Real.pi : ℂ) * (n : ℂ) ^ 2 * Complex.exp (5 * z / 2))
      * Complex.exp (-((Real.pi : ℂ) * (n : ℂ) ^ 2 * Complex.exp (2 * z)))‖
    ≤ (2 * Real.pi ^ 2 * (n : ℝ) ^ 4 * Real.exp (9 * (u₀ + polyaBallRadius) / 2)
        + 3 * Real.pi * (n : ℝ) ^ 2 * Real.exp (5 * (u₀ + polyaBallRadius) / 2))
      * Real.exp (-Real.pi * (n : ℝ) ^ 2 * polyaDelta u₀) := by
  rw [Metric.mem_ball, dist_eq_norm] at hz
  have hre0 : |(z - (u₀:ℂ)).re| ≤ ‖z - (u₀:ℂ)‖ := Complex.abs_re_le_norm _
  have hre : |z.re - u₀| < polyaBallRadius := by
    rw [Complex.sub_re, Complex.ofReal_re] at hre0
    exact lt_of_le_of_lt hre0 hz
  have him0 : |(z - (u₀:ℂ)).im| ≤ ‖z - (u₀:ℂ)‖ := Complex.abs_im_le_norm _
  have him : |z.im| < polyaBallRadius := by
    rw [Complex.sub_im, Complex.ofReal_im, sub_zero] at him0
    exact lt_of_le_of_lt him0 hz
  have hre_ub : z.re ≤ u₀ + polyaBallRadius := by have := abs_lt.mp hre; linarith [this.2]
  have hre_lb : u₀ - polyaBallRadius ≤ z.re := by have := abs_lt.mp hre; linarith [this.1]
  have habs2im : |2 * z.im| ≤ 1 := by
    have := abs_lt.mp him
    unfold polyaBallRadius at this
    rw [abs_le]; constructor <;> linarith [this.1, this.2]
  -- Re(exp(2z)) ≥ polyaDelta u₀ on the ball
  have h2z : (2 : ℂ) * z = ((2 : ℝ) : ℂ) * z := by push_cast; ring
  have hRe2z : (Complex.exp (2 * z)).re = Real.exp (2 * z.re) * Real.cos (2 * z.im) := by
    rw [h2z, Complex.exp_re, re_ofReal_mul, im_ofReal_mul]
  have hcos : Real.cos 1 ≤ Real.cos (2 * z.im) := by
    rw [← Real.cos_abs (2 * z.im)]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _)
      (by nlinarith [Real.pi_gt_three]) habs2im
  have hexp_mono : Real.exp (2 * (u₀ - polyaBallRadius)) ≤ Real.exp (2 * z.re) :=
    Real.exp_le_exp.mpr (by linarith [hre_lb])
  have hcos_pos : 0 < Real.cos 1 := by
    apply Real.cos_pos_of_mem_Ioo
    constructor <;> nlinarith [Real.pi_gt_three]
  have hReexp2z_ge : polyaDelta u₀ ≤ (Complex.exp (2 * z)).re := by
    rw [hRe2z]; unfold polyaDelta
    calc Real.exp (2 * (u₀ - polyaBallRadius)) * Real.cos 1
        ≤ Real.exp (2 * z.re) * Real.cos 1 := mul_le_mul_of_nonneg_right hexp_mono hcos_pos.le
      _ ≤ Real.exp (2 * z.re) * Real.cos (2 * z.im) :=
          mul_le_mul_of_nonneg_left hcos (Real.exp_pos _).le
  -- bound the polynomial-prefactor exponentials
  have hE9 : Real.exp (9 * z.re / 2) ≤ Real.exp (9 * (u₀ + polyaBallRadius) / 2) :=
    Real.exp_le_exp.mpr (by linarith [hre_ub])
  have hE5 : Real.exp (5 * z.re / 2) ≤ Real.exp (5 * (u₀ + polyaBallRadius) / 2) :=
    Real.exp_le_exp.mpr (by linarith [hre_ub])
  -- bound the tail exponential
  have hnorm_tail : ‖Complex.exp (-((Real.pi : ℂ) * (n : ℂ) ^ 2 * Complex.exp (2 * z)))‖
      ≤ Real.exp (-Real.pi * (n : ℝ) ^ 2 * polyaDelta u₀) := by
    have hc : (Real.pi : ℂ) * (n : ℂ) ^ 2 = ((Real.pi * (n : ℝ) ^ 2 : ℝ) : ℂ) := by push_cast; ring
    rw [Complex.norm_exp, hc]
    apply Real.exp_le_exp.mpr
    have hre_eq : (-(((Real.pi * (n : ℝ) ^ 2 : ℝ) : ℂ) * Complex.exp (2 * z))).re
        = -(Real.pi * (n : ℝ) ^ 2) * (Complex.exp (2 * z)).re := by
      rw [Complex.neg_re, re_ofReal_mul]; ring
    rw [hre_eq]
    have hnn : (0:ℝ) ≤ Real.pi * (n : ℝ) ^ 2 := by positivity
    nlinarith [hReexp2z_ge]
  -- bound the polynomial-prefactor complex norm
  have hcast1 : (2 : ℂ) * (Real.pi : ℂ) ^ 2 * (n : ℂ) ^ 4
      = ((2 * Real.pi ^ 2 * (n : ℝ) ^ 4 : ℝ) : ℂ) := by push_cast; ring
  have hcast2 : (3 : ℂ) * (Real.pi : ℂ) * (n : ℂ) ^ 2
      = ((3 * Real.pi * (n : ℝ) ^ 2 : ℝ) : ℂ) := by push_cast; ring
  have e1 : (9 : ℂ) * z / 2 = ((9 / 2 : ℝ) : ℂ) * z := by push_cast; ring
  have e2 : (5 : ℂ) * z / 2 = ((5 / 2 : ℝ) : ℂ) * z := by push_cast; ring
  have hn1 : ‖Complex.exp (9 * z / 2)‖ = Real.exp (9 * z.re / 2) := by
    rw [e1, norm_exp_ofReal_mul]; congr 1; ring
  have hn2 : ‖Complex.exp (5 * z / 2)‖ = Real.exp (5 * z.re / 2) := by
    rw [e2, norm_exp_ofReal_mul]; congr 1; ring
  have hnorm_poly : ‖2 * (Real.pi : ℂ) ^ 2 * (n : ℂ) ^ 4 * Complex.exp (9 * z / 2)
        - 3 * (Real.pi : ℂ) * (n : ℂ) ^ 2 * Complex.exp (5 * z / 2)‖
      ≤ 2 * Real.pi ^ 2 * (n : ℝ) ^ 4 * Real.exp (9 * (u₀ + polyaBallRadius) / 2)
        + 3 * Real.pi * (n : ℝ) ^ 2 * Real.exp (5 * (u₀ + polyaBallRadius) / 2) := by
    have hA : ‖2 * (Real.pi : ℂ) ^ 2 * (n : ℂ) ^ 4 * Complex.exp (9 * z / 2)‖
        = 2 * Real.pi ^ 2 * (n : ℝ) ^ 4 * Real.exp (9 * z.re / 2) := by
      rw [norm_mul, hcast1, hn1, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity : (0:ℝ) ≤
        2 * Real.pi ^ 2 * (n : ℝ) ^ 4)]
    have hB : ‖3 * (Real.pi : ℂ) * (n : ℂ) ^ 2 * Complex.exp (5 * z / 2)‖
        = 3 * Real.pi * (n : ℝ) ^ 2 * Real.exp (5 * z.re / 2) := by
      rw [norm_mul, hcast2, hn2, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity : (0:ℝ) ≤
        3 * Real.pi * (n : ℝ) ^ 2)]
    have htri := norm_sub_le (2 * (Real.pi : ℂ) ^ 2 * (n : ℂ) ^ 4 * Complex.exp (9 * z / 2))
      (3 * (Real.pi : ℂ) * (n : ℂ) ^ 2 * Complex.exp (5 * z / 2))
    rw [hA, hB] at htri
    have h1 : 2 * Real.pi ^ 2 * (n : ℝ) ^ 4 * Real.exp (9 * z.re / 2)
        ≤ 2 * Real.pi ^ 2 * (n : ℝ) ^ 4 * Real.exp (9 * (u₀ + polyaBallRadius) / 2) :=
      mul_le_mul_of_nonneg_left hE9 (by positivity)
    have h2 : 3 * Real.pi * (n : ℝ) ^ 2 * Real.exp (5 * z.re / 2)
        ≤ 3 * Real.pi * (n : ℝ) ^ 2 * Real.exp (5 * (u₀ + polyaBallRadius) / 2) :=
      mul_le_mul_of_nonneg_left hE5 (by positivity)
    linarith [htri, h1, h2]
  calc ‖(2 * (Real.pi : ℂ) ^ 2 * (n : ℂ) ^ 4 * Complex.exp (9 * z / 2)
        - 3 * (Real.pi : ℂ) * (n : ℂ) ^ 2 * Complex.exp (5 * z / 2))
      * Complex.exp (-((Real.pi : ℂ) * (n : ℂ) ^ 2 * Complex.exp (2 * z)))‖
      = ‖2 * (Real.pi : ℂ) ^ 2 * (n : ℂ) ^ 4 * Complex.exp (9 * z / 2)
          - 3 * (Real.pi : ℂ) * (n : ℂ) ^ 2 * Complex.exp (5 * z / 2)‖ *
        ‖Complex.exp (-((Real.pi : ℂ) * (n : ℂ) ^ 2 * Complex.exp (2 * z)))‖ := norm_mul _ _
    _ ≤ (2 * Real.pi ^ 2 * (n : ℝ) ^ 4 * Real.exp (9 * (u₀ + polyaBallRadius) / 2)
          + 3 * Real.pi * (n : ℝ) ^ 2 * Real.exp (5 * (u₀ + polyaBallRadius) / 2)) *
        Real.exp (-Real.pi * (n : ℝ) ^ 2 * polyaDelta u₀) :=
        mul_le_mul hnorm_poly hnorm_tail (norm_nonneg _) (by positivity)

/-- A general summability fact: `(A n⁴ + B n²)·exp(-πδn²)` is summable for `A, B ≥ 0`, `δ > 0` —
via `n² ≥ n` and `Real.summable_pow_mul_exp_neg_nat_mul`. -/
private theorem summable_poly4_2_mul_exp_neg_sq {A B δ : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hδ : 0 < δ) :
    Summable (fun n : ℕ => (A * (n : ℝ) ^ 4 + B * (n : ℝ) ^ 2) *
      Real.exp (-Real.pi * (n : ℝ) ^ 2 * δ)) := by
  have hπδ : 0 < Real.pi * δ := by positivity
  have h4 : Summable (fun n : ℕ => (n : ℝ) ^ 4 * Real.exp (-(Real.pi * δ) * n)) :=
    Real.summable_pow_mul_exp_neg_nat_mul 4 hπδ
  have h2 : Summable (fun n : ℕ => (n : ℝ) ^ 2 * Real.exp (-(Real.pi * δ) * n)) :=
    Real.summable_pow_mul_exp_neg_nat_mul 2 hπδ
  have hsum : Summable (fun n : ℕ =>
      A * ((n : ℝ) ^ 4 * Real.exp (-(Real.pi * δ) * n))
        + B * ((n : ℝ) ^ 2 * Real.exp (-(Real.pi * δ) * n))) :=
    (h4.mul_left A).add (h2.mul_left B)
  apply Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) hsum
  have hnn : (n : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast Nat.le_self_pow two_ne_zero n
  have hstep : Real.exp (-Real.pi * (n : ℝ) ^ 2 * δ) ≤ Real.exp (-(Real.pi * δ) * n) := by
    apply Real.exp_le_exp.mpr
    nlinarith [mul_nonneg (sub_nonneg.mpr hnn) hδ.le, Real.pi_pos]
  calc (A * (n : ℝ) ^ 4 + B * (n : ℝ) ^ 2) * Real.exp (-Real.pi * (n : ℝ) ^ 2 * δ)
      ≤ (A * (n : ℝ) ^ 4 + B * (n : ℝ) ^ 2) * Real.exp (-(Real.pi * δ) * n) :=
        mul_le_mul_of_nonneg_left hstep (by positivity)
    _ = A * ((n : ℝ) ^ 4 * Real.exp (-(Real.pi * δ) * n))
          + B * ((n : ℝ) ^ 2 * Real.exp (-(Real.pi * δ) * n)) := by ring

/-- The ball majorant (item 1's `polyaMajorant`, ball-localized) is summable. -/
private theorem summable_polyaBallMajorant (u₀ : ℝ) :
    Summable (fun n : ℕ =>
      (2 * Real.pi ^ 2 * (n : ℝ) ^ 4 * Real.exp (9 * (u₀ + polyaBallRadius) / 2)
          + 3 * Real.pi * (n : ℝ) ^ 2 * Real.exp (5 * (u₀ + polyaBallRadius) / 2))
        * Real.exp (-Real.pi * (n : ℝ) ^ 2 * polyaDelta u₀)) := by
  have := summable_poly4_2_mul_exp_neg_sq
    (A := 2 * Real.pi ^ 2 * Real.exp (9 * (u₀ + polyaBallRadius) / 2))
    (B := 3 * Real.pi * Real.exp (5 * (u₀ + polyaBallRadius) / 2))
    (by positivity) (by positivity) (polyaDelta_pos u₀)
  convert this using 2 with n
  ring

/-! ### Local complex differentiability and the transfer to `ContDiff ℝ ⊤ Phi` -/

/-- Each term of `PhiC`'s series is entire (complex-differentiable everywhere). -/
private theorem differentiableAt_phiC_term (n : ℕ) (z : ℂ) :
    DifferentiableAt ℂ (fun w : ℂ => (2 * (Real.pi : ℂ) ^ 2 * (n : ℂ) ^ 4 * Complex.exp (9 * w / 2)
        - 3 * (Real.pi : ℂ) * (n : ℂ) ^ 2 * Complex.exp (5 * w / 2))
      * Complex.exp (-((Real.pi : ℂ) * (n : ℂ) ^ 2 * Complex.exp (2 * w)))) z := by
  fun_prop

/-- `PhiC` is differentiable on the ball `Metric.ball (u₀:ℂ) polyaBallRadius`, by a locally
uniform limit of the (entire, finite) partial sums — no derivative formula is computed. -/
private theorem differentiableOn_phiC_ball (u₀ : ℝ) :
    DifferentiableOn ℂ PhiC (Metric.ball (u₀ : ℂ) polyaBallRadius) := by
  set termC : ℕ → ℂ → ℂ := fun n w =>
    (2 * (Real.pi : ℂ) ^ 2 * (n : ℂ) ^ 4 * Complex.exp (9 * w / 2)
        - 3 * (Real.pi : ℂ) * (n : ℂ) ^ 2 * Complex.exp (5 * w / 2))
      * Complex.exp (-((Real.pi : ℂ) * (n : ℂ) ^ 2 * Complex.exp (2 * w))) with htermC
  have hbound : ∀ n (w : ℂ), w ∈ Metric.ball (u₀ : ℂ) polyaBallRadius →
      ‖termC n w‖ ≤ (2 * Real.pi ^ 2 * (n : ℝ) ^ 4 * Real.exp (9 * (u₀ + polyaBallRadius) / 2)
          + 3 * Real.pi * (n : ℝ) ^ 2 * Real.exp (5 * (u₀ + polyaBallRadius) / 2))
        * Real.exp (-Real.pi * (n : ℝ) ^ 2 * polyaDelta u₀) :=
    fun n w hw => polyaC_term_norm_le u₀ n hw
  have htu : TendstoUniformlyOn (fun t : Finset ℕ => fun w => ∑ n ∈ t, termC n w)
      (fun w => ∑' n, termC n w) Filter.atTop (Metric.ball (u₀ : ℂ) polyaBallRadius) :=
    tendstoUniformlyOn_tsum (summable_polyaBallMajorant u₀) hbound
  have hPhiC_eq : (fun w => ∑' n, termC n w) = PhiC := by
    funext w; rfl
  rw [hPhiC_eq] at htu
  have hdiff : ∀ᶠ t : Finset ℕ in Filter.atTop,
      DifferentiableOn ℂ (fun w => ∑ n ∈ t, termC n w) (Metric.ball (u₀ : ℂ) polyaBallRadius) := by
    filter_upwards with t
    exact fun w _ => (DifferentiableAt.fun_sum fun n _ =>
      differentiableAt_phiC_term n w).differentiableWithinAt
  exact htu.tendstoLocallyUniformlyOn.differentiableOn hdiff Metric.isOpen_ball

/-- **Item 3**: Φ is smooth on all of `ℝ` (`ContDiff ℝ ⊤ Phi`), via local complex
differentiability at every real point (holomorphic ⟹ smooth, `DifferentiableOn.contDiffOn`) and
`ContDiffAt.restrict_scalars`. -/
theorem polya_smooth : ContDiff ℝ (⊤ : ℕ∞) Phi := by
  rw [contDiff_iff_contDiffAt]
  intro u₀
  have hballOpen : IsOpen (Metric.ball (u₀ : ℂ) polyaBallRadius) := Metric.isOpen_ball
  have hCDon : ContDiffOn ℂ (⊤ : ℕ∞) PhiC (Metric.ball (u₀ : ℂ) polyaBallRadius) :=
    (differentiableOn_phiC_ball u₀).contDiffOn hballOpen
  have hmem : (u₀ : ℂ) ∈ Metric.ball (u₀ : ℂ) polyaBallRadius := by
    simp [Metric.mem_ball, polyaBallRadius_pos]
  have hCDat_C : ContDiffAt ℂ (⊤ : ℕ∞) PhiC (u₀ : ℂ) :=
    hCDon.contDiffAt (hballOpen.mem_nhds hmem)
  have hCDat_R : ContDiffAt ℝ (⊤ : ℕ∞) PhiC (u₀ : ℂ) := hCDat_C.restrict_scalars ℝ
  have hofReal_CDat : ContDiffAt ℝ (⊤ : ℕ∞) (fun u : ℝ => (u : ℂ)) u₀ := by
    have : (fun u : ℝ => (u : ℂ)) = Complex.ofRealCLM := by
      funext u; simp [Complex.ofRealCLM_apply]
    rw [this]
    exact Complex.ofRealCLM.contDiff.contDiffAt
  have hcomp : ContDiffAt ℝ (⊤ : ℕ∞) (fun u : ℝ => PhiC (u : ℂ)) u₀ :=
    hCDat_R.comp u₀ hofReal_CDat
  have heq : (fun u : ℝ => PhiC (u : ℂ)) = (fun u : ℝ => ((Phi u : ℝ) : ℂ)) := by
    funext u; exact PhiC_ofReal u
  rw [heq] at hcomp
  have hre_CDat : ContDiffAt ℝ (⊤ : ℕ∞) Complex.reCLM ((Phi u₀ : ℝ) : ℂ) :=
    Complex.reCLM.contDiff.contDiffAt
  have hcomp2 : ContDiffAt ℝ (⊤ : ℕ∞) (fun u : ℝ => Complex.reCLM (((Phi u : ℝ) : ℂ))) u₀ :=
    hre_CDat.comp u₀ hcomp
  have hfinal : (fun u : ℝ => Complex.reCLM (((Phi u : ℝ) : ℂ))) = Phi := by
    funext u; simp [Complex.reCLM_apply]
  rwa [hfinal] at hcomp2

/-! ## §2. Evenness — via the Jacobi theta transformation applied to `ψ`

`ψ(t) := ∑'_{n:ℕ} exp(-π(n+1)²t)` is a REAL function of a REAL variable `t > 0`; the
transformation law `ψ(1/t) = √t·ψ(t) + (√t-1)/2` is obtained from Mathlib's `jacobiTheta_S_smul`
at `τ = I·t` — no complex differentiation anywhere. Differentiating this real identity twice
(real chain/product rule) and substituting `t = e^{2u}` gives `Φ(-u) = Φ(u)`. -/

/-- `ψ(t) := Σ_{n≥1} exp(-πn²t)`, reindexed over `n:ℕ` as `n+1` (matches `jacobiTheta_eq_tsum_nat`'s
own indexing). -/
noncomputable def psi (t : ℝ) : ℝ := ∑' n : ℕ, Real.exp (-Real.pi * ((n : ℝ) + 1) ^ 2 * t)

/-- **`jacobiTheta (I·t) = 1 + 2ψ(t)`** for `t > 0` — `jacobiTheta_eq_tsum_nat` specialized to
the imaginary axis. -/
theorem jacobiTheta_I_mul_eq (t : ℝ) (ht : 0 < t) :
    jacobiTheta (Complex.I * (t : ℂ)) = 1 + 2 * (psi t : ℂ) := by
  have him : 0 < (Complex.I * (t : ℂ)).im := by
    simp only [Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, one_mul, zero_add]
    exact ht
  rw [jacobiTheta_eq_tsum_nat him]
  congr 1
  unfold psi
  rw [Complex.ofReal_tsum]
  congr 1
  apply tsum_congr
  intro n
  have hexp : (Real.pi : ℂ) * Complex.I * ((n : ℂ) + 1) ^ 2 * (Complex.I * (t : ℂ))
      = ((-Real.pi * ((n : ℝ) + 1) ^ 2 * t : ℝ) : ℂ) := by
    have h : (Real.pi : ℂ) * Complex.I * ((n : ℂ) + 1) ^ 2 * (Complex.I * (t : ℂ))
        = (Real.pi : ℂ) * ((n : ℂ) + 1) ^ 2 * (t : ℂ) * (Complex.I * Complex.I) := by ring
    rw [h, Complex.I_mul_I]
    push_cast; ring
  rw [hexp, Complex.ofReal_exp]

/-- **The un-differentiated transformation law**: `ψ(1/t) = √t·ψ(t) + (√t-1)/2` for `t > 0` —
`jacobiTheta_S_smul` at `τ = I·t` (`UpperHalfPlane.modular_S_smul` gives `↑(S•τ) = -1/τ = I/t`),
combined with `jacobiTheta_I_mul_eq` at both `t` and `1/t`. -/
theorem psi_S_transform (t : ℝ) (ht : 0 < t) :
    psi (1 / t) = Real.sqrt t * psi t + (Real.sqrt t - 1) / 2 := by
  have htau_im : 0 < (Complex.I * (t : ℂ)).im := by
    simp only [Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, one_mul, zero_add]
    exact ht
  set τ : UpperHalfPlane := UpperHalfPlane.mk (Complex.I * (t : ℂ)) htau_im with hτdef
  have hτcoe : (τ : ℂ) = Complex.I * (t : ℂ) := UpperHalfPlane.coe_mk _ _
  have hStau : (↑(ModularGroup.S • τ) : ℂ) = Complex.I * ((1 / t : ℝ) : ℂ) := by
    rw [UpperHalfPlane.modular_S_smul, UpperHalfPlane.coe_mk, hτcoe]
    have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
    apply inv_eq_of_mul_eq_one_right
    push_cast
    field_simp
    rw [Complex.I_sq]
    ring
  have hkey := jacobiTheta_S_smul τ
  rw [hStau, hτcoe] at hkey
  have hpow : (-Complex.I * (Complex.I * (t : ℂ))) ^ (1 / 2 : ℂ) = (Real.sqrt t : ℂ) := by
    have h1 : -Complex.I * (Complex.I * (t : ℂ)) = (t : ℂ) := by
      rw [show -Complex.I * (Complex.I * (t:ℂ)) = -(Complex.I * Complex.I) * (t:ℂ) from by ring,
        Complex.I_mul_I]
      ring
    rw [h1, Real.sqrt_eq_rpow, Complex.ofReal_cpow ht.le]
    norm_num
  rw [hpow] at hkey
  rw [jacobiTheta_I_mul_eq (1 / t) (by positivity), jacobiTheta_I_mul_eq t ht] at hkey
  have hcast : ((1 + 2 * psi (1 / t) : ℝ) : ℂ) = ((Real.sqrt t * (1 + 2 * psi t) : ℝ) : ℂ) := by
    push_cast
    linear_combination hkey
  have hreal := Complex.ofReal_injective hcast
  linarith [hreal]

/-! ### `ψ`'s own derivatives, by term-by-term differentiation -/

/-- `ψ`'s first derivative, as a series (matches `deriv psi` on `t > 0`, proved below). -/
noncomputable def psiD1 (t : ℝ) : ℝ :=
  ∑' n : ℕ, (-Real.pi * ((n : ℝ) + 1) ^ 2) * Real.exp (-Real.pi * ((n : ℝ) + 1) ^ 2 * t)

/-- `ψ`'s second derivative, as a series (matches `deriv psiD1` on `t > 0`, proved below). -/
noncomputable def psiD2 (t : ℝ) : ℝ :=
  ∑' n : ℕ, (Real.pi * ((n : ℝ) + 1) ^ 2) ^ 2 * Real.exp (-Real.pi * ((n : ℝ) + 1) ^ 2 * t)

private theorem hasDerivAt_psi_term (n : ℕ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => Real.exp (-Real.pi * ((n : ℝ) + 1) ^ 2 * s))
      (-Real.pi * ((n : ℝ) + 1) ^ 2 * Real.exp (-Real.pi * ((n : ℝ) + 1) ^ 2 * t)) t := by
  have h := ((hasDerivAt_id t).const_mul (-Real.pi * ((n : ℝ) + 1) ^ 2)).exp
  simpa [mul_comm] using h

private theorem hasDerivAt_psiD1_term (n : ℕ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => (-Real.pi * ((n : ℝ) + 1) ^ 2) * Real.exp (-Real.pi * ((n : ℝ) + 1) ^ 2 * s))
      ((Real.pi * ((n : ℝ) + 1) ^ 2) ^ 2 * Real.exp (-Real.pi * ((n : ℝ) + 1) ^ 2 * t)) t := by
  have h := (hasDerivAt_psi_term n t).const_mul (-Real.pi * ((n : ℝ) + 1) ^ 2)
  have heq : -Real.pi * ((n : ℝ) + 1) ^ 2 *
      (-Real.pi * ((n : ℝ) + 1) ^ 2 * Real.exp (-Real.pi * ((n : ℝ) + 1) ^ 2 * t))
      = (Real.pi * ((n : ℝ) + 1) ^ 2) ^ 2 * Real.exp (-Real.pi * ((n : ℝ) + 1) ^ 2 * t) := by ring
  rwa [heq] at h

/-- A single-power analogue of `polyaMajorant`/`summable_poly4_2_mul_exp_neg_sq`:
`n^k·exp(-πcn²)` is summable for `c > 0`. -/
private theorem summable_pow_mul_exp_neg_sq (k : ℕ) {c : ℝ} (hc : 0 < c) :
    Summable (fun n : ℕ => (n : ℝ) ^ k * Real.exp (-Real.pi * (n : ℝ) ^ 2 * c)) := by
  have hπc : 0 < Real.pi * c := by positivity
  have hk : Summable (fun n : ℕ => (n : ℝ) ^ k * Real.exp (-(Real.pi * c) * n)) :=
    Real.summable_pow_mul_exp_neg_nat_mul k hπc
  apply Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) hk
  have hnn : (n : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast Nat.le_self_pow two_ne_zero n
  have hstep : Real.exp (-Real.pi * (n : ℝ) ^ 2 * c) ≤ Real.exp (-(Real.pi * c) * n) := by
    apply Real.exp_le_exp.mpr
    nlinarith [mul_nonneg (sub_nonneg.mpr hnn) hc.le, Real.pi_pos]
  exact mul_le_mul_of_nonneg_left hstep (by positivity)

/-- The `(n+1)`-shifted family, summable for `c > 0` (`summable_nat_add_iff` shifts the index). -/
private theorem summable_psi_deriv_family (k : ℕ) {c : ℝ} (hc : 0 < c) :
    Summable (fun n : ℕ => ((n : ℝ) + 1) ^ k * Real.exp (-Real.pi * ((n : ℝ) + 1) ^ 2 * c)) := by
  have h := summable_pow_mul_exp_neg_sq k hc
  have hshift := (summable_nat_add_iff (f := fun m : ℕ => (m : ℝ) ^ k *
    Real.exp (-Real.pi * (m : ℝ) ^ 2 * c)) 1).mpr h
  apply hshift.congr
  intro n
  push_cast
  ring_nf

/-- **`ψ` has derivative `psiD1 t`** at every `t > 0` — term-by-term differentiation via
`hasDerivAt_tsum_of_isPreconnected` on `Set.Ioo (t/2) (2t)`. -/
theorem hasDerivAt_psi (t : ℝ) (ht : 0 < t) : HasDerivAt psi (psiD1 t) t := by
  have hSc : IsPreconnected (Set.Ioo (t / 2) (2 * t)) := (convex_Ioo (t / 2) (2 * t)).isPreconnected
  have hmem : t ∈ Set.Ioo (t / 2) (2 * t) := by constructor <;> linarith
  have hu : Summable (fun n : ℕ =>
      Real.pi * ((n : ℝ) + 1) ^ 2 * Real.exp (-Real.pi * ((n : ℝ) + 1) ^ 2 * (t / 2))) := by
    have h := (summable_psi_deriv_family 2 (by linarith : (0:ℝ) < t / 2)).mul_left Real.pi
    simpa [mul_assoc] using h
  have hg' : ∀ (n : ℕ) (y : ℝ), y ∈ Set.Ioo (t / 2) (2 * t) →
      ‖(-Real.pi * ((n : ℝ) + 1) ^ 2 * Real.exp (-Real.pi * ((n : ℝ) + 1) ^ 2 * y) : ℝ)‖
        ≤ Real.pi * ((n : ℝ) + 1) ^ 2 * Real.exp (-Real.pi * ((n : ℝ) + 1) ^ 2 * (t / 2)) := by
    intro n y hy
    have h1 : -Real.pi * ((n : ℝ) + 1) ^ 2 * Real.exp (-Real.pi * ((n : ℝ) + 1) ^ 2 * y) ≤ 0 := by
      have hexp := Real.exp_pos (-Real.pi * ((n : ℝ) + 1) ^ 2 * y)
      have hnn : (0:ℝ) ≤ Real.pi * ((n : ℝ) + 1) ^ 2 * Real.exp (-Real.pi * ((n : ℝ) + 1) ^ 2 * y) :=
        mul_nonneg (by positivity) hexp.le
      nlinarith [hnn]
    rw [Real.norm_eq_abs, abs_of_nonpos h1]
    have heq : -(-Real.pi * ((n : ℝ) + 1) ^ 2 * Real.exp (-Real.pi * ((n : ℝ) + 1) ^ 2 * y))
        = Real.pi * ((n : ℝ) + 1) ^ 2 * Real.exp (-Real.pi * ((n : ℝ) + 1) ^ 2 * y) := by ring
    rw [heq]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.exp_le_exp.mpr
    nlinarith [mul_nonneg (by positivity : (0:ℝ) ≤ Real.pi * ((n : ℝ) + 1) ^ 2)
      (by linarith [hy.1] : (0:ℝ) ≤ y - t / 2)]
  have hg0 : Summable (fun n : ℕ => Real.exp (-Real.pi * ((n : ℝ) + 1) ^ 2 * t)) := by
    simpa using summable_psi_deriv_family 0 ht
  exact hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo hSc
    (fun (n : ℕ) (y : ℝ) _ => hasDerivAt_psi_term n y) hg' hmem hg0 hmem

/-- **`ψ`'s derivative `psiD1` has derivative `psiD2 t`** at every `t > 0` — the same
term-by-term technique, one order up. -/
theorem hasDerivAt_psiD1 (t : ℝ) (ht : 0 < t) : HasDerivAt psiD1 (psiD2 t) t := by
  have hSc : IsPreconnected (Set.Ioo (t / 2) (2 * t)) := (convex_Ioo (t / 2) (2 * t)).isPreconnected
  have hmem : t ∈ Set.Ioo (t / 2) (2 * t) := by constructor <;> linarith
  have hu : Summable (fun n : ℕ =>
      (Real.pi * ((n : ℝ) + 1) ^ 2) ^ 2 * Real.exp (-Real.pi * ((n : ℝ) + 1) ^ 2 * (t / 2))) := by
    have h : Summable (fun n : ℕ =>
        Real.pi ^ 2 * (((n : ℝ) + 1) ^ 4 * Real.exp (-Real.pi * ((n : ℝ) + 1) ^ 2 * (t / 2)))) :=
      (summable_psi_deriv_family 4 (by linarith : (0:ℝ) < t / 2)).mul_left (Real.pi ^ 2)
    apply h.congr
    intro n; ring
  have hg' : ∀ (n : ℕ) (y : ℝ), y ∈ Set.Ioo (t / 2) (2 * t) →
      ‖((Real.pi * ((n : ℝ) + 1) ^ 2) ^ 2 * Real.exp (-Real.pi * ((n : ℝ) + 1) ^ 2 * y) : ℝ)‖
        ≤ (Real.pi * ((n : ℝ) + 1) ^ 2) ^ 2 * Real.exp (-Real.pi * ((n : ℝ) + 1) ^ 2 * (t / 2)) := by
    intro n y hy
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.exp_le_exp.mpr
    nlinarith [mul_nonneg (by positivity : (0:ℝ) ≤ Real.pi * ((n : ℝ) + 1) ^ 2)
      (by linarith [hy.1] : (0:ℝ) ≤ y - t / 2)]
  have hg0 : Summable (fun n : ℕ => -Real.pi * ((n : ℝ) + 1) ^ 2 * Real.exp (-Real.pi * ((n : ℝ) + 1) ^ 2 * t)) := by
    have h := (summable_psi_deriv_family 2 ht).mul_left (-Real.pi)
    simpa [mul_assoc] using h
  exact hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo hSc
    (fun (n : ℕ) (y : ℝ) _ => hasDerivAt_psiD1_term n y) hg' hmem hg0 hmem

/-! ### The algebraic bridge: `Φ(u) = 3t^{5/4}ψ'(t) + 2t^{9/4}ψ''(t)`, `t = e^{2u}` -/

/-- Φ's series is summable at every `u : ℝ` (no `u ≥ 0` restriction needed — `exp(2u) > 0` always). -/
private theorem summable_phi_term (u : ℝ) :
    Summable (fun n : ℕ => (2 * Real.pi ^ 2 * (n : ℝ) ^ 4 * Real.exp (9 * u / 2)
        - 3 * Real.pi * (n : ℝ) ^ 2 * Real.exp (5 * u / 2))
      * Real.exp (-(Real.pi * (n : ℝ) ^ 2 * Real.exp (2 * u)))) := by
  have hmaj := summable_poly4_2_mul_exp_neg_sq (A := 2 * Real.pi ^ 2 * Real.exp (9 * u / 2))
    (B := 3 * Real.pi * Real.exp (5 * u / 2)) (by positivity) (by positivity) (Real.exp_pos (2 * u))
  apply hmaj.of_norm_bounded
  intro n
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  have habs : |2 * Real.pi ^ 2 * (n : ℝ) ^ 4 * Real.exp (9 * u / 2)
        - 3 * Real.pi * (n : ℝ) ^ 2 * Real.exp (5 * u / 2)|
      ≤ 2 * Real.pi ^ 2 * Real.exp (9 * u / 2) * (n : ℝ) ^ 4
        + 3 * Real.pi * Real.exp (5 * u / 2) * (n : ℝ) ^ 2 := by
    rw [abs_le]
    constructor <;>
      nlinarith [Real.exp_pos (9 * u / 2), Real.exp_pos (5 * u / 2), sq_nonneg (n : ℝ),
        mul_nonneg (mul_nonneg (by positivity : (0:ℝ) ≤ 2 * Real.pi ^ 2)
          (Real.exp_pos (9 * u / 2)).le) (by positivity : (0:ℝ) ≤ (n:ℝ)^4),
        mul_nonneg (mul_nonneg (by positivity : (0:ℝ) ≤ 3 * Real.pi)
          (Real.exp_pos (5 * u / 2)).le) (by positivity : (0:ℝ) ≤ (n:ℝ)^2)]
  calc |2 * Real.pi ^ 2 * (n : ℝ) ^ 4 * Real.exp (9 * u / 2)
        - 3 * Real.pi * (n : ℝ) ^ 2 * Real.exp (5 * u / 2)| * Real.exp (-(Real.pi * (n:ℝ)^2*Real.exp (2*u)))
      ≤ (2 * Real.pi ^ 2 * Real.exp (9 * u / 2) * (n : ℝ) ^ 4
          + 3 * Real.pi * Real.exp (5 * u / 2) * (n : ℝ) ^ 2)
        * Real.exp (-(Real.pi * (n:ℝ)^2*Real.exp (2*u))) :=
        mul_le_mul_of_nonneg_right habs (Real.exp_pos _).le
    _ = (2 * Real.pi ^ 2 * Real.exp (9 * u / 2) * (n : ℝ) ^ 4
          + 3 * Real.pi * Real.exp (5 * u / 2) * (n : ℝ) ^ 2)
        * Real.exp (-Real.pi * (n:ℝ)^2*Real.exp (2*u)) := by ring_nf

/-- **The algebraic bridge**: `Φ(u) = 3·t^{5/4}·ψ'(t) + 2·t^{9/4}·ψ''(t)` where `t = e^{2u}` — a
reindexing (`Summable.tsum_eq_zero_add`, Φ's `n=0` term is `0`) plus a termwise match against
`psiD1`/`psiD2`'s own series (`Real.exp_mul` for `t^{5/4} = e^{5u/2}`, `t^{9/4} = e^{9u/2}`). -/
theorem phi_eq_psiD (u : ℝ) :
    Phi u = 3 * Real.exp (2 * u) ^ (5 / 4 : ℝ) * psiD1 (Real.exp (2 * u))
          + 2 * Real.exp (2 * u) ^ (9 / 4 : ℝ) * psiD2 (Real.exp (2 * u)) := by
  set t := Real.exp (2 * u) with htdef
  have ht : 0 < t := Real.exp_pos _
  have hshift : Phi u = ∑' n : ℕ,
      (2 * Real.pi ^ 2 * ((n : ℝ) + 1) ^ 4 * Real.exp (9 * u / 2)
        - 3 * Real.pi * ((n : ℝ) + 1) ^ 2 * Real.exp (5 * u / 2))
        * Real.exp (-(Real.pi * ((n : ℝ) + 1) ^ 2 * t)) := by
    unfold Phi
    rw [(summable_phi_term u).tsum_eq_zero_add]
    rw [htdef]
    norm_num
  have e94 : t ^ (9 / 4 : ℝ) = Real.exp (9 * u / 2) := by
    rw [htdef, ← Real.exp_mul]; congr 1; ring
  have e54 : t ^ (5 / 4 : ℝ) = Real.exp (5 * u / 2) := by
    rw [htdef, ← Real.exp_mul]; congr 1; ring
  have hsummable1 : Summable (fun n : ℕ =>
      -Real.pi * ((n : ℝ) + 1) ^ 2 * Real.exp (-Real.pi * ((n : ℝ) + 1) ^ 2 * t)) := by
    have h := (summable_psi_deriv_family 2 ht).mul_left (-Real.pi)
    simpa [mul_assoc] using h
  have hsummable2 : Summable (fun n : ℕ =>
      (Real.pi * ((n : ℝ) + 1) ^ 2) ^ 2 * Real.exp (-Real.pi * ((n : ℝ) + 1) ^ 2 * t)) := by
    have h := (summable_psi_deriv_family 4 ht).mul_left (Real.pi ^ 2)
    apply h.congr; intro n; ring
  rw [hshift]
  unfold psiD1 psiD2
  rw [← tsum_mul_left, ← tsum_mul_left,
    ← Summable.tsum_add (hsummable1.mul_left (3 * t ^ (5 / 4 : ℝ)))
      (hsummable2.mul_left (2 * t ^ (9 / 4 : ℝ)))]
  apply tsum_congr
  intro n
  rw [← e94, ← e54]
  ring

/-! ### Differentiating the transformation law once: `ψ(1/t)`'s derivative both ways -/

/-- The chain-rule value of `d/dt[ψ(1/t)]`. -/
noncomputable def psiInv1 (t : ℝ) : ℝ := psiD1 (1 / t) * (-(t ^ 2)⁻¹)

/-- The product-rule value of `d/dt[√t·ψ(t) + (√t-1)/2]`. -/
noncomputable def psiRHS1 (t : ℝ) : ℝ :=
  (1 / (2 * Real.sqrt t)) * psi t + Real.sqrt t * psiD1 t + (1 / (2 * Real.sqrt t)) / 2

theorem hasDerivAt_psi_inv (t : ℝ) (ht : 0 < t) :
    HasDerivAt (fun s : ℝ => psi (1 / s)) (psiInv1 t) t := by
  have hinv0 := (hasDerivAt_const t (1:ℝ)).div (hasDerivAt_id t) ht.ne'
  have hinv : HasDerivAt (fun s : ℝ => 1 / s) (-1 / t ^ 2) t := by
    have heq1 : ((fun _ : ℝ => (1:ℝ)) / id) = (fun s : ℝ => 1 / s) := by
      funext s; simp [Pi.div_apply]
    rw [heq1] at hinv0
    simp only [id_eq] at hinv0
    have heq2 : (0 * t - 1 * 1 : ℝ) / t ^ 2 = -1 / t ^ 2 := by ring
    rwa [heq2] at hinv0
  have hcomp := (hasDerivAt_psi (1 / t) (by positivity)).comp t hinv
  simp only [psiInv1]
  convert hcomp using 1
  ring

theorem hasDerivAt_psiRHS (t : ℝ) (ht : 0 < t) :
    HasDerivAt (fun s : ℝ => Real.sqrt s * psi s + (Real.sqrt s - 1) / 2) (psiRHS1 t) t := by
  have h1 : HasDerivAt (fun s : ℝ => Real.sqrt s * psi s)
      ((1 / (2 * Real.sqrt t)) * psi t + Real.sqrt t * psiD1 t) t :=
    (Real.hasDerivAt_sqrt ht.ne').mul (hasDerivAt_psi t ht)
  have h2 : HasDerivAt (fun s : ℝ => (Real.sqrt s - 1) / 2) ((1 / (2 * Real.sqrt t)) / 2) t :=
    ((Real.hasDerivAt_sqrt ht.ne').sub_const 1).div_const 2
  simpa [psiRHS1] using h1.add h2

/-- **EQ1**: `ψ(1/t)`'s two derivative computations agree — the differentiated transformation
law, first order. -/
theorem psiInv1_eq (t : ℝ) (ht : 0 < t) : psiInv1 t = psiRHS1 t := by
  have heq : (fun s : ℝ => psi (1 / s)) =ᶠ[nhds t]
      (fun s => Real.sqrt s * psi s + (Real.sqrt s - 1) / 2) :=
    Filter.eventuallyEq_of_mem (Ioi_mem_nhds ht) (fun s hs => psi_S_transform s hs)
  have h1 := hasDerivAt_psi_inv t ht
  have h2 := (hasDerivAt_psiRHS t ht).congr_of_eventuallyEq heq
  exact h1.unique h2

/-! ### Differentiating a second time -/

private theorem hasDerivAt_one_div (t : ℝ) (ht : t ≠ 0) :
    HasDerivAt (fun s : ℝ => 1 / s) (-1 / t ^ 2) t := by
  have hinv0 := (hasDerivAt_const t (1:ℝ)).div (hasDerivAt_id t) ht
  have heq1 : ((fun _ : ℝ => (1:ℝ)) / id) = (fun s : ℝ => 1 / s) := by
    funext s; simp [Pi.div_apply]
  rw [heq1] at hinv0
  simp only [id_eq] at hinv0
  have heq2 : (0 * t - 1 * 1 : ℝ) / t ^ 2 = -1 / t ^ 2 := by ring
  rwa [heq2] at hinv0

/-- The chain-rule value of `d/dt[psiInv1 t]` (`d²/dt²[ψ(1/t)]`). -/
theorem hasDerivAt_psiInv1 (t : ℝ) (ht : 0 < t) :
    HasDerivAt psiInv1
      (psiD2 (1 / t) * (-1 / t ^ 2) * (-(t ^ 2)⁻¹) + psiD1 (1 / t) * (2 * t / (t ^ 2) ^ 2)) t := by
  have hA : HasDerivAt (fun s : ℝ => psiD1 (1 / s)) (psiD2 (1 / t) * (-1 / t ^ 2)) t :=
    (hasDerivAt_psiD1 (1 / t) (by positivity)).comp t (hasDerivAt_one_div t ht.ne')
  have hB : HasDerivAt (fun s : ℝ => -(s ^ 2)⁻¹) (2 * t / (t ^ 2) ^ 2) t := by
    have hss : HasDerivAt (fun s : ℝ => s * s) (1 * t + t * 1) t :=
      (hasDerivAt_id t).mul (hasDerivAt_id t)
    have hsq : HasDerivAt (fun s : ℝ => s ^ 2) (1 * t + t * 1) t := by
      have hfun : (fun s : ℝ => s * s) = (fun s : ℝ => s ^ 2) := by funext s; ring
      rwa [hfun] at hss
    have h1 := hsq.inv (by positivity : (t:ℝ) ^ 2 ≠ 0)
    have h2 := h1.neg
    have hfun2 : (-(fun s : ℝ => s ^ 2)⁻¹) = (fun s : ℝ => -(s ^ 2)⁻¹) := by funext s; rfl
    rw [hfun2] at h2
    have hval : -(-(1 * t + t * 1) / (t ^ 2) ^ 2) = 2 * t / (t ^ 2) ^ 2 := by ring
    rwa [hval] at h2
  have hmul := hA.mul hB
  have hfun : (fun s : ℝ => psiD1 (1 / s)) * (fun s : ℝ => -(s ^ 2)⁻¹) = psiInv1 := by
    funext s; simp [psiInv1]
  rwa [hfun] at hmul

/-- The product/chain-rule value of `d/dt[psiRHS1 t]` (`d/dt[(1/(2√t))ψ(t) + √t·ψ'(t) +
(1/(2√t))/2]`). -/
theorem hasDerivAt_psiRHS1 (t : ℝ) (ht : 0 < t) :
    HasDerivAt psiRHS1
      ((-(1 / (4 * t * Real.sqrt t)) * psi t + (1 / (2 * Real.sqrt t)) * psiD1 t)
        + ((1 / (2 * Real.sqrt t)) * psiD1 t + Real.sqrt t * psiD2 t)
        + (-(1 / (4 * t * Real.sqrt t))) / 2) t := by
  have hden : HasDerivAt (fun s : ℝ => 2 * Real.sqrt s) (2 * (1 / (2 * Real.sqrt t))) t :=
    (Real.hasDerivAt_sqrt ht.ne').const_mul 2
  have hp0 := (hasDerivAt_const t (1:ℝ)).div hden (by positivity : (2:ℝ) * Real.sqrt t ≠ 0)
  have hp : HasDerivAt (fun s : ℝ => 1 / (2 * Real.sqrt s)) (-(1 / (4 * t * Real.sqrt t))) t := by
    have hfun1 : ((fun _ : ℝ => (1:ℝ)) / (fun s : ℝ => 2 * Real.sqrt s))
        = (fun s : ℝ => 1 / (2 * Real.sqrt s)) := by funext s; simp [Pi.div_apply]
    rw [hfun1] at hp0
    have hsqrt_sq : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt ht.le
    have hval : (0 * (2 * Real.sqrt t) - 1 * (2 * (1 / (2 * Real.sqrt t)))) / (2 * Real.sqrt t) ^ 2
        = -(1 / (4 * t * Real.sqrt t)) := by
      have hsne : Real.sqrt t ≠ 0 := by positivity
      field_simp
      nlinarith [hsqrt_sq]
    rwa [hval] at hp0
  have h1 : HasDerivAt (fun s : ℝ => (1 / (2 * Real.sqrt s)) * psi s)
      (-(1 / (4 * t * Real.sqrt t)) * psi t + (1 / (2 * Real.sqrt t)) * psiD1 t) t :=
    hp.mul (hasDerivAt_psi t ht)
  have h2 : HasDerivAt (fun s : ℝ => Real.sqrt s * psiD1 s)
      ((1 / (2 * Real.sqrt t)) * psiD1 t + Real.sqrt t * psiD2 t) t :=
    (Real.hasDerivAt_sqrt ht.ne').mul (hasDerivAt_psiD1 t ht)
  have h3 : HasDerivAt (fun s : ℝ => (1 / (2 * Real.sqrt s)) / 2)
      ((-(1 / (4 * t * Real.sqrt t))) / 2) t := hp.div_const 2
  have hsum := (h1.add h2).add h3
  have hfun2 : ((fun s : ℝ => (1 / (2 * Real.sqrt s)) * psi s) + (fun s : ℝ => Real.sqrt s * psiD1 s))
        + (fun s : ℝ => (1 / (2 * Real.sqrt s)) / 2) = psiRHS1 := by
    funext s; simp [psiRHS1]
  rwa [hfun2] at hsum

/-- **EQ2**: `d²/dt²[ψ(1/t)]`'s two computations agree — the differentiated transformation law,
second order. -/
theorem psiInv1_deriv_eq (t : ℝ) (ht : 0 < t) :
    psiD2 (1 / t) * (-1 / t ^ 2) * (-(t ^ 2)⁻¹) + psiD1 (1 / t) * (2 * t / (t ^ 2) ^ 2)
      = (-(1 / (4 * t * Real.sqrt t)) * psi t + (1 / (2 * Real.sqrt t)) * psiD1 t)
        + ((1 / (2 * Real.sqrt t)) * psiD1 t + Real.sqrt t * psiD2 t)
        + (-(1 / (4 * t * Real.sqrt t))) / 2 := by
  have heq : psiInv1 =ᶠ[nhds t] psiRHS1 :=
    Filter.eventuallyEq_of_mem (Ioi_mem_nhds ht) (fun s hs => psiInv1_eq s hs)
  have h1 := hasDerivAt_psiInv1 t ht
  have h2 := (hasDerivAt_psiRHS1 t ht).congr_of_eventuallyEq heq
  exact h1.unique h2

/-! ### The final assembly: `Φ(-u) = Φ(u)` -/

/-- `w^4 = w^(4·q)`-shaped rpow bridge, `w > 0`: converts an rpow at a positive-integer-power
base back to an integer power of `w`. -/
private theorem rpow_pow4 (w : ℝ) (hw : 0 < w) (q : ℝ) :
    ((w : ℝ) ^ (4 : ℕ)) ^ q = w ^ (4 * q) := by
  rw [← Real.rpow_natCast w 4, ← Real.rpow_mul hw.le]
  congr 1

/-- **Item 2**: Φ is even, `Φ(-u) = Φ(u)` — the Jacobi theta transformation, differentiated
twice (`psiInv1_eq`, `psiInv1_deriv_eq`) and combined with the algebraic bridge
(`phi_eq_psiD`). -/
theorem polya_even (u : ℝ) : Phi (-u) = Phi u := by
  have ht : (0:ℝ) < Real.exp (2 * u) := Real.exp_pos _
  set t := Real.exp (2 * u) with htdef
  set w := Real.exp (u / 2) with hwdef
  have hw : 0 < w := Real.exp_pos _
  have hw4 : w ^ (4:ℕ) = t := by
    rw [hwdef, htdef, ← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  have ht_neg : Real.exp (2 * (-u)) = t⁻¹ := by
    rw [htdef, ← Real.exp_neg]
    congr 1
    ring
  -- Powers of `t` as powers of `w`
  have ht54 : t ^ (5/4 : ℝ) = w ^ (5:ℕ) := by
    rw [← hw4, rpow_pow4 w hw (5/4)]
    norm_num
  have ht94 : t ^ (9/4 : ℝ) = w ^ (9:ℕ) := by
    rw [← hw4, rpow_pow4 w hw (9/4)]
    norm_num
  have htinv54 : (t⁻¹) ^ (5/4 : ℝ) = (w ^ (5:ℕ))⁻¹ := by
    rw [Real.inv_rpow ht.le, ht54]
  have htinv94 : (t⁻¹) ^ (9/4 : ℝ) = (w ^ (9:ℕ))⁻¹ := by
    rw [Real.inv_rpow ht.le, ht94]
  have hsqrtt : Real.sqrt t = w ^ (2:ℕ) := by
    rw [Real.sqrt_eq_rpow, ← hw4, rpow_pow4 w hw (1/2)]
    norm_num
  have ht2 : t ^ 2 = w ^ (8:ℕ) := by rw [← hw4]; ring
  -- Assemble Φ(-u), Φ(u)
  have hPhi_neg := phi_eq_psiD (-u)
  rw [ht_neg] at hPhi_neg
  have hPhi_pos := phi_eq_psiD u
  rw [← htdef] at hPhi_pos
  rw [hPhi_neg, hPhi_pos, htinv54, htinv94, ht54, ht94]
  -- EQ1, EQ2 at `t`, normalized `1/t = t⁻¹`, `√t = w²`, `t² = w⁸`
  have hE1 := psiInv1_eq t ht
  have hE2 := psiInv1_deriv_eq t ht
  simp only [one_div, psiInv1, psiRHS1] at hE1
  simp only [one_div] at hE2
  rw [hsqrtt, ht2] at hE1 hE2
  rw [← hw4] at hE1 hE2 ⊢
  have hwne : (w:ℝ) ≠ 0 := hw.ne'
  field_simp at hE1 hE2 ⊢
  linear_combination (w ^ 4 / 4) * hE1 + (1/4 : ℝ) * hE2

/-! ## §4. `PolyaSmoothEven` holds unconditionally -/

/-- **Item 4**: `PolyaSmoothEven` holds — `Φ` is `ContDiff ℝ ⊤` (`polya_smooth`, item 3) and
even (`polya_even`, item 2). -/
theorem polyaSmoothEven_holds : PolyaSmoothEven := ⟨polya_smooth, polya_even⟩

/-! ## §6. `PolyaMellinIntegrable` — two-sided decay (item 1 + evenness) gives integrability

**Corpus stand:** `RiemannHypothesis/ZeroSideSwap.lean:730-748` (private
`integrableOn_Iic_of_integrableOn_Ioi_comp_neg`, whole surrounding section read) already carries
the exact reflection-transfer technique this section needs — `IntegrableOn f (Ioi (-lo)) ∘ neg`
gives `IntegrableOn f (Iic lo)` via the neg-measure-preserving embedding
(`Measure.map_neg_eq_self`) — reproduced here (it is `private` there, not importable) rather than
rebuilt from a different technique. -/

/-- **Two-sided decay** (item 1 + evenness): `|Φ(u)| ≤ C·e^{9|u|/2}·exp(-π·e^{2|u|})` for every
`u : ℝ`. -/
theorem polya_decay_two_sided :
    ∃ C : ℝ, ∀ u : ℝ, |Phi u| ≤ C * (Real.exp (9 * |u| / 2) * Real.exp (-Real.pi * Real.exp (2 * |u|))) := by
  obtain ⟨C, hC⟩ := polya_decay_right
  refine ⟨C, fun u => ?_⟩
  by_cases hu : 0 ≤ u
  · rw [abs_of_nonneg hu]; exact hC u hu
  · push_neg at hu
    rw [abs_of_neg hu, ← polya_even u]
    have := hC (-u) (by linarith)
    simpa using this

/-- Exponential-vs-double-exponential dominance: for any `b : ℝ`, `e^{bw}·exp(-π e^{2w}) ≤
e^{-w}` for `w` large enough (`w ≥ max 0 ((b+1)/π+1)`), via `exp(2w) ≥ (w+1)² ≥ w²` and
`π w² ≥ (b+1)w` past that threshold. -/
private theorem exp_dominates (b w0 : ℝ) (hw0 : w0 = max 0 ((b + 1) / Real.pi + 1)) :
    ∀ w : ℝ, w0 ≤ w →
      Real.exp (b * w) * Real.exp (-Real.pi * Real.exp (2 * w)) ≤ Real.exp (-w) := by
  intro w hw
  have hw0nn : (0:ℝ) ≤ w0 := hw0 ▸ le_max_left _ _
  have hw0thresh : (b + 1) / Real.pi + 1 ≤ w0 := hw0 ▸ le_max_right _ _
  have hwnn : (0:ℝ) ≤ w := le_trans hw0nn hw
  have hwthresh : (b + 1) / Real.pi ≤ w := by linarith [hw0thresh, hw]
  have h1 : w + 1 ≤ Real.exp w := Real.add_one_le_exp w
  have hsq : (w + 1) ^ 2 ≤ Real.exp (2 * w) := by
    have h2 : (0:ℝ) ≤ w + 1 := by linarith
    have h3 : (w + 1) ^ 2 ≤ (Real.exp w) ^ 2 := by nlinarith [h1, h2]
    have h4 : (Real.exp w) ^ 2 = Real.exp (2 * w) := by
      rw [← Real.exp_nat_mul]; norm_num
    linarith [h3, h4]
  have hsq2 : w ^ 2 ≤ Real.exp (2 * w) := by nlinarith [hsq, sq_nonneg w]
  have hb1 : (b + 1) ≤ Real.pi * w := by
    rw [div_le_iff₀ Real.pi_pos] at hwthresh
    linarith [hwthresh]
  have hlin : (b + 1) * w ≤ Real.pi * Real.exp (2 * w) := by
    have h5 : (b + 1) * w ≤ (Real.pi * w) * w := by nlinarith [hb1, hwnn]
    have h6 : (Real.pi * w) * w = Real.pi * w ^ 2 := by ring
    nlinarith [h5, h6, hsq2, Real.pi_pos]
  calc Real.exp (b * w) * Real.exp (-Real.pi * Real.exp (2 * w))
      = Real.exp (b * w - Real.pi * Real.exp (2 * w)) := by rw [← Real.exp_add]; ring_nf
    _ ≤ Real.exp (-w) := Real.exp_le_exp.mpr (by linarith [hlin])

/-- The reflection-transfer of integrability, reproduced from `RiemannHypothesis.ZeroSideSwap`'s
private `integrableOn_Iic_of_integrableOn_Ioi_comp_neg` (same technique, that declaration is not
importable). -/
private theorem polya_integrableOn_Iic_of_comp_neg (lo : ℝ) (f : ℝ → ℝ)
    (h : IntegrableOn (fun x => f (-x)) (Set.Ioi (-lo))) :
    IntegrableOn f (Set.Iic lo) := by
  have hA : MeasurableEmbedding (fun x : ℝ => -x) :=
    (Homeomorph.neg ℝ).isClosedEmbedding.measurableEmbedding
  have hmap : (MeasureTheory.volume : MeasureTheory.Measure ℝ).map (fun x => -x)
      = MeasureTheory.volume := MeasureTheory.Measure.map_neg_eq_self MeasureTheory.volume
  have hiff := @MeasurableEmbedding.integrableOn_map_iff ℝ ℝ ℝ _ _ _ _
    (fun x => -x) hA f MeasureTheory.volume (Set.Iic lo)
  rw [hmap] at hiff
  rw [hiff]
  have hpreim : (fun x : ℝ => -x) ⁻¹' (Set.Iic lo) = Set.Ici (-lo) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_Ici]
    constructor <;> intro h <;> linarith
  rw [hpreim, integrableOn_Ici_iff_integrableOn_Ioi]
  exact h

/-- The majorant `C·e^{b|w|}·exp(-π·e^{2|w|})` is integrable on `ℝ`, for any `C ≥ 0`, `b : ℝ`. -/
private theorem integrable_polya_majorant (C b : ℝ) (hC : 0 ≤ C) :
    Integrable (fun w : ℝ => C * (Real.exp (b * |w|) * Real.exp (-Real.pi * Real.exp (2 * |w|)))) := by
  set w0 := max 0 ((b + 1) / Real.pi + 1) with hw0def
  set g : ℝ → ℝ := fun w => Real.exp (b * |w|) * Real.exp (-Real.pi * Real.exp (2 * |w|)) with hgdef
  have hcont : Continuous g := by fun_prop
  have hIoi : IntegrableOn g (Set.Ioi 0) := by
    apply integrable_of_isBigO_exp_neg (a := 0) (b := 1) one_pos hcont.continuousOn
    apply Asymptotics.IsBigO.of_bound 1
    filter_upwards [Filter.eventually_ge_atTop w0] with w hw
    have hgw : g w = Real.exp (b * w) * Real.exp (-Real.pi * Real.exp (2 * w)) := by
      rw [hgdef]; simp only [abs_of_nonneg (le_trans (le_trans (le_max_left _ _) hw0def.ge) hw)]
    rw [hgw, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
    simpa using exp_dominates b w0 hw0def w hw
  have hIic : IntegrableOn g (Set.Iic 0) := by
    apply polya_integrableOn_Iic_of_comp_neg 0 g
    have heq : (fun x : ℝ => g (-x)) = g := by funext x; simp [hgdef, abs_neg]
    rw [heq, neg_zero]
    exact hIoi
  have huniv : IntegrableOn g Set.univ := by
    rw [← Set.Iic_union_Ioi (a := (0:ℝ))]
    exact hIic.union hIoi
  have hg_int : Integrable g := MeasureTheory.integrableOn_univ.mp huniv
  have := hg_int.const_mul C
  simpa [hgdef, neg_mul] using this

/-- **Item 6**: `PolyaMellinIntegrable` holds — the two-sided decay bound (`polya_decay_two_sided`,
items 1 + 2) dominates the Mellin integrand at every `ρ`, integrated via
`integrable_polya_majorant`. -/
theorem polyaMellinIntegrable_holds : PolyaMellinIntegrable := by
  intro ρ
  unfold MellinIntegrable
  obtain ⟨C, hC⟩ := polya_decay_two_sided
  set b := 9 / 2 + |ρ.re - 1 / 2| with hbdef
  have hCnn : (0:ℝ) ≤ C := by
    have h0 := hC 0
    by_contra hneg
    push_neg at hneg
    have hpos : (0:ℝ) < Real.exp (9 * |(0:ℝ)| / 2) * Real.exp (-Real.pi * Real.exp (2 * |(0:ℝ)|)) := by
      positivity
    nlinarith [h0, abs_nonneg (Phi 0), mul_neg_of_neg_of_pos hneg hpos]
  have hmajor := integrable_polya_majorant C b hCnn
  have hmeas : AEStronglyMeasurable
      (fun w : ℝ => (Phi w : ℂ) * Complex.exp ((ρ - 1 / 2) * (w : ℂ))) MeasureTheory.volume := by
    have hcont : Continuous (fun w : ℝ => (Phi w : ℂ) * Complex.exp ((ρ - 1 / 2) * (w : ℂ))) := by
      apply Continuous.mul
      · exact Complex.continuous_ofReal.comp polya_smooth.continuous
      · fun_prop
    exact hcont.aestronglyMeasurable
  apply hmajor.mono' hmeas
  filter_upwards with w
  rw [norm_mul, Complex.norm_exp]
  have hre : ((ρ - 1 / 2) * (w : ℂ)).re = (ρ.re - 1 / 2) * w := by
    rw [Complex.mul_re]
    simp
  rw [hre]
  have h1 : ‖(Phi w : ℂ)‖ = |Phi w| := by rw [Complex.norm_real, Real.norm_eq_abs]
  rw [h1]
  have h2 := hC w
  have h3 : (ρ.re - 1 / 2) * w ≤ |ρ.re - 1 / 2| * |w| := by
    calc (ρ.re - 1 / 2) * w ≤ |(ρ.re - 1 / 2) * w| := le_abs_self _
      _ = |ρ.re - 1 / 2| * |w| := abs_mul _ _
  have h4 : Real.exp ((ρ.re - 1 / 2) * w) ≤ Real.exp (|ρ.re - 1 / 2| * |w|) :=
    Real.exp_le_exp.mpr h3
  calc |Phi w| * Real.exp ((ρ.re - 1 / 2) * w)
      ≤ (C * (Real.exp (9 * |w| / 2) * Real.exp (-Real.pi * Real.exp (2 * |w|))))
          * Real.exp (|ρ.re - 1 / 2| * |w|) :=
        mul_le_mul h2 h4 (Real.exp_pos _).le (by positivity)
    _ = C * (Real.exp (b * |w|) * Real.exp (-Real.pi * Real.exp (2 * |w|))) := by
        have hexp_combine : Real.exp (9 * |w| / 2) * Real.exp (|ρ.re - 1 / 2| * |w|)
            = Real.exp (b * |w|) := by
          rw [hbdef, ← Real.exp_add]
          congr 1
          ring
        calc (C * (Real.exp (9 * |w| / 2) * Real.exp (-Real.pi * Real.exp (2 * |w|))))
              * Real.exp (|ρ.re - 1 / 2| * |w|)
            = C * (Real.exp (9 * |w| / 2) * Real.exp (|ρ.re - 1 / 2| * |w|))
                * Real.exp (-Real.pi * Real.exp (2 * |w|)) := by ring
          _ = C * Real.exp (b * |w|) * Real.exp (-Real.pi * Real.exp (2 * |w|)) := by
              rw [hexp_combine]
          _ = C * (Real.exp (b * |w|) * Real.exp (-Real.pi * Real.exp (2 * |w|))) := by ring

/-! ## §8. Instantiating `PolyaKernel`'s conditional theorems

Items 4 (`polyaSmoothEven_holds`) and 6 (`polyaMellinIntegrable_holds`) are proved
unconditionally above. Item 7 (`PolyaTransform`) is NOT proved in this file (see the report) —
it remains the sole residual hypothesis, so `polya_cutIdentity` and `groundEnergy_le_tail` are
re-stated here with `hSE`/`hI2` discharged, `hT` still explicit; `polya_isNullOnZeros_of_transform`
needs `hT` alone so is not re-stated (nothing to discharge). -/

/-- `PolyaKernel.polya_cutIdentity`, `hI2` discharged (item 6): only `PolyaTransform` remains. -/
theorem polya_cutIdentity_of_transform (hT : PolyaTransform) {I : Set ℝ} (hI : MeasurableSet I) :
    zeroForm (cutIn Phi I) = zeroForm (cutOut Phi I) :=
  polya_cutIdentity hT polyaMellinIntegrable_holds hI

/-- `PolyaKernel.groundEnergy_le_tail`, `hSE`/`hI2` discharged (items 4, 6): only
`PolyaTransform` remains. -/
theorem groundEnergy_le_tail_of_transform {x : ℝ} (hx : 1 < x) (hT : PolyaTransform)
    {χ : ℝ → ℝ} (hχsmooth : ContDiff ℝ (⊤ : ℕ∞) χ) (hχeven : ∀ w, χ (-w) = χ w)
    (hχsupp : ∀ w, Real.log x / 2 < |w| → χ w = 0) (hχbound : ∀ w, 0 ≤ χ w ∧ χ w ≤ 1)
    (hmass : mass (fun w => Phi w * χ w) ≠ 0) :
    KappaNoncollapsing.groundEnergy x
      ≤ zeroForm (fun w => Phi w * (1 - χ w)) / mass (fun w => Phi w * χ w) :=
  groundEnergy_le_tail hx polyaSmoothEven_holds hT polyaMellinIntegrable_holds
    hχsmooth hχeven hχsupp hχbound hmass

end RiemannHypothesis.PolyaKernel
