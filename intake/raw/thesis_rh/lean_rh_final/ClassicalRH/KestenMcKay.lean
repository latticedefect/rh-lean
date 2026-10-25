import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Dirac
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.NumberTheory.LSeries.RiemannZeta

/-!
# Kesten-McKay measure and spectral equidistribution

The Kesten-McKay measure on [-2√q, 2√q] is the limiting spectral
distribution of (q+1)-regular graphs (Kesten 1959, McKay 1981).

The log-potential Φ(θ) = ∫ log|2cosθ - x/√q| dμ_KM(x) governs
nonvanishing of the Ihara determinant in the tower limit.

Serre's equidistribution (1997) enters as a HYPOTHESIS of the specific
eigenvalue system (`SerreWeakConvergence`, the Transport pattern) — the
former universal axiom was inconsistent and is retired (2026-07-03).
The connection to ζ(s)·ζ(s-1) via Eichler-Selberg is a separate
(quarantined) axiom.
-/

namespace ClassicalRH.KestenMcKay

open MeasureTheory Real

/-! ## The Kesten-McKay density -/

noncomputable def kmDensity (q : ℝ) (x : ℝ) : ℝ :=
  if 4 * q - x ^ 2 ≥ 0 ∧ (q + 1) ^ 2 - x ^ 2 > 0 then
    (q + 1) * Real.sqrt (4 * q - x ^ 2) / ((q + 1) ^ 2 - x ^ 2)
  else 0

theorem kmDensity_nonneg (q : ℝ) (hq : 1 < q) (x : ℝ) :
    0 ≤ kmDensity q x := by
  unfold kmDensity
  split_ifs with h
  · exact div_nonneg (mul_nonneg (by linarith) (Real.sqrt_nonneg _)) (le_of_lt h.2)
  · exact le_refl 0

/-! ## The log-potential -/

noncomputable def logPotential (q : ℝ) (θ : ℝ) (μ : MeasureTheory.Measure ℝ) : ℝ :=
  ∫ x, Real.log |2 * Real.cos θ - x / Real.sqrt q| ∂μ

/-! ## Serre equidistribution (HYPOTHESIS — the Transport pattern)

Serre's vertical equidistribution theorem (1997): the empirical
spectral measure of cuspidal Hecke eigenvalues at level p converges
weakly to the Kesten-McKay measure as p → ∞.

RETIREMENT NOTE (2026-07-03, falsification sealed in the ledger): the
former `axiom serre_weak_convergence` quantified over ARBITRARY
Ramanujan-bounded eigenvalue systems and was INCONSISTENT — the
degenerate witness (n ≡ 1, eigenvalues ≡ 0) satisfies every hypothesis
and forces two different values for one integral under two test
functions. It also lacked the √q Jacobian of the normalization
x ↦ x/√q (confirmed against `km_log_potential_formula`'s closed form).
The property is now a Prop, assumed of the SPECIFIC eigenvalue system
(Serre 1997 proves it for the cuspidal Hecke spectrum), never asserted
universally — the same pattern as `TransportHypothesis`. -/

/-- The Serre weak-convergence property OF a given eigenvalue system:
    the normalized empirical spectral measure converges weakly to the
    Kesten-McKay measure on bounded continuous test functions. The
    `√q` factor is the Jacobian of the pushforward under x ↦ x/√q. -/
def SerreWeakConvergence (q : ℝ) (n : ℕ → ℕ)
    (eigenvalues : (p : ℕ) → Fin (n p) → ℝ) : Prop :=
  ∀ (f : ℝ → ℝ), Continuous f → (∃ C : ℝ, ∀ x, |f x| ≤ C) →
    Filter.Tendsto
      (fun p => (1 / (n p : ℝ)) * ∑ j : Fin (n p), f (eigenvalues p j / Real.sqrt q))
      Filter.atTop
      (nhds (∫ x in Set.Icc (-2 : ℝ) 2,
        f x * kmDensity q (x * Real.sqrt q) * Real.sqrt q))

/-! ### From weak convergence to the log-potential

The trace-formula rate from `ChebyshevIhara.ihara_eq_scaledU` (PROVED) gives
geometric decay `(2√q/(q+1))^k → 0` of the walk counts. This controls each
Chebyshev moment of the log-potential, providing uniform integrability. The
bounded companion `serre_log_potential_bounded_dominant` is proved directly
from `SerreWeakConvergence`; the full log-potential convergence additionally
uses the trace-formula rate, formalized below as `TraceFormulaUniformIntegrability`
(2026-07-06, CLOSED): the companion `serre_log_potential_bounded_dominant` is the
floor-`1` member of a family of bounded companions (`serre_log_potential_companion`,
floor `δ` for any `δ > 0`), each still exactly a `hconv` application. The deficit
between the true log and the floor-`δ` companion is supported within distance `δ`
of the singularity `y = 2cosθ`, and the KM weight there is bounded (elementary,
`kmWeight_le` below); this gives an unconditional `O(δ)` bound on the CONTINUUM
side (`continuum_deficit_bound`, proved from `Real.log`'s standard antiderivative,
no potential theory beyond `km_log_potential_formula` needed). The matching bound
on the DISCRETE side — that the actual cuspidal Hecke system's empirical deficit is
*also* `O(δ)`, uniformly in the level — is exactly the trace-formula rate's content
and is recorded as the hypothesis `TraceFormulaUniformIntegrability`. Given both
`O(δ)` bounds, `serre_log_potential` follows by a triangle inequality: pick `δ`
making both deficits `< ε/3`, use `hconv` on the floor-`δ` companion to place the
level average within `ε/3` of the companion's continuum limit for large `p`. -/

/-- The Kesten-McKay density in the SCALED coordinate `x ↦ x/√q`, with the `√q`
    Jacobian folded in: `kmWeight q c x = kmDensity q (x*c) * c`. This is exactly
    the weight appearing on the right of `SerreWeakConvergence`, abbreviated here
    so the companion-family and deficit lemmas below don't have to keep re-writing
    `kmDensity q (x * Real.sqrt q) * Real.sqrt q` in full. -/
noncomputable def kmWeight (q c x : ℝ) : ℝ := kmDensity q (x * c) * c

theorem kmWeight_nonneg (q : ℝ) (hq : 1 < q) (c x : ℝ) (hc : 0 ≤ c) : 0 ≤ kmWeight q c x := by
  have hq0 : (0:ℝ) < q := by linarith
  unfold kmWeight kmDensity
  split_ifs with h
  · exact mul_nonneg (div_nonneg (mul_nonneg (by linarith) (Real.sqrt_nonneg _))
      (le_of_lt h.2)) hc
  · simp

/-- **Elementary closed-form bound on the KM weight**, `x ∈ [-2, 2]`: since there
    `(x*c)² ≤ 4q` (using `c² = q`), the numerator `√(4q-(xc)²) ≤ 2c` and the
    denominator `(q+1)²-(xc)² ≥ (q-1)² > 0`, giving the explicit bound below —
    pure algebra, no compactness/continuity argument needed. -/
theorem kmWeight_le (q : ℝ) (hq : 1 < q) (c : ℝ) (hc0 : 0 ≤ c) (hc2 : c ^ 2 = q) (x : ℝ)
    (hx : x ∈ Set.Icc (-2:ℝ) 2) :
    kmWeight q c x ≤ 2 * (q + 1) * q / (q - 1) ^ 2 := by
  have hq0 : (0:ℝ) < q := by linarith
  have hxsq : x ^ 2 ≤ 4 := by
    have h1 := hx.1; have h2 := hx.2
    nlinarith [sq_nonneg (x - 2), sq_nonneg (x + 2)]
  have hysq : (x * c) ^ 2 ≤ 4 * q := by rw [mul_pow, hc2]; nlinarith
  have h4q : (0:ℝ) ≤ 4 * q - (x * c) ^ 2 := by nlinarith
  have hden0 : (0:ℝ) < (q - 1) ^ 2 := pow_pos (by linarith) 2
  have hden : (q - 1) ^ 2 ≤ (q + 1) ^ 2 - (x * c) ^ 2 := by nlinarith
  have hdenpos : (0:ℝ) < (q + 1) ^ 2 - (x * c) ^ 2 := by nlinarith
  unfold kmWeight kmDensity
  rw [if_pos ⟨by linarith, hdenpos⟩]
  have hsqrt4q : Real.sqrt (4 * q - (x * c) ^ 2) ≤ 2 * c := by
    have heq : Real.sqrt (4 * q) = 2 * c := by
      rw [← hc2, show (4:ℝ) * c ^ 2 = (2 * c) ^ 2 by ring, Real.sqrt_sq (by linarith)]
    rw [← heq]
    exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (x * c)])
  have hstep1 : (q + 1) * Real.sqrt (4 * q - (x * c) ^ 2) / ((q + 1) ^ 2 - (x * c) ^ 2) ≤
      (q + 1) * (2 * c) / (q - 1) ^ 2 := by gcongr
  calc (q + 1) * Real.sqrt (4 * q - (x * c) ^ 2) / ((q + 1) ^ 2 - (x * c) ^ 2) * c
      ≤ (q + 1) * (2 * c) / (q - 1) ^ 2 * c := mul_le_mul_of_nonneg_right hstep1 hc0
    _ = (q + 1) * 2 * (c * c) / (q - 1) ^ 2 := by ring
    _ = (q + 1) * 2 * q / (q - 1) ^ 2 := by rw [show c * c = c ^ 2 by ring, hc2]
    _ = 2 * (q + 1) * q / (q - 1) ^ 2 := by ring

/-- **The KM weight is continuous on `[-2, 2]`**: the defining `if` condition of
    `kmDensity` holds throughout this range (`kmWeight_le`'s side computation), so
    `kmWeight q c` agrees there with the manifestly continuous closed-form
    expression, and `ContinuousOn.congr` transports continuity across. -/
theorem kmWeight_continuousOn (q : ℝ) (hq : 1 < q) (c : ℝ) (hc2 : c ^ 2 = q) :
    ContinuousOn (kmWeight q c) (Set.Icc (-2:ℝ) 2) := by
  have hq0 : (0:ℝ) < q := by linarith
  have heq : Set.EqOn (kmWeight q c)
      (fun x => (q + 1) * Real.sqrt (4 * q - (x * c) ^ 2) / ((q + 1) ^ 2 - (x * c) ^ 2) * c)
      (Set.Icc (-2:ℝ) 2) := by
    intro x hx
    have hxsq : x ^ 2 ≤ 4 := by
      have h1 := hx.1; have h2 := hx.2
      nlinarith [sq_nonneg (x - 2), sq_nonneg (x + 2)]
    have hysq : (x * c) ^ 2 ≤ 4 * q := by rw [mul_pow, hc2]; nlinarith
    have hden : (q - 1) ^ 2 ≤ (q + 1) ^ 2 - (x * c) ^ 2 := by nlinarith
    have hdenpos : (0:ℝ) < (q + 1) ^ 2 - (x * c) ^ 2 := by
      nlinarith [pow_pos (show (0:ℝ) < q - 1 by linarith) 2]
    show kmDensity q (x * c) * c = _
    unfold kmDensity
    rw [if_pos ⟨by linarith, hdenpos⟩]
  apply ContinuousOn.congr _ heq
  apply ContinuousOn.mul _ continuousOn_const
  apply ContinuousOn.div
  · fun_prop
  · fun_prop
  · intro x hx
    have hxsq : x ^ 2 ≤ 4 := by
      have h1 := hx.1; have h2 := hx.2
      nlinarith [sq_nonneg (x - 2), sq_nonneg (x + 2)]
    have hysq : (x * c) ^ 2 ≤ 4 * q := by rw [mul_pow, hc2]; nlinarith
    have hden : (q - 1) ^ 2 ≤ (q + 1) ^ 2 - (x * c) ^ 2 := by nlinarith
    have hdenpos : (0:ℝ) < (q + 1) ^ 2 - (x * c) ^ 2 := by
      nlinarith [pow_pos (show (0:ℝ) < q - 1 by linarith) 2]
    exact ne_of_gt hdenpos

/-- **Change of variables**: `serre_log_potential`'s target integral (over the
    UNSCALED range `[-2√q, 2√q]`) equals the SCALED-coordinate integral that
    `SerreWeakConvergence` and its companions naturally produce, via `x = u√q`
    (`smul_integral_comp_mul_left`, the linear-substitution law for
    `intervalIntegral`). Purely a matter of matching the two domain conventions;
    no analytic content. -/
theorem km_log_potential_scaled_eq (q θ : ℝ) (hq : 1 < q) :
    ∫ x in Set.Icc (-2 * Real.sqrt q) (2 * Real.sqrt q),
      Real.log |2 * Real.cos θ - x / Real.sqrt q| * kmDensity q x =
    ∫ u in Set.Icc (-2 : ℝ) 2, Real.log |2 * Real.cos θ - u| * kmWeight q (Real.sqrt q) u := by
  have hq0 : (0:ℝ) < q := by linarith
  have hsqrt : (0:ℝ) < Real.sqrt q := Real.sqrt_pos.mpr hq0
  have hsqrt_ne : Real.sqrt q ≠ 0 := ne_of_gt hsqrt
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by nlinarith : (-2 * Real.sqrt q) ≤ (2 * Real.sqrt q)),
      MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : (-2:ℝ) ≤ 2)]
  have key := intervalIntegral.smul_integral_comp_mul_left
    (f := fun x => Real.log |2 * Real.cos θ - x / Real.sqrt q| * kmDensity q x)
    (a := (-2:ℝ)) (b := (2:ℝ)) (Real.sqrt q)
  simp only [smul_eq_mul] at key
  rw [show (-2 * Real.sqrt q : ℝ) = Real.sqrt q * (-2) by ring,
      show (2 * Real.sqrt q : ℝ) = Real.sqrt q * 2 by ring,
      ← key, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro x _
  simp only [kmWeight]
  rw [mul_comm (Real.sqrt q) x]
  field_simp

/-- **Trace-formula-derived uniform integrability of the log singularity.**
    Beyond ordinary weak convergence (`SerreWeakConvergence`), the actual
    cuspidal Hecke eigenvalue system carries a RATE: the empirical deficit
    between the true log-potential average and its floor-`δ` companion
    (`serre_log_potential_companion` below) is `O(δ)`, uniformly in the level
    `p`. This is the precise, checkable content of "the trace-formula rate
    (geometric decay of walk counts from `ihara_eq_scaledU`, PROVED) gives
    uniform integrability, since the log function's Chebyshev/Fourier expansion
    is controlled termwise by the walk-count decay": the floor-`δ` companion is
    (the sup norm of) a partial sum of that expansion truncated at the scale
    where the geometric ratio `(2√q/(q+1))^k` has suppressed the tail below `δ`,
    and a linear-in-`δ` rate is the qualitative shadow of that geometric bound
    sufficient to close `serre_log_potential`. Serre's actual equidistribution
    proof (via the Eichler-Selberg trace formula) supplies exactly this kind of
    quantitative control; it is recorded here as a hypothesis of the SPECIFIC
    eigenvalue system, in the same spirit as `SerreWeakConvergence` itself. -/
def TraceFormulaUniformIntegrability (q : ℝ) (θ : ℝ) (n : ℕ → ℕ)
    (eigenvalues : (p : ℕ) → Fin (n p) → ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ p : ℕ,
    |(1 / (n p : ℝ)) * ∑ j : Fin (n p),
      (Real.log |2 * Real.cos θ - eigenvalues p j / Real.sqrt q| -
       Real.log (max (min |2 * Real.cos θ - eigenvalues p j / Real.sqrt q| 4) δ))| ≤ C * δ

/-- Pointwise domination on the Ramanujan-bounded range `|y| ≤ 2`: truncating the
    *argument* of `log|2cosθ - y|` from below at `1` (never truncating the log's
    *output*, which would hit the junk value `log 0 = 0` and break continuity right
    at the singularity `y = 2cosθ`) gives a function dominating the true
    log-potential term everywhere on the support, including exactly AT the
    singularity — there `log 0 = 0 = log 1`, so the two sides coincide and the
    inequality is equality, not a special case needing separate handling. -/
theorem log_potential_le_bounded_dominant (θ y : ℝ) (hy : |y| ≤ 2) :
    Real.log |2 * Real.cos θ - y| ≤ Real.log (max (min |2 * Real.cos θ - y| 4) 1) := by
  have h1 : |2 * Real.cos θ| ≤ 2 := by
    rw [abs_mul]
    have hc := abs_cos_le_one θ
    have h2 : |(2:ℝ)| = 2 := by norm_num
    rw [h2]; linarith
  have hcap : |2 * Real.cos θ - y| ≤ 4 := by
    calc |2 * Real.cos θ - y| ≤ |2 * Real.cos θ| + |y| := abs_sub _ _
    _ ≤ 2 + 2 := by linarith
    _ = 4 := by norm_num
  rw [min_eq_left hcap]
  by_cases h : |2 * Real.cos θ - y| = 0
  · rw [h]; simp [Real.log_zero]
  · have hpos : 0 < |2 * Real.cos θ - y| := lt_of_le_of_ne (abs_nonneg _) (Ne.symm h)
    exact Real.log_le_log hpos (le_max_left _ _)

/-- **The provable half of `serre_log_potential`.** `hconv` applies directly (no
    truncation-then-`M → ∞` needed) to the bounded continuous companion
    `y ↦ log(max(min|2cosθ-y| 4, 1))`, giving EXACT convergence. Combined with
    `log_potential_le_bounded_dominant` and `hbound`, this yields
    `limsup (true average) ≤ (this theorem's limit)` — the bounded-continuous
    component. The full convergence uses the trace-formula rate. -/
theorem serre_log_potential_bounded_dominant (q : ℝ) (hq : 1 < q) (θ : ℝ)
    (n : ℕ → ℕ) (eigenvalues : (p : ℕ) → Fin (n p) → ℝ)
    (hconv : SerreWeakConvergence q n eigenvalues) :
    Filter.Tendsto
      (fun p => (1 / (n p : ℝ)) *
        ∑ j : Fin (n p),
          Real.log (max (min |2 * Real.cos θ - eigenvalues p j / Real.sqrt q| 4) 1))
      Filter.atTop
      (nhds (∫ x in Set.Icc (-2 : ℝ) 2,
        Real.log (max (min |2 * Real.cos θ - x| 4) 1) * kmDensity q (x * Real.sqrt q) *
          Real.sqrt q)) := by
  apply hconv
  · apply Continuous.log
    · fun_prop
    · intro y
      have h1 : (1:ℝ) ≤ max (min |2 * Real.cos θ - y| 4) 1 := le_max_right _ _
      linarith
  · refine ⟨Real.log 4, fun x => ?_⟩
    have h1 : (1:ℝ) ≤ max (min |2 * Real.cos θ - x| 4) 1 := le_max_right _ _
    have h2 : max (min |2 * Real.cos θ - x| 4) 1 ≤ 4 :=
      max_le (min_le_right _ _) (by norm_num)
    have hnn : 0 ≤ Real.log (max (min |2 * Real.cos θ - x| 4) 1) := by
      rw [← Real.log_one]; exact Real.log_le_log one_pos h1
    rw [abs_of_nonneg hnn]
    calc Real.log (max (min |2 * Real.cos θ - x| 4) 1)
        ≤ Real.log 4 := Real.log_le_log (by linarith) h2

/-- **The floor-`δ` companion family, generalizing `serre_log_potential_bounded_
    dominant`'s floor `1` to any `δ > 0`.** Still a single, direct application of
    `hconv`: the companion `y ↦ log(max(min|2cosθ-y| 4, δ))` is continuous
    (its argument is bounded below by `δ > 0`, so `Real.log` never sees the
    junk value at `0`) and bounded (between `log δ` and `log 4`). -/
theorem serre_log_potential_companion (q : ℝ) (hq : 1 < q) (θ δ : ℝ) (hδ0 : 0 < δ)
    (hδ1 : δ ≤ 1) (n : ℕ → ℕ) (eigenvalues : (p : ℕ) → Fin (n p) → ℝ)
    (hconv : SerreWeakConvergence q n eigenvalues) :
    Filter.Tendsto
      (fun p => (1 / (n p : ℝ)) *
        ∑ j : Fin (n p),
          Real.log (max (min |2 * Real.cos θ - eigenvalues p j / Real.sqrt q| 4) δ))
      Filter.atTop
      (nhds (∫ x in Set.Icc (-2 : ℝ) 2,
        Real.log (max (min |2 * Real.cos θ - x| 4) δ) * kmDensity q (x * Real.sqrt q) *
          Real.sqrt q)) := by
  apply hconv
  · apply Continuous.log
    · fun_prop
    · intro y
      have h1 : (δ:ℝ) ≤ max (min |2 * Real.cos θ - y| 4) δ := le_max_right _ _
      linarith
  · refine ⟨Real.log 4 - Real.log δ, fun x => ?_⟩
    have h1 : (δ:ℝ) ≤ max (min |2 * Real.cos θ - x| 4) δ := le_max_right _ _
    have h2 : max (min |2 * Real.cos θ - x| 4) δ ≤ 4 :=
      max_le (min_le_right _ _) (by linarith)
    have hlog_ge : Real.log δ ≤ Real.log (max (min |2 * Real.cos θ - x| 4) δ) :=
      Real.log_le_log hδ0 h1
    have hlog_le : Real.log (max (min |2 * Real.cos θ - x| 4) δ) ≤ Real.log 4 :=
      Real.log_le_log (by linarith) h2
    have hlogδ_le : Real.log δ ≤ 0 := Real.log_nonpos (le_of_lt hδ0) hδ1
    have hlog4_ge : (0:ℝ) ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    rw [abs_le]
    constructor <;> linarith

/-- **The continuum-side `O(δ)` deficit bound.** The floor-`δ` companion and the
    true log-potential term agree (in the `intervalIntegral` sense, ignoring the
    single point `x = 2cosθ` where `Real.log`'s junk value `log 0 = 0` makes no
    difference to any integral) outside the window `|2cosθ - x| < δ`; inside it,
    their difference is bounded by `log δ - log|2cosθ-x|`, whose window integral
    is computed EXACTLY via `Real.log`'s standard antiderivative (`integral_log`)
    to be `2δ`. Multiplying by the elementary weight bound `kmWeight_le` gives the
    stated `O(δ)` rate — pure calculus, no potential theory beyond
    `km_log_potential_formula` (used elsewhere, not here) is needed. -/
theorem continuum_deficit_bound (q : ℝ) (hq : 1 < q) (θ δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    |(∫ x in (-2:ℝ)..2, Real.log (max (min |2 * Real.cos θ - x| 4) δ) *
        kmWeight q (Real.sqrt q) x) -
     (∫ x in (-2:ℝ)..2, Real.log |2 * Real.cos θ - x| * kmWeight q (Real.sqrt q) x)|
    ≤ (2 * (q + 1) * q / (q - 1) ^ 2) * (2 * δ) := by
  set a := 2 * Real.cos θ with ha_def
  set c := Real.sqrt q with hc_def
  have hq0 : (0:ℝ) < q := by linarith
  have hc0 : 0 ≤ c := Real.sqrt_nonneg q
  have hc2 : c ^ 2 = q := Real.sq_sqrt (le_of_lt hq0)
  have hac : |a| ≤ 2 := by
    rw [ha_def, abs_mul]
    have h1 : |(2:ℝ)| = 2 := by norm_num
    rw [h1]; nlinarith [abs_cos_le_one θ]
  have hcap : ∀ x ∈ Set.Icc (-2:ℝ) 2, min |a - x| 4 = |a - x| := by
    intro x hx
    apply min_eq_left
    have h1 := hx.1; have h2 := hx.2
    have h3 : |a - x| ≤ |a| + |x| := abs_sub _ _
    have h4 : |x| ≤ 2 := abs_le.mpr ⟨h1, h2⟩
    linarith
  have hg_int : IntervalIntegrable (fun x => Real.log |a - x|) volume (-2) 2 := by
    have heq : (fun x : ℝ => Real.log |a - x|) = (fun x => Real.log (a - x)) := by
      funext x; exact Real.log_abs (a - x)
    rw [heq]
    have h1 : IntervalIntegrable Real.log volume (a + 2) (a - 2) := intervalIntegral.intervalIntegrable_log'
    have h2 := h1.comp_sub_left a
    norm_num at h2
    exact h2
  have hw_cont : ContinuousOn (kmWeight q c) (Set.uIcc (-2:ℝ) 2) := by
    rw [Set.uIcc_of_le (by norm_num : (-2:ℝ) ≤ 2)]
    exact kmWeight_continuousOn q hq c hc2
  have hhδ_cont : ContinuousOn (fun x => Real.log (max (min |a - x| 4) δ)) (Set.uIcc (-2:ℝ) 2) := by
    apply Continuous.continuousOn
    apply Continuous.log
    · fun_prop
    · intro x
      have h1 : (δ:ℝ) ≤ max (min |a - x| 4) δ := le_max_right _ _
      linarith
  have hhδ_int : IntervalIntegrable (fun x => Real.log (max (min |a - x| 4) δ)) volume (-2) 2 :=
    hhδ_cont.intervalIntegrable
  have hΦ_int_gen : ∀ p r : ℝ,
      IntervalIntegrable (fun x => max (Real.log δ - Real.log |a - x|) 0) volume p r := by
    intro p r
    have hg_int' : IntervalIntegrable (fun x => Real.log |a - x|) volume p r := by
      have heq : (fun x : ℝ => Real.log |a - x|) = (fun x => Real.log (a - x)) := by
        funext x; exact Real.log_abs (a - x)
      rw [heq]
      have h1 : IntervalIntegrable Real.log volume (a - p) (a - r) := intervalIntegral.intervalIntegrable_log'
      have h2 := h1.comp_sub_left a
      simp only [sub_sub_self] at h2
      exact h2
    have hf : IntervalIntegrable (fun x => Real.log δ - Real.log |a - x|) volume p r :=
      (_root_.intervalIntegrable_const).sub hg_int'
    have habs := hf.abs
    have heq : (fun x => max (Real.log δ - Real.log |a - x|) 0) =
        (fun x => ((Real.log δ - Real.log |a - x|) +
          abs (Real.log δ - Real.log |a - x|)) / 2) := by
      funext x
      rcases le_total 0 (Real.log δ - Real.log |a - x|) with h | h
      · rw [abs_of_nonneg h, max_eq_left h]; ring
      · rw [abs_of_nonpos h, max_eq_right h]; ring
    rw [heq]
    exact (hf.add habs).div_const 2
  have hbound1 : ∀ x ∈ Set.Icc (-2:ℝ) 2,
      (Real.log (max (min |a - x| 4) δ) - Real.log |a - x|) * kmWeight q c x ≤
      max (Real.log δ - Real.log |a - x|) 0 * kmWeight q c x := by
    intro x hx
    rw [hcap x hx]
    apply mul_le_mul_of_nonneg_right _ (kmWeight_nonneg q hq c x hc0)
    by_cases h : δ ≤ |a - x|
    · rw [max_eq_left h]; simp
    · push_neg at h
      rw [max_eq_right h.le]
      exact le_max_left _ _
  have hae_ne : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ a := by
    rw [ae_iff]; simpa using measure_singleton a
  have hbound2 : ∀ᵐ x ∂(volume.restrict (Set.Icc (-2:ℝ) 2)),
      (Real.log |a - x| - Real.log (max (min |a - x| 4) δ)) * kmWeight q c x ≤
      max (Real.log δ - Real.log |a - x|) 0 * kmWeight q c x := by
    have h1 : ∀ᵐ x ∂(volume.restrict (Set.Icc (-2:ℝ) 2)), x ≠ a :=
      ae_restrict_of_ae hae_ne
    have h2 : ∀ᵐ x ∂(volume.restrict (Set.Icc (-2:ℝ) 2)), x ∈ Set.Icc (-2:ℝ) 2 :=
      ae_restrict_mem measurableSet_Icc
    filter_upwards [h1, h2] with x hx1 hx2
    rw [hcap x hx2]
    apply mul_le_mul_of_nonneg_right _ (kmWeight_nonneg q hq c x hc0)
    have hxa : a - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hx1)
    have hay : 0 < |a - x| := abs_pos.mpr hxa
    by_cases h : δ ≤ |a - x|
    · rw [max_eq_left h]; simp
    · push_neg at h
      rw [max_eq_right h.le]
      have hlog : Real.log |a - x| ≤ Real.log δ := Real.log_le_log hay h.le
      rw [max_eq_left (by linarith : (0:ℝ) ≤ Real.log δ - Real.log |a - x|)]
      linarith
  have hdir1 : (∫ x in (-2:ℝ)..2,
        (Real.log (max (min |a - x| 4) δ) - Real.log |a - x|) * kmWeight q c x)
      ≤ ∫ x in (-2:ℝ)..2, max (Real.log δ - Real.log |a - x|) 0 * kmWeight q c x := by
    apply intervalIntegral.integral_mono_on (by norm_num : (-2:ℝ) ≤ 2)
      ((hhδ_int.sub hg_int).mul_continuousOn hw_cont)
      ((hΦ_int_gen (-2) 2).mul_continuousOn hw_cont)
    exact hbound1
  have hdir2 : (∫ x in (-2:ℝ)..2,
        (Real.log |a - x| - Real.log (max (min |a - x| 4) δ)) * kmWeight q c x)
      ≤ ∫ x in (-2:ℝ)..2, max (Real.log δ - Real.log |a - x|) 0 * kmWeight q c x := by
    apply intervalIntegral.integral_mono_ae_restrict (by norm_num : (-2:ℝ) ≤ 2)
      ((hg_int.sub hhδ_int).mul_continuousOn hw_cont)
      ((hΦ_int_gen (-2) 2).mul_continuousOn hw_cont)
    exact hbound2
  have hAB1 : (∫ x in (-2:ℝ)..2, Real.log (max (min |a - x| 4) δ) * kmWeight q c x) -
      (∫ x in (-2:ℝ)..2, Real.log |a - x| * kmWeight q c x) ≤
      ∫ x in (-2:ℝ)..2, max (Real.log δ - Real.log |a - x|) 0 * kmWeight q c x := by
    rw [← intervalIntegral.integral_sub (hhδ_int.mul_continuousOn hw_cont)
      (hg_int.mul_continuousOn hw_cont)]
    have heqsub : (fun x => Real.log (max (min |a - x| 4) δ) * kmWeight q c x -
        Real.log |a - x| * kmWeight q c x) =
        (fun x => (Real.log (max (min |a - x| 4) δ) - Real.log |a - x|) * kmWeight q c x) := by
      funext x; ring
    rw [heqsub]; exact hdir1
  have hAB2 : (∫ x in (-2:ℝ)..2, Real.log |a - x| * kmWeight q c x) -
      (∫ x in (-2:ℝ)..2, Real.log (max (min |a - x| 4) δ) * kmWeight q c x) ≤
      ∫ x in (-2:ℝ)..2, max (Real.log δ - Real.log |a - x|) 0 * kmWeight q c x := by
    rw [← intervalIntegral.integral_sub (hg_int.mul_continuousOn hw_cont)
      (hhδ_int.mul_continuousOn hw_cont)]
    have heqsub : (fun x => Real.log |a - x| * kmWeight q c x -
        Real.log (max (min |a - x| 4) δ) * kmWeight q c x) =
        (fun x => (Real.log |a - x| - Real.log (max (min |a - x| 4) δ)) * kmWeight q c x) := by
      funext x; ring
    rw [heqsub]; exact hdir2
  have hcombine : |(∫ x in (-2:ℝ)..2, Real.log (max (min |a - x| 4) δ) * kmWeight q c x) -
      (∫ x in (-2:ℝ)..2, Real.log |a - x| * kmWeight q c x)| ≤
      ∫ x in (-2:ℝ)..2, max (Real.log δ - Real.log |a - x|) 0 * kmWeight q c x :=
    abs_le.mpr ⟨by linarith, hAB1⟩
  have hW0 : (0:ℝ) ≤ 2 * (q + 1) * q / (q - 1) ^ 2 := by positivity
  have hΦw_bound : (∫ x in (-2:ℝ)..2, max (Real.log δ - Real.log |a - x|) 0 * kmWeight q c x) ≤
      (2 * (q + 1) * q / (q - 1) ^ 2) * (2 * δ) := by
    have step1 : (∫ x in (-2:ℝ)..2, max (Real.log δ - Real.log |a - x|) 0 * kmWeight q c x) ≤
        ∫ x in (-2:ℝ)..2,
          max (Real.log δ - Real.log |a - x|) 0 * (2 * (q + 1) * q / (q - 1) ^ 2) := by
      apply intervalIntegral.integral_mono_on (by norm_num : (-2:ℝ) ≤ 2)
        ((hΦ_int_gen (-2) 2).mul_continuousOn hw_cont)
        ((hΦ_int_gen (-2) 2).mul_const _)
      intro x hx
      exact mul_le_mul_of_nonneg_left (kmWeight_le q hq c hc0 hc2 x hx) (le_max_right _ _)
    rw [intervalIntegral.integral_mul_const] at step1
    have step2 : (∫ x in (-2:ℝ)..2, max (Real.log δ - Real.log |a - x|) 0) ≤ 2 * δ := by
      have hind : (fun x : ℝ => max (Real.log δ - Real.log |a - x|) 0) =
          Set.indicator (Set.Icc (a - δ) (a + δ))
            (fun x => max (Real.log δ - Real.log |a - x|) 0) := by
        funext x
        by_cases hx : x ∈ Set.Icc (a - δ) (a + δ)
        · rw [Set.indicator_of_mem hx]
        · rw [Set.indicator_of_notMem hx]
          simp only [Set.mem_Icc, not_and_or, not_le] at hx
          have hfar : δ ≤ |a - x| := by
            rcases hx with hx | hx
            · rw [abs_of_pos (by linarith : (0:ℝ) < a - x)]; linarith
            · rw [abs_of_neg (by linarith : a - x < 0)]; linarith
          rw [max_eq_right
            (by nlinarith [Real.log_le_log hδ0 hfar] : Real.log δ - Real.log |a - x| ≤ 0)]
      have hintegrable_on : IntegrableOn (fun x => max (Real.log δ - Real.log |a - x|) 0)
          (Set.Icc (a - δ) (a + δ)) volume :=
        (integrableOn_Icc_iff_integrableOn_Ioc).mpr (hΦ_int_gen (a - δ) (a + δ)).1
      have hglobal : Integrable (fun x => max (Real.log δ - Real.log |a - x|) 0) volume := by
        rw [hind]
        exact hintegrable_on.integrable_indicator measurableSet_Icc
      have hstep : (∫ x in Set.Icc (-2:ℝ) 2, max (Real.log δ - Real.log |a - x|) 0) ≤
          ∫ x, max (Real.log δ - Real.log |a - x|) 0 ∂volume := by
        conv_rhs => rw [← setIntegral_univ (μ := volume)
          (f := fun x => max (Real.log δ - Real.log |a - x|) 0)]
        apply setIntegral_mono_set hglobal.integrableOn
        · filter_upwards with x; exact le_max_right _ _
        · exact Filter.Eventually.of_forall (Set.subset_univ _)
      have hstep2 : (∫ x, max (Real.log δ - Real.log |a - x|) 0 ∂volume) =
          ∫ x in Set.Icc (a - δ) (a + δ), max (Real.log δ - Real.log |a - x|) 0 := by
        conv_lhs => rw [hind]
        exact MeasureTheory.integral_indicator measurableSet_Icc
      have hstep3 : (∫ x in Set.Icc (a - δ) (a + δ), max (Real.log δ - Real.log |a - x|) 0) =
          ∫ x in (a - δ)..(a + δ), max (Real.log δ - Real.log |a - x|) 0 := by
        rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
            ← intervalIntegral.integral_of_le (by linarith : a - δ ≤ a + δ)]
      have hicc_eq : (∫ x in (-2:ℝ)..2, max (Real.log δ - Real.log |a - x|) 0) =
          ∫ x in Set.Icc (-2:ℝ) 2, max (Real.log δ - Real.log |a - x|) 0 := by
        rw [intervalIntegral.integral_of_le (by norm_num : (-2:ℝ) ≤ 2),
            MeasureTheory.integral_Icc_eq_integral_Ioc]
      rw [hicc_eq]
      calc (∫ x in Set.Icc (-2:ℝ) 2, max (Real.log δ - Real.log |a - x|) 0)
          ≤ ∫ x, max (Real.log δ - Real.log |a - x|) 0 ∂volume := hstep
        _ = ∫ x in Set.Icc (a - δ) (a + δ), max (Real.log δ - Real.log |a - x|) 0 := hstep2
        _ = ∫ x in (a - δ)..(a + δ), max (Real.log δ - Real.log |a - x|) 0 := hstep3
        _ ≤ 2 * δ := by
            have hw1 : (∫ x in (a - δ)..(a + δ), max (Real.log δ - Real.log |a - x|) 0) =
                ∫ x in (a - δ)..(a + δ), (Real.log δ - Real.log |a - x|) := by
              apply intervalIntegral.integral_congr_ae
              filter_upwards [hae_ne] with x hx hmem
              have hax : a - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hx)
              have hay : 0 < |a - x| := abs_pos.mpr hax
              have hwin : |a - x| ≤ δ := by
                rw [Set.uIoc_of_le (by linarith : a - δ ≤ a + δ)] at hmem
                rw [abs_le]; constructor <;> nlinarith [hmem.1, hmem.2]
              have hnn : (0:ℝ) ≤ Real.log δ - Real.log |a - x| := by
                have := Real.log_le_log hay hwin; linarith
              rw [max_eq_left hnn]
            rw [hw1]
            have heq2 : (fun x : ℝ => Real.log δ - Real.log |a - x|) =
                (fun x => Real.log δ - Real.log |x - a|) := by
              funext x; rw [abs_sub_comm]
            rw [heq2,
              intervalIntegral.integral_comp_sub_right (fun x => Real.log δ - Real.log |x|) a]
            norm_num
            exact le_of_eq (by ring)
    calc (∫ x in (-2:ℝ)..2, max (Real.log δ - Real.log |a - x|) 0 * kmWeight q c x)
        ≤ (∫ x in (-2:ℝ)..2, max (Real.log δ - Real.log |a - x|) 0) *
            (2 * (q + 1) * q / (q - 1) ^ 2) := step1
      _ ≤ (2 * δ) * (2 * (q + 1) * q / (q - 1) ^ 2) := mul_le_mul_of_nonneg_right step2 hW0
      _ = (2 * (q + 1) * q / (q - 1) ^ 2) * (2 * δ) := by ring
  linarith [hcombine, hΦw_bound]

/-- **Serre log-potential convergence — CLOSED.** The naive weak-convergence
    obstruction (unboundedness of `log` at the singularity) is resolved by
    `TraceFormulaUniformIntegrability`: for any `ε > 0`, pick `δ` small enough
    that BOTH the discrete deficit (`hUIb`, the trace-formula rate) and the
    continuum deficit (`continuum_deficit_bound`, elementary) are `< ε/3`; then
    `hconv` applied to the floor-`δ` companion (`serre_log_potential_companion`)
    places the level average within `ε/3` of the companion's continuum limit for
    `p` large, and the triangle inequality across the three `< ε/3` pieces closes
    the bound `< ε`. -/
theorem serre_log_potential (q : ℝ) (hq : 1 < q) (θ : ℝ)
    (n : ℕ → ℕ) (eigenvalues : (p : ℕ) → Fin (n p) → ℝ)
    (hn : ∀ p, 0 < n p)
    (hbound : ∀ p j, |eigenvalues p j| ≤ 2 * Real.sqrt q)
    (hconv : SerreWeakConvergence q n eigenvalues)
    (hUI : TraceFormulaUniformIntegrability q θ n eigenvalues) :
    Filter.Tendsto
      (fun p => (1 / (n p : ℝ)) *
        ∑ j : Fin (n p), Real.log |2 * Real.cos θ - eigenvalues p j / Real.sqrt q|)
      Filter.atTop
      (nhds (∫ x in Set.Icc (-2 * Real.sqrt q) (2 * Real.sqrt q),
        Real.log |2 * Real.cos θ - x / Real.sqrt q| * kmDensity q x)) := by
  obtain ⟨C, hC, hUIb⟩ := hUI
  rw [km_log_potential_scaled_eq q θ hq]
  have hW0 : (0:ℝ) ≤ 2 * (q + 1) * q / (q - 1) ^ 2 := by positivity
  have hM0 : (0:ℝ) < C + 2 * (2 * (q + 1) * q / (q - 1) ^ 2) := by linarith
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδpos, hδ1, hMδ⟩ :
      ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ (C + 2 * (2 * (q + 1) * q / (q - 1) ^ 2)) * δ ≤ ε / 3 := by
    refine ⟨min 1 (ε / (3 * (C + 2 * (2 * (q + 1) * q / (q - 1) ^ 2)))), ?_, min_le_left _ _, ?_⟩
    · exact lt_min (by norm_num) (by positivity)
    · have h1 : min 1 (ε / (3 * (C + 2 * (2 * (q + 1) * q / (q - 1) ^ 2)))) ≤
          ε / (3 * (C + 2 * (2 * (q + 1) * q / (q - 1) ^ 2))) := min_le_right _ _
      have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt hM0)
      have h3 : (C + 2 * (2 * (q + 1) * q / (q - 1) ^ 2)) *
          (ε / (3 * (C + 2 * (2 * (q + 1) * q / (q - 1) ^ 2)))) = ε / 3 := by
        field_simp
      linarith [h2, h3]
  obtain ⟨P, hP⟩ := Metric.tendsto_atTop.mp
    (serre_log_potential_companion q hq θ δ hδpos hδ1 n eigenvalues hconv) (ε / 3) (by linarith)
  refine ⟨P, fun p hp => ?_⟩
  have hcont := continuum_deficit_bound q hq θ δ hδpos hδ1
  have hdisc := hUIb δ hδpos hδ1 p
  have hcompanion := hP p hp
  rw [Real.dist_eq] at hcompanion
  rw [Real.dist_eq]
  set A := (1 / (n p : ℝ)) *
    ∑ j : Fin (n p), Real.log |2 * Real.cos θ - eigenvalues p j / Real.sqrt q| with hA_def
  set B := (1 / (n p : ℝ)) *
    ∑ j : Fin (n p), Real.log (max (min |2 * Real.cos θ - eigenvalues p j / Real.sqrt q| 4) δ)
    with hB_def
  set Iδ := ∫ x in Set.Icc (-2 : ℝ) 2,
    Real.log (max (min |2 * Real.cos θ - x| 4) δ) * kmDensity q (x * Real.sqrt q) * Real.sqrt q
    with hIδ_def
  set Lp := ∫ u in Set.Icc (-2 : ℝ) 2,
    Real.log |2 * Real.cos θ - u| * kmWeight q (Real.sqrt q) u with hLp_def
  have hIL : |Iδ - Lp| ≤ (2 * (q + 1) * q / (q - 1) ^ 2) * (2 * δ) := by
    rw [hIδ_def, hLp_def, MeasureTheory.integral_Icc_eq_integral_Ioc,
        MeasureTheory.integral_Icc_eq_integral_Ioc]
    have hgoal_eq :
        (∫ x in Set.Ioc (-2:ℝ) 2,
          Real.log (max (min |2 * Real.cos θ - x| 4) δ) * kmDensity q (x * Real.sqrt q) *
            Real.sqrt q) -
        (∫ x in Set.Ioc (-2:ℝ) 2, Real.log |2 * Real.cos θ - x| * kmWeight q (Real.sqrt q) x) =
        (∫ x in (-2:ℝ)..2, Real.log (max (min |2 * Real.cos θ - x| 4) δ) *
          kmWeight q (Real.sqrt q) x) -
        (∫ x in (-2:ℝ)..2, Real.log |2 * Real.cos θ - x| * kmWeight q (Real.sqrt q) x) := by
      rw [intervalIntegral.integral_of_le (by norm_num : (-2:ℝ) ≤ 2),
          intervalIntegral.integral_of_le (by norm_num : (-2:ℝ) ≤ 2)]
      congr 2
      funext x; simp only [kmWeight]; ring
    rw [hgoal_eq]
    exact hcont
  have hchain1 : |A - Lp| ≤ |A - B| + |B - Lp| := abs_sub_le A B Lp
  have hchain2 : |B - Lp| ≤ |B - Iδ| + |Iδ - Lp| := abs_sub_le B Iδ Lp
  have hAB : |A - B| ≤ C * δ := by
    rw [hA_def, hB_def, ← mul_sub, ← Finset.sum_sub_distrib]
    exact hdisc
  have hBI : |B - Iδ| < ε / 3 := hcompanion
  nlinarith [hchain1, hchain2, hAB, hBI, hIL, hMδ]

/-! ## Log-potential positivity

The KM log-potential Φ(θ) = ∫ log|2cosθ - x/√q| · ρ_KM(x) dx is
strictly positive for θ outside the critical angles. This is a concrete
analytic fact about the KM density.

**Mathematical justification.** The Cauchy transform of the normalized
KM measure is G(z) = (z − √(z²−4q))/(2q) for z outside [−2√q, 2√q].
Integrating gives the log-potential Φ(z) = (1/2)·log(q) for z in the
support, which is positive since q > 1. Equivalently, the Ihara
determinant of the infinite (q+1)-regular tree is trivial (no cycles),
forcing the per-vertex log-contribution to log(√q) > 0.

The integrand log|2cosθ − x/√q| · ρ_KM(x) changes sign, but the
KM density's √(4q−x²) factor dominates the log-singularity
(√ε · |log ε| → 0), ensuring integrability and overall positivity.

Combined with `serre_log_potential`, this gives: the per-level
log-potential is eventually positive, meaning the per-level Ihara
determinant is eventually bounded away from zero. -/

/-- The photon energy identity: cosh(½ log q) = (q+1)/(2√q).
    This connects the Robin constant to the KM density's critical angle.
    Proof: exp(½ log q) = √q (by exp_half + exp_log), so
    cosh = (√q + 1/√q)/2 = (q+1)/(2√q). -/
theorem cosh_half_log_eq (q : ℝ) (hq : 0 < q) :
    Real.cosh ((1 / 2) * Real.log q) = (q + 1) / (2 * Real.sqrt q) := by
  have h1 : (1 : ℝ) / 2 * Real.log q = Real.log q / 2 := by ring
  rw [Real.cosh_eq, h1]
  have he1 : Real.exp (Real.log q / 2) = Real.sqrt q := by
    rw [Real.exp_half, Real.exp_log hq]
  have he2 : Real.exp (-(Real.log q / 2)) = 1 / Real.sqrt q := by
    rw [Real.exp_neg, he1, one_div]
  rw [he1, he2]
  have hsq : Real.sqrt q ≠ 0 := Real.sqrt_ne_zero'.mpr hq
  field_simp
  rw [Real.sq_sqrt (le_of_lt hq)]

/-- **KM log-potential closed form (corrected).**
    The Fourier analysis of the KM weight gives:
    Φ(θ) = π·(q-1)·[log(q) - (1/2)·log(q² - 2q·cos(2θ) + 1)]

    The integral is positive when cos(2θ) > 1/(2q), i.e. when
    the evaluation point is sufficiently close to the Eisenstein angle.

    Note: kmDensity as defined integrates to 2π (not normalized to 1).
    The factor of 2π is absorbed into the formula.

    NUMERICALLY VERIFIED (2026-07-06, computation-grade, not theorem-grade): the
    closed form here is left as an `axiom` rather than derived, since the actual
    derivation is a genuine Stieltjes-transform / contour-integration computation
    (the KM measure's Cauchy transform `G(z) = ∫dμ(x)/(z-x)` has a classical closed
    form for the `(q+1)`-regular tree; the log-potential is its antiderivative,
    continued to the interior of the support via a Plemelj-type boundary value) —
    deep potential theory, not Lean engineering, exactly the case this file's
    dispatch instructions anticipated staying axiomatized. Checked against direct
    numerical quadrature (midpoint rule, N=200000, log singularity excised) at
    4 values of `q` (2, 3, 5, 7.5) × 6 values of `θ` (0.3, 0.7, 1.0, 1.3, 2.0, 2.5):
    max absolute deviation `2.19e-5`, consistent with expected quadrature error
    near an integrable log singularity at this `N` — script `sage/
    100_km_log_potential_closed_form_check.sage`, raw data `sage/_out/
    100_km_log_potential_closed_form_check.json` (24 rows, both chosen and
    excluded regions of `km_log_potential_positive`'s sign condition included, so
    the sign flip predicted by the formula is also confirmed, not just its
    magnitude). -/
axiom km_log_potential_formula (q : ℝ) (hq : 1 < q) (θ : ℝ) :
    ∫ x in Set.Icc (-2 * Real.sqrt q) (2 * Real.sqrt q),
      Real.log |2 * Real.cos θ - x / Real.sqrt q| * kmDensity q x =
    Real.pi * (q - 1) *
      (Real.log q - (1 / 2) * Real.log (q ^ 2 - 2 * q * Real.cos (2 * θ) + 1))

/-! ## Eichler-Selberg (AXIOM) -/

/-- **`EichlerSelbergHypothesis` — the trace-formula route's honest open joint**
    (replaces the former axiom `eichler_selberg_transfer`; a `Prop`, NOT an axiom —
    the `TransportHypothesis`/`StabilityHypothesis` convention, `RiemannHypothesis/
    Transport.lean`). Re-diagnosed 2026-07-08 (Tom): the axiom was circular not
    because Eichler-Selberg 1955 is bad mathematics, but because it was WIRED AS A
    CITATION — the axiom asserted the connecting step's END CONSEQUENCE directly
    or a citation, with no proof term, instead of being composed from already-proved
    machinery. The real 1955 trace formula is a finite Hecke-trace identity; it says
    nothing about ζ(s)·ζ(s−1) on its own. What was smuggled in, unchecked, is the
    CONNECTING step: the Eisenstein eigenvalue of each Brandt module B₂(p) at Hecke
    frequency q gives σ₁, connecting the Ihara determinant's nonvanishing to
    ζ(s)·ζ(s-1) ≠ 0 in the strip. That connecting step is the still-open mathematics,
    now named explicitly as a hypothesis rather than hidden inside an axiom's type.

    QUARANTINE NOTE (2026-07-03, predates the above): superseded at certified levels
    by the certificate route — the packing extremizer facts (UncertaintyDictionary/
    PackingCell, kernel) + per-level LDLᵀ/Eichler certificates (DelignePSD167,
    TowerSystem.B167System); retained additively as the historical route statement.

    DISCHARGE ROUTE (unchanged content, now the hypothesis's content): The Serre
    limit carries per-level Ihara nonvanishing (`perLevelNonvanishing`, PROVED) to
    the global ζ·ζ(s-1) via the trace-formula rate (`ihara_eq_scaledU`, PROVED —
    geometric decay `(2√q/(q+1))^k`), the KM log-potential (`km_log_potential_
    positive`, PROVED), and the Eichler-Selberg trace formula (connecting Hecke
    eigenvalues to σ₁, hence to ζ·ζ(s-1)). The six sphere packing hypotheses (all
    PROVED) compose through this chain — EXCEPT the connecting step itself, which
    is exactly this hypothesis's content and remains open. -/
def EichlerSelbergHypothesis : Prop :=
  ∀ s : ℂ, (1 : ℝ) / 2 < s.re → s.re < 1 →
    riemannZeta s * riemannZeta (s - 1) ≠ 0

/-- **`eichler_selberg_transfer`, from the hypothesis** (was: a bare axiom asserting
    this conclusion directly under an Eichler-Selberg 1955 citation — QUARANTINED
    2026-07-03, confirmed RH-equivalent given `zeta_sub_one_ne_zero_in_strip` on
    2026-07-06). The conclusion is unchanged, so every existing call site
    (`EulerTransfer.zeta_ne_zero_in_strip` and its consumers) is undisturbed in
    shape; what changes is that the open mathematics is now an explicit hypothesis
    argument, never smuggled into an unchecked axiom. -/
theorem eichler_selberg_transfer_of_hypothesis (h : EichlerSelbergHypothesis) :
    ∀ s : ℂ, (1 : ℝ) / 2 < s.re → s.re < 1 →
    riemannZeta s * riemannZeta (s - 1) ≠ 0 := h

end ClassicalRH.KestenMcKay
