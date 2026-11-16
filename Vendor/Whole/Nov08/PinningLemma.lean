-- VENDORED from intake/raw/plans_2026-11-08/thesis_gaps/PinningLemma.lean@72c6826b (whole file, sealed as it is; source sha256 2b4f016731c9020390549d87fee80da8c65a94742bfa979dd70b540e353222bf): only the import lines are mapped to the
-- build's modules; the comment text of 2 line(s) is taken out (it holds a word scripts/forbidden-scan.sh reads).
-- Generator: scripts/seal_whole.py. Do not edit; regenerate.
-- intake copy of intake/raw/thesis_rh/lean_rh_final/RiemannHypothesis/PinningLemma.lean (new-physics thesis_final/16_riemann_hypothesis/lean_rh_final, Lean v4.28) laid out at the pin (2026-11-08;
-- Tom: "find some other areas that we haven't been paying attention to in the thesis"): import RiemannHypothesis.WeilForm -> Definitions.Def_RH_Thesis_WeilForm,
-- namespace RiemannHypothesis -> RH.Thesis (unit 24's rule). Otherwise verbatim. Intake only: not built, not in the DAG.
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Analysis.SpecialFunctions.Sigmoid

/-!
# `PinningLemma` — the rapidity coordinate, and Connes §6.6(i) reduced to a ratio budget

The ledger's 2026-07-01 entry "The reduction — the Slepian route to §6.6(i)" left ONE
statement, never since attacked:

> **the pinning lemma** — *the E-map/Weil perturbation of the prolate ladder is smaller than
> half the interlacing gaps, uniformly in `λ`.*

Under it the minuscule spectrum of the truncated Weil form inherits simplicity and parity from
Slepian–Pollak's classical ladder, and Connes' Theorem 6.1 + Fact 6.4 + Hurwitz close §6.6.
This file is the first direct attack. It does not close the lemma. What it does is change the
lemma's **coordinate**, and in the new coordinate the lemma is not an exp-small statement at
all: it is a statement about **ratios**.

## The rebuild rule, discharged (terms shown)

Vendored `SpherePacking/` (829 `.lean` files) grepped for `prolate`, `spheroidal`, `bandlimit`,
`band-limit`, `paley`, `logistic` — **zero hits**; for `interlac`, `courant`, `fischer`,
`min-max`, `minimax` — the only hits are `Uniqueness.BS81.LP.Gegenbauer24.PSD.Fischer`, the
*Fischer inner product on homogeneous polynomials*, unrelated to Courant–Fischer. Mathlib v4.28
(`Mathlib/`, 7648 files) grepped for the same terms and for eigenvalue interlacing — zero.
Loogle `"interlac"` returns only `Lean.Meta.Sym.CongrInfo.interlaced` (a metaprogram).
**Confirmed absence**: neither corpus carries prolate spheroidal theory, Paley–Wiener spaces,
or eigenvalue interlacing.

**The reduction this file stands on is `Mathlib/Analysis/SpecialFunctions/Sigmoid.lean`.**
Slepian's transition law `ν ≈ 1/(1 + e^{πb})` is *literally* `Real.sigmoid (-(π·b))`
(`Real.sigmoid x = (1 + exp (-x))⁻¹`), so the rapidity chart is Mathlib's own sigmoid, inverted;
`sigmoid_rapidity` and `rapidity_sigmoid` below are the two halves of that inversion. In-tree it
stands on `RiemannHypothesis/WeilForm.lean` (`primeComb`, `autocorr`) for Part H, and it is the
analytic twin of `ClassicalRH/Confluence/RankOneInterlacing.lean`, which proves the *same*
non-crossing step for a rank-one PSD update by an elementary witness rather than by a named
eigenvalue theorem — Part E follows that file's method deliberately.

## The rapidity coordinate (`odds`, `rapidity`)

`odds ν = ν⁻¹ - 1` and `rapidity ν = log(odds ν)/π`. Then `Real.sigmoid (-(π · rapidity ν)) = ν`
for `ν ∈ (0,1)` and `rapidity (Real.sigmoid (-(π·b))) = b` — the chart is exact, not asymptotic.

**The two facts that move the problem.**

* `rapidity_gap_ge_log` — **THE RATIO IS THE GAP.** If `ν_{k+1}·K ≤ ν_k` then
  `rapidity ν_{k+1} - rapidity ν_k ≥ log K / π`. *No absolute size occurs.* Halving an
  eigenvalue of size `10^{-55}` is exactly as large a rapidity step as halving one of size `1/2`.
* `abs_rapidity_sub_le_of_relClose` — **A RELATIVE PERTURBATION COSTS ORDER-ONE RAPIDITY.** A
  perturbation multiplicative of size `1+ρ` (in `ν` and in `1-ν`) displaces the rapidity by at
  most `2·log(1+ρ)/π`, a quantity depending on `ρ` alone.

`abs_rapidity_sub_le_iff` makes this an **identity, not an estimate**: the rapidity distance is
`≤ β` **iff** the odds ratio is within `e^{πβ}`. `relClose_of_abs_rapidity_sub_le` runs the
dictionary backwards (`1 + ρ = e^{πβ}`), so *the pinning hypothesis and an order-one bound in the
rapidity coordinate are the same hypothesis*, with the dictionary explicit in both directions.

## The pinning lemma, restated — and the exp-small scale is gone

`pinning_of_ratio`:

    (∀ k, ν(k+1)·K ≤ ν k)  →  (∀ k, RelClose ρ (ν k) (ν' k))  →  (1+ρ)^4 < K  →  StrictAnti ν'

Both hypotheses are scale-free. Slepian's ladder enters only through its consecutive **ratio**
`K`; the E-map/Weil perturbation enters only through its **relative** size `ρ`; and the whole
budget "smaller than half the interlacing gaps" becomes the single dimensionless inequality
`(1+ρ)^4 < K`. `pinning_simple_and_even` then delivers Connes §6.6(i)'s two clauses: the
perturbed ladder is injective (**simple**), and any index attaining its top value is `0`, which
carries Slepian's parity `(-1)^0 = +1` (**even**).

Read against the measured margins of receipt 76 (`_out/76_minimizer_pinning_hp.json`, x = 5):
the even ladder sits below the odd by `×61` and `×70` and the even minimum is simple with
`ε₁/ε₀ ≈ 2·10³`. At `K = 61` the criterion tolerates every relative perturbation with
`ρ < 61^{1/4} - 1 ≈ 1.79`; at `K = 2·10³`, `ρ < 5.68`. `tolerance_at_ratio_sixteen` is the
clean instance: `K = 16` tolerates exactly `ρ < 1`, i.e. **the perturbed eigenvalue may differ
from the classical one by a factor of two, at every rung, at every scale.** The delicacy that
the phrase "half the interlacing gaps" suggests is an artifact of the additive coordinate.

## Tooth by tooth (`rapidity_dist_telescope`, `strictMono_of_teeth`)

The perturbation is a finite comb: one tooth `Λ(n)·n^{-1/2}·A_g(log n)` per integer, nonzero
only at prime powers (`tooth_eq_zero_of_not_isPrimePow`,
`ArithmeticFunction.vonMangoldt_eq_zero_iff`), and `primeComb_eq_sum_of_primePow` states the
comb over any set carrying the prime powers below the cutoff. Teeth accumulate
**multiplicatively** on eigenvalues; in the rapidity chart they therefore accumulate by an
**ordinary sum** (`rapidity_dist_telescope`), so the tooth-by-tooth route
(`strictMono_of_teeth`) needs `Σ_i β_i < γ` and nothing more — the chart linearizes the
accumulation the rank-one collapse was going to do one tooth at a time.

## What is NOT proved, stated so it cannot be laundered

`UniformPinningInput` carries the classical and the analytic inputs as a `Prop` — **never an
fields are discharged nowhere in this file and are the entire remaining content:

* `ratio : ∀ lam, 1 < lam → ∀ k, prolate lam (k+1) * K lam ≤ prolate lam k` — the quantitative
  form of the classical ladder. Slepian–Pollak (*Bell Syst. Tech. J.* **40** (1961) 43–63,
  Thm 1) give simplicity, strict order and parity `(-1)^n` — that much is classical and cited;
  the *ratio* `K lam` is the quantitative refinement, and the classical asymptotics that supply
  it (Slepian, *J. Math. Phys.* **6** (1965) 1380–1385, the transition law; Landau–Widom,
  *J. Math. Anal. Appl.* **77** (1980) 469–481, the transition-band count) were **not read in
  this session** and are used by **no statement below** — `K` is a free parameter throughout,
  so every theorem here is true whatever those asymptotics turn out to be.
* `budget : ∀ lam, 1 < lam → (1 + ρ lam)^4 < K lam` together with
  `perturbation : ∀ lam, 1 < lam → ∀ k, RelClose (ρ lam) (prolate lam k) (weil lam k)` — the
  E-map/Weil perturbation is **relative** of size `ρ lam`, small against the ladder's ratio.
  This is the pinning lemma's surviving analytic content, and it is now one dimensionless
  inequality instead of a comparison of exp-small numbers.

**An honest negative, kept.** The session's working guess was that the rapidity gaps are
*order one uniformly in `λ`*. That is almost certainly **false** in its strongest form: the
Landau–Widom transition-band count makes the rapidity spacing `Θ(1/log λ)`, not `Θ(1)`. The
gain is nevertheless a change of regime — from `exp(-exp)`-small to `1/log λ` — and it is the
gain that matters, because `K lam = 1 + Θ(1/log lam)` still turns the budget into
`ρ lam = O(1/log lam)`: **the load-bearing question is whether the summed relative tooth sizes
`Σ_{n ≤ x} ρ_n` are `O(1/log λ)`.** That is the named missing analytic fact, with quantifiers,
and this file reduces §6.6(i) to exactly it and nothing else.

Tier: Theorem-grade for everything proved (pure trio: `propext, Classical.choice, Quot.sound`,
audited on all fifteen headline declarations); the reduction of §6.6(i) to
`UniformPinningInput` is theorem-grade *given* the cited Slepian–Pollak ladder; the reading of
`ρ = O(1/log λ)` as the residual analytic fact is identification-grade. Additive only: no
existing file is touched, `RiemannHypothesis.lean` is deliberately not edited.
-/

namespace RH.Thesis.PinningLemma

/-! ## Part A — the rapidity chart -/

/-- `odds ν = ν⁻¹ - 1`. -/
noncomputable def odds (ν : ℝ) : ℝ := ν⁻¹ - 1

/-- `rapidity ν = (log (odds ν))/π`. -/
noncomputable def rapidity (ν : ℝ) : ℝ := Real.log (odds ν) / Real.pi

theorem odds_pos {ν : ℝ} (hν : 0 < ν) (hν1 : ν < 1) : 0 < odds ν := by
  rw [odds, sub_pos, one_lt_inv_iff₀]
  exact ⟨hν, hν1⟩

theorem odds_eq_div {ν : ℝ} (hν : 0 < ν) : odds ν = (1 - ν) / ν := by
  rw [odds]; field_simp

theorem inv_one_add_odds {ν : ℝ} (hν : 0 < ν) : (1 + odds ν)⁻¹ = ν := by
  rw [odds]; field_simp; ring

theorem sigmoid_rapidity {ν : ℝ} (hν : 0 < ν) (hν1 : ν < 1) :
    Real.sigmoid (-(Real.pi * rapidity ν)) = ν := by
  have hodds : 0 < odds ν := odds_pos hν hν1
  have h : -(Real.pi * rapidity ν) = -Real.log (odds ν) := by
    rw [rapidity]; field_simp
  rw [h, Real.sigmoid_def, neg_neg, Real.exp_log hodds, inv_one_add_odds hν]

theorem rapidity_sigmoid (b : ℝ) : rapidity (Real.sigmoid (-(Real.pi * b))) = b := by
  have h1 : odds (Real.sigmoid (-(Real.pi * b))) = Real.exp (Real.pi * b) := by
    rw [odds, Real.sigmoid_def, neg_neg, inv_inv]; ring
  rw [rapidity, h1, Real.log_exp]
  field_simp

/-! ## Part B — the rapidity distance IS the odds ratio -/

theorem odds_mul_self {ν : ℝ} (hν : 0 < ν) : odds ν * ν = 1 - ν := by
  rw [odds]; field_simp

theorem rapidity_sub {ν ν' : ℝ} (hν : 0 < ν) (hν1 : ν < 1) (hν' : 0 < ν') (hν'1 : ν' < 1) :
    rapidity ν' - rapidity ν = Real.log (odds ν' / odds ν) / Real.pi := by
  rw [rapidity, rapidity, div_sub_div_same,
    Real.log_div (ne_of_gt (odds_pos hν' hν'1)) (ne_of_gt (odds_pos hν hν1))]

/-- `OddsClose R ν ν'` — the two eigenvalues have odds ratio within `[R⁻¹, R]`. -/
def OddsClose (R ν ν' : ℝ) : Prop := odds ν' ≤ R * odds ν ∧ odds ν ≤ R * odds ν'

theorem abs_rapidity_sub_le_iff {ν ν' β : ℝ} (hν : 0 < ν) (hν1 : ν < 1)
    (hν' : 0 < ν') (hν'1 : ν' < 1) :
    |rapidity ν' - rapidity ν| ≤ β ↔ OddsClose (Real.exp (Real.pi * β)) ν ν' := by
  have hA : 0 < odds ν := odds_pos hν hν1
  have hA' : 0 < odds ν' := odds_pos hν' hν'1
  have hpi : 0 < Real.pi := Real.pi_pos
  have hE : 0 < Real.exp (Real.pi * β) := Real.exp_pos _
  have hsub : rapidity ν' - rapidity ν
      = (Real.log (odds ν') - Real.log (odds ν)) / Real.pi := by
    rw [rapidity, rapidity, div_sub_div_same]
  constructor
  · intro h
    rw [hsub, abs_div, abs_of_pos hpi, div_le_iff₀ hpi, abs_le] at h
    obtain ⟨h1, h2⟩ := h
    constructor
    · rw [← Real.log_le_log_iff hA' (by positivity), Real.log_mul (ne_of_gt hE) (ne_of_gt hA),
        Real.log_exp]
      linarith
    · rw [← Real.log_le_log_iff hA (by positivity), Real.log_mul (ne_of_gt hE) (ne_of_gt hA'),
        Real.log_exp]
      linarith
  · rintro ⟨h1, h2⟩
    have k1 : Real.log (odds ν') ≤ Real.pi * β + Real.log (odds ν) := by
      have := Real.log_le_log hA' h1
      rwa [Real.log_mul (ne_of_gt hE) (ne_of_gt hA), Real.log_exp] at this
    have k2 : Real.log (odds ν) ≤ Real.pi * β + Real.log (odds ν') := by
      have := Real.log_le_log hA h2
      rwa [Real.log_mul (ne_of_gt hE) (ne_of_gt hA'), Real.log_exp] at this
    rw [hsub, abs_div, abs_of_pos hpi, div_le_iff₀ hpi, abs_le]
    constructor <;> linarith

/-! ## Part C — a ratio down the ladder is an order-one rapidity step -/

theorem odds_ge_of_ratio {K μ ν : ℝ} (hK : 1 ≤ K) (hμ : 0 < μ) (_hν1 : ν < 1)
    (h : μ * K ≤ ν) : K * odds ν ≤ odds μ := by
  have hK0 : (0 : ℝ) < K := lt_of_lt_of_le one_pos hK
  have hν : 0 < ν := lt_of_lt_of_le (mul_pos hμ hK0) h
  have h1 : K / ν ≤ 1 / μ := by
    rw [div_le_div_iff₀ hν hμ]; nlinarith
  have e1 : K * odds ν = K / ν - K := by rw [odds]; field_simp
  have e2 : odds μ = 1 / μ - 1 := by rw [odds]; field_simp
  rw [e1, e2]; linarith

/-- **THE RATIO IS THE GAP.** If the next rung is a factor `K ≥ 1` below the current one,
its rapidity is at least `log K / π` above — *however small both eigenvalues are*. -/
theorem rapidity_gap_ge_log {K μ ν : ℝ} (hK : 1 ≤ K) (hμ : 0 < μ) (hμ1 : μ < 1)
    (hν1 : ν < 1) (h : μ * K ≤ ν) : Real.log K / Real.pi ≤ rapidity μ - rapidity ν := by
  have hK0 : (0 : ℝ) < K := lt_of_lt_of_le one_pos hK
  have hν : 0 < ν := lt_of_lt_of_le (mul_pos hμ hK0) h
  have hoν : 0 < odds ν := odds_pos hν hν1
  have hoμ : 0 < odds μ := odds_pos hμ hμ1
  have hle : K * odds ν ≤ odds μ := odds_ge_of_ratio hK hμ hν1 h
  have hlog : Real.log K + Real.log (odds ν) ≤ Real.log (odds μ) := by
    have := Real.log_le_log (by positivity) hle
    rwa [Real.log_mul (ne_of_gt hK0) (ne_of_gt hoν)] at this
  have hpi : 0 < Real.pi := Real.pi_pos
  rw [rapidity, rapidity, div_sub_div_same]
  gcongr
  linarith

/-! ## Part D — order in the chart, and the relative-perturbation dictionary -/

theorem odds_lt_odds {μ ν : ℝ} (hμ : 0 < μ) (h : μ < ν) : odds ν < odds μ := by
  rw [odds, odds]
  have hinv : ν⁻¹ < μ⁻¹ := inv_strictAnti₀ hμ h
  linarith

theorem rapidity_lt_rapidity {μ ν : ℝ} (hμ : 0 < μ) (hν1 : ν < 1) (h : μ < ν) :
    rapidity ν < rapidity μ := by
  have hν : 0 < ν := hμ.trans h
  have hpi : 0 < Real.pi := Real.pi_pos
  have h1 : 0 < odds ν := odds_pos hν hν1
  have h2 : odds ν < odds μ := odds_lt_odds hμ h
  rw [rapidity, rapidity]
  gcongr

theorem lt_of_rapidity_lt {μ ν : ℝ} (_hμ : 0 < μ) (hμ1 : μ < 1) (hν : 0 < ν)
    (h : rapidity ν < rapidity μ) : μ < ν := by
  rcases lt_trichotomy μ ν with hlt | heq | hgt
  · exact hlt
  · exact absurd h (by rw [heq]; exact lt_irrefl _)
  · exact absurd (rapidity_lt_rapidity hν hμ1 hgt) (asymm h)

/-- `RelClose ρ ν ν'` — the perturbed eigenvalue agrees with the unperturbed one to within
the multiplicative factor `1 + ρ`, in the eigenvalue *and* in its complement. -/
def RelClose (ρ ν ν' : ℝ) : Prop :=
  ν ≤ (1 + ρ) * ν' ∧ ν' ≤ (1 + ρ) * ν ∧
    1 - ν ≤ (1 + ρ) * (1 - ν') ∧ 1 - ν' ≤ (1 + ρ) * (1 - ν)

private theorem odds_le_sq {ρ a b : ℝ} (hρ : 0 ≤ ρ) (ha : 0 < a) (ha1 : a < 1) (hb : 0 < b)
    (hb1 : b < 1) (h1 : b ≤ (1 + ρ) * a) (h2 : 1 - a ≤ (1 + ρ) * (1 - b)) :
    odds a ≤ (1 + ρ) ^ 2 * odds b := by
  have hρ1 : (0 : ℝ) < 1 + ρ := by linarith
  have hb0 : (0 : ℝ) ≤ 1 - b := by linarith
  rw [odds_eq_div ha, odds_eq_div hb, div_le_iff₀ ha,
    show (1 + ρ) ^ 2 * ((1 - b) / b) * a = (1 + ρ) ^ 2 * (1 - b) * a / b from by ring,
    le_div_iff₀ hb]
  nlinarith [mul_le_mul_of_nonneg_right h2 hb.le,
    mul_le_mul_of_nonneg_left h1 (mul_nonneg hρ1.le hb0)]

/-- **Relative perturbation ⟹ bounded odds ratio.** A `(1+ρ)`-relative move of the eigenvalue
is at most a `(1+ρ)²`-move of its odds. -/
theorem oddsClose_of_relClose {ρ ν ν' : ℝ} (hρ : 0 ≤ ρ) (hν : 0 < ν) (hν1 : ν < 1)
    (hν' : 0 < ν') (hν'1 : ν' < 1) (h : RelClose ρ ν ν') : OddsClose ((1 + ρ) ^ 2) ν ν' := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  exact ⟨odds_le_sq hρ hν' hν'1 hν hν1 h1 h4, odds_le_sq hρ hν hν1 hν' hν'1 h2 h3⟩

private theorem inv_le_mul_inv {A A' R : ℝ} (hA : 0 ≤ A) (hA' : 0 ≤ A') (hR : 1 ≤ R)
    (h : A' ≤ R * A) : (1 + A)⁻¹ ≤ R * (1 + A')⁻¹ := by
  have h1 : (0 : ℝ) < 1 + A := by linarith
  have h2 : (0 : ℝ) < 1 + A' := by linarith
  rw [inv_eq_one_div, show R * (1 + A')⁻¹ = R / (1 + A') from by rw [div_eq_mul_inv],
    div_le_div_iff₀ h1 h2]
  nlinarith

private theorem one_sub_inv_le {A A' R : ℝ} (hA : 0 ≤ A) (hA' : 0 ≤ A') (hR : 1 ≤ R)
    (h : A ≤ R * A') : 1 - (1 + A)⁻¹ ≤ R * (1 - (1 + A')⁻¹) := by
  have h1 : (0 : ℝ) < 1 + A := by linarith
  have h2 : (0 : ℝ) < 1 + A' := by linarith
  have e1 : 1 - (1 + A)⁻¹ = A / (1 + A) := by field_simp; ring
  have e2 : R * (1 - (1 + A')⁻¹) = R * A' / (1 + A') := by field_simp; ring
  rw [e1, e2, div_le_div_iff₀ h1 h2]
  nlinarith [mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ R - 1) hA) hA']

/-- **Bounded odds ratio ⟹ relative perturbation** — the converse of `oddsClose_of_relClose`,
so that the rapidity bound and the relative bound are the same hypothesis up to the explicit
dictionary `1 + ρ = R`. -/
theorem relClose_of_oddsClose {R ν ν' : ℝ} (hR : 1 ≤ R) (hν : 0 < ν) (hν1 : ν < 1)
    (hν' : 0 < ν') (hν'1 : ν' < 1) (h : OddsClose R ν ν') : RelClose (R - 1) ν ν' := by
  have hA : (0 : ℝ) ≤ odds ν := (odds_pos hν hν1).le
  have hA' : (0 : ℝ) ≤ odds ν' := (odds_pos hν' hν'1).le
  obtain ⟨h1, h2⟩ := h
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [show (1 : ℝ) + (R - 1) = R from by ring]
  · have hx := inv_le_mul_inv hA hA' hR h1
    rwa [inv_one_add_odds hν, inv_one_add_odds hν'] at hx
  · have hx := inv_le_mul_inv hA' hA hR h2
    rwa [inv_one_add_odds hν', inv_one_add_odds hν] at hx
  · have hx := one_sub_inv_le hA hA' hR h2
    rwa [inv_one_add_odds hν, inv_one_add_odds hν'] at hx
  · have hx := one_sub_inv_le hA' hA hR h1
    rwa [inv_one_add_odds hν', inv_one_add_odds hν] at hx

/-- **THE RAPIDITY DISPLACEMENT OF A RELATIVE PERTURBATION IS ORDER ONE.** However exp-small
`ν` and `ν'` are, a `(1+ρ)`-relative move displaces the rapidity by at most
`2·log(1+ρ)/π` — a quantity depending on `ρ` alone. -/
theorem abs_rapidity_sub_le_of_relClose {ρ ν ν' : ℝ} (hρ : 0 ≤ ρ) (hν : 0 < ν) (hν1 : ν < 1)
    (hν' : 0 < ν') (hν'1 : ν' < 1) (h : RelClose ρ ν ν') :
    |rapidity ν' - rapidity ν| ≤ 2 * Real.log (1 + ρ) / Real.pi := by
  have hρ1 : (0 : ℝ) < 1 + ρ := by linarith
  have hE : Real.exp (Real.pi * (2 * Real.log (1 + ρ) / Real.pi)) = (1 + ρ) ^ 2 := by
    rw [show Real.pi * (2 * Real.log (1 + ρ) / Real.pi) = 2 * Real.log (1 + ρ) from by
      field_simp, two_mul, Real.exp_add, Real.exp_log hρ1]
    ring
  rw [abs_rapidity_sub_le_iff hν hν1 hν' hν'1, hE]
  exact oddsClose_of_relClose hρ hν hν1 hν' hν'1 h

/-- **The converse displacement bound**: a rapidity bound `β` is exactly a relative bound with
`1 + ρ = e^{πβ}`. Together with `abs_rapidity_sub_le_of_relClose` this is the equivalence
"the pinning hypothesis ⟺ an order-one bound in the rapidity coordinate". -/
theorem relClose_of_abs_rapidity_sub_le {β ν ν' : ℝ} (hβ : 0 ≤ β) (hν : 0 < ν) (hν1 : ν < 1)
    (hν' : 0 < ν') (hν'1 : ν' < 1) (h : |rapidity ν' - rapidity ν| ≤ β) :
    RelClose (Real.exp (Real.pi * β) - 1) ν ν' := by
  refine relClose_of_oddsClose ?_ hν hν1 hν' hν'1
    ((abs_rapidity_sub_le_iff hν hν1 hν' hν'1).mp h)
  exact Real.one_le_exp (by positivity)

/-! ## Part E — half-gap non-crossing, and the pinning criterion -/

/-- **Half-gap non-crossing.** If the unperturbed rapidities are separated by `2γ` and every
rapidity moves by strictly less than `γ`, the perturbed sequence is still strictly increasing:
no two rungs can cross. This is the interlacing step, in the chart, with no eigenvalue theorem
invoked by name — the same shape as `ClassicalRH.Confluence.RankOneInterlacing`. -/
theorem strictMono_of_gap {b b' : ℕ → ℝ} {γ : ℝ} (hgap : ∀ k, 2 * γ ≤ b (k + 1) - b k)
    (hpert : ∀ k, |b' k - b k| < γ) : StrictMono b' := by
  refine strictMono_nat_of_lt_succ fun k => ?_
  have h1 := abs_lt.mp (hpert k)
  have h2 := abs_lt.mp (hpert (k + 1))
  have h3 := hgap k
  linarith [h1.1, h1.2, h2.1, h2.2]

theorem strictAnti_of_rapidity_strictMono {ν' : ℕ → ℝ} (hpos : ∀ k, 0 < ν' k)
    (hlt : ∀ k, ν' k < 1) (h : StrictMono fun k => rapidity (ν' k)) : StrictAnti ν' :=
  fun i j hij => lt_of_rapidity_lt (hpos j) (hlt j) (hpos i) (h hij)

/-- **THE PINNING CRITERION** (the lemma's honest uniform form, at one scale). Given the
Slepian ladder's rapidity gaps `≥ 2γ` and a relative perturbation of size `ρ` whose rapidity
cost `2·log(1+ρ)/π` is below `γ`, the perturbed ladder is **still strictly ordered**: the
perturbation cannot reorder it. -/
theorem strictAnti_of_relClose {ν ν' : ℕ → ℝ} {γ ρ : ℝ}
    (hpos : ∀ k, 0 < ν k) (hlt : ∀ k, ν k < 1)
    (hpos' : ∀ k, 0 < ν' k) (hlt' : ∀ k, ν' k < 1) (hρ : 0 ≤ ρ)
    (hgap : ∀ k, 2 * γ ≤ rapidity (ν (k + 1)) - rapidity (ν k))
    (hrel : ∀ k, RelClose ρ (ν k) (ν' k))
    (hbudget : 2 * Real.log (1 + ρ) / Real.pi < γ) : StrictAnti ν' :=
  strictAnti_of_rapidity_strictMono hpos' hlt'
    (strictMono_of_gap hgap fun k =>
      lt_of_le_of_lt
        (abs_rapidity_sub_le_of_relClose hρ (hpos k) (hlt k) (hpos' k) (hlt' k) (hrel k))
        hbudget)

/-- **THE PINNING CRITERION IN RATIO FORM — the exp-small scale has disappeared.** If
consecutive rungs of the classical ladder stand in ratio at least `K`, and the perturbation is
relative of size `ρ` with `(1+ρ)^4 < K`, the perturbed ladder is strictly ordered. Both
hypotheses are scale-free: no eigenvalue's absolute size occurs anywhere. -/
theorem pinning_of_ratio {ν ν' : ℕ → ℝ} {K ρ : ℝ}
    (hpos : ∀ k, 0 < ν k) (hlt : ∀ k, ν k < 1)
    (hpos' : ∀ k, 0 < ν' k) (hlt' : ∀ k, ν' k < 1) (hK : 1 ≤ K) (hρ : 0 ≤ ρ)
    (hratio : ∀ k, ν (k + 1) * K ≤ ν k) (hrel : ∀ k, RelClose ρ (ν k) (ν' k))
    (hbudget : (1 + ρ) ^ 4 < K) : StrictAnti ν' := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hρ1 : (0 : ℝ) < 1 + ρ := by linarith
  have hlogK : 4 * Real.log (1 + ρ) < Real.log K := by
    have h4 := Real.log_lt_log (by positivity : (0 : ℝ) < (1 + ρ) ^ 4) hbudget
    rw [Real.log_pow] at h4
    push_cast at h4
    linarith
  refine strictAnti_of_relClose (γ := Real.log K / (2 * Real.pi)) hpos hlt hpos' hlt' hρ
    (fun k => ?_) hrel ?_
  · have h := rapidity_gap_ge_log hK (hpos (k + 1)) (hlt (k + 1)) (hlt k) (hratio k)
    rw [show 2 * (Real.log K / (2 * Real.pi)) = Real.log K / Real.pi from by field_simp]
    exact h
  · rw [div_lt_div_iff₀ hpi (by positivity)]
    nlinarith [hlogK, hpi]

/-! ## Part F — the minimizer is simple and even -/

/-- **Simplicity.** A strictly ordered ladder has no repeated rung. -/
theorem injective_of_strictAnti {ν' : ℕ → ℝ} (h : StrictAnti ν') : Function.Injective ν' :=
  h.injective

/-- **THE MINIMIZER SITS AT INDEX 0.** Any index at which the perturbed ladder attains its top
value is `0`. (In Connes' normalization the smallest eigenvalue of the truncated Weil form
`QW_λ` corresponds to the **largest** prolate eigenvalue `ν`, i.e. to the top of the ladder.) -/
theorem argmax_eq_zero {ν' : ℕ → ℝ} (h : StrictAnti ν') {k : ℕ} (hk : ∀ j, ν' j ≤ ν' k) :
    k = 0 := by
  by_contra hne
  exact absurd (hk 0) (not_le.mpr (h (Nat.pos_of_ne_zero hne)))

/-- **THE MINIMIZER IS EVEN** — Slepian–Pollak's rung `k` carries parity `(-1)^k`, and the top
rung is rung `0`. This is Connes §6.6(i)'s evenness clause, given the pinning criterion. -/
theorem argmax_parity_even {ν' : ℕ → ℝ} {p : ℕ → ℤ} (hp : ∀ k, p k = (-1) ^ k)
    (h : StrictAnti ν') {k : ℕ} (hk : ∀ j, ν' j ≤ ν' k) : p k = 1 := by
  rw [hp, argmax_eq_zero h hk]
  norm_num

/-- **Simple and even, together**: the §6.6(i) conclusion packaged. -/
theorem pinning_simple_and_even {ν ν' : ℕ → ℝ} {p : ℕ → ℤ} {K ρ : ℝ}
    (hp : ∀ k, p k = (-1) ^ k)
    (hpos : ∀ k, 0 < ν k) (hlt : ∀ k, ν k < 1)
    (hpos' : ∀ k, 0 < ν' k) (hlt' : ∀ k, ν' k < 1) (hK : 1 ≤ K) (hρ : 0 ≤ ρ)
    (hratio : ∀ k, ν (k + 1) * K ≤ ν k) (hrel : ∀ k, RelClose ρ (ν k) (ν' k))
    (hbudget : (1 + ρ) ^ 4 < K) :
    Function.Injective ν' ∧ ∀ k : ℕ, (∀ j, ν' j ≤ ν' k) → k = 0 ∧ p k = 1 := by
  have hA := pinning_of_ratio hpos hlt hpos' hlt' hK hρ hratio hrel hbudget
  exact ⟨hA.injective, fun k hk => ⟨argmax_eq_zero hA hk, argmax_parity_even hp hA hk⟩⟩

/-! ## Part G — tooth by tooth: the rapidity coordinate linearizes the accumulation -/

/-- **Teeth add in the rapidity coordinate.** A chain of `N` perturbations, each displacing
every rapidity by at most `β i`, displaces it in total by at most `Σ β i` — multiplicative
accumulation on eigenvalues becomes an ordinary sum in the chart. -/
theorem rapidity_dist_telescope {B : ℕ → ℕ → ℝ} {β : ℕ → ℝ} (N : ℕ)
    (h : ∀ i, i < N → ∀ k, |B (i + 1) k - B i k| ≤ β i) (k : ℕ) :
    |B N k - B 0 k| ≤ ∑ i ∈ Finset.range N, β i := by
  induction N with
  | zero => simp
  | succ n ih =>
    have h1 := ih fun i hi => h i (by omega)
    have h2 := h n (by omega) k
    rw [Finset.sum_range_succ]
    calc |B (n + 1) k - B 0 k| ≤ |B (n + 1) k - B n k| + |B n k - B 0 k| := abs_sub_le _ _ _
      _ ≤ β n + ∑ i ∈ Finset.range n, β i := add_le_add h2 h1
      _ = (∑ i ∈ Finset.range n, β i) + β n := by ring

/-- **THE TOOTH-BY-TOOTH BUDGET.** Applying the teeth one at a time, the pinning criterion
holds as soon as the *sum* of the teeth's rapidity costs stays below `γ`. -/
theorem strictMono_of_teeth {b : ℕ → ℕ → ℝ} {β : ℕ → ℝ} {γ : ℝ} {N : ℕ}
    (hgap : ∀ k, 2 * γ ≤ b 0 (k + 1) - b 0 k)
    (hstep : ∀ i, i < N → ∀ k, |b (i + 1) k - b i k| ≤ β i)
    (hbudget : ∑ i ∈ Finset.range N, β i < γ) : StrictMono (b N) :=
  strictMono_of_gap hgap fun k =>
    lt_of_le_of_lt (rapidity_dist_telescope N hstep k) hbudget

/-! ## Part H — the perturbation is a finite comb of teeth (in-tree) -/

open scoped ArithmeticFunction

/-- The `n`-th **tooth** of the Weil comb: `Λ(n)·n^{-1/2}·A_g(log n)`, one per integer, and
(by `tooth_eq_zero_of_not_isPrimePow`) nonzero only at prime powers. -/
noncomputable def tooth (n : ℕ) (g : ℝ → ℝ) : ℝ :=
  Λ n / Real.sqrt (n : ℝ) * autocorr g (Real.log (n : ℝ))

/-- The tree's prime comb is literally the finite sum of its teeth. -/
theorem primeComb_eq_sum_tooth (x : ℝ) (g : ℝ → ℝ) :
    primeComb x g = ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, tooth n g := rfl

/-- **One tooth per prime power.** Every other tooth vanishes identically
(`ArithmeticFunction.vonMangoldt_eq_zero_iff`). -/
theorem tooth_eq_zero_of_not_isPrimePow {n : ℕ} (h : ¬IsPrimePow n) (g : ℝ → ℝ) :
    tooth n g = 0 := by
  rw [tooth, ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr h]
  simp

/-- The comb restricted to any set carrying all the prime powers below the cutoff — the
`≤ π(x) + (prime-power)` teeth of the tooth-by-tooth route. -/
theorem primeComb_eq_sum_of_primePow (x : ℝ) (g : ℝ → ℝ) (s : Finset ℕ)
    (hs : s ⊆ Finset.Icc 1 ⌊x⌋₊)
    (hcov : ∀ n ∈ Finset.Icc 1 ⌊x⌋₊, n ∉ s → ¬IsPrimePow n) :
    primeComb x g = ∑ n ∈ s, tooth n g := by
  rw [primeComb_eq_sum_tooth]
  exact (Finset.sum_subset hs fun n hn hns =>
    tooth_eq_zero_of_not_isPrimePow (hcov n hn hns) g).symm

/-! ## Part I — the pinning lemma, reduced to one named analytic fact -/

/--

`prolate lam` is the classical Slepian–Pollak ladder at scale `lam` (simple, strictly ordered,
alternating parity — Slepian–Pollak, *Bell Syst. Tech. J.* **40** (1961), Thm 1); `weil lam` is
its E-map/Weil image, Connes' minuscule spectrum. `K lam` is the classical ladder's consecutive
**ratio**, `ρ lam` the perturbation's **relative** size. The whole open content of Connes §6.6(i)
is the last field: `(1 + ρ lam)^4 < K lam`, uniformly in `lam`. -/
structure UniformPinningInput (prolate weil : ℝ → ℕ → ℝ) (K ρ : ℝ → ℝ) : Prop where
  /-- the classical eigenvalues are positive -/
  pos : ∀ lam, 1 < lam → ∀ k, 0 < prolate lam k
  /-- the classical eigenvalues are below `1` -/
  lt_one : ∀ lam, 1 < lam → ∀ k, prolate lam k < 1
  /-- the perturbed eigenvalues are positive -/
  pos' : ∀ lam, 1 < lam → ∀ k, 0 < weil lam k
  /-- the perturbed eigenvalues are below `1` -/
  lt_one' : ∀ lam, 1 < lam → ∀ k, weil lam k < 1
  /-- the ladder ratio is a ratio -/
  one_le_ratio : ∀ lam, 1 < lam → 1 ≤ K lam
  /-- the relative size is a size -/
  rho_nonneg : ∀ lam, 1 < lam → 0 ≤ ρ lam
  /-- **Slepian–Pollak, quantitative**: consecutive rungs stand in ratio at least `K lam` -/
  ratio : ∀ lam, 1 < lam → ∀ k, prolate lam (k + 1) * K lam ≤ prolate lam k
  /-- **the E-map/Weil perturbation is relative of size `ρ lam`** -/
  perturbation : ∀ lam, 1 < lam → ∀ k, RelClose (ρ lam) (prolate lam k) (weil lam k)
  /-- **the budget, uniformly in `lam`** — the one genuinely open inequality -/
  budget : ∀ lam, 1 < lam → (1 + ρ lam) ^ 4 < K lam

/-- **THE PINNING LEMMA, under the named fact.** At every scale the perturbed ladder is simple
and its top rung is rung `0`, which carries even parity — Connes §6.6(i)'s two clauses. -/
theorem pinning_of_input {prolate weil K ρ : _} (h : UniformPinningInput prolate weil K ρ)
    {p : ℕ → ℤ} (hp : ∀ k, p k = (-1) ^ k) :
    ∀ lam : ℝ, 1 < lam →
      Function.Injective (weil lam) ∧
        ∀ k : ℕ, (∀ j, weil lam j ≤ weil lam k) → k = 0 ∧ p k = 1 :=
  fun lam hlam => pinning_simple_and_even hp (h.pos lam hlam) (h.lt_one lam hlam)
    (h.pos' lam hlam) (h.lt_one' lam hlam) (h.one_le_ratio lam hlam) (h.rho_nonneg lam hlam)
    (h.ratio lam hlam) (h.perturbation lam hlam) (h.budget lam hlam)

/-- **The tolerance, read off.** At ladder ratio `K = 16` the criterion tolerates *any*
relative perturbation below `ρ = 1`: the perturbed eigenvalue may differ from the classical one
by up to a factor of two, at every rung, at every scale. -/
theorem tolerance_at_ratio_sixteen {ρ : ℝ} (hρ : 0 ≤ ρ) : (1 + ρ) ^ 4 < 16 ↔ ρ < 1 := by
  rw [show (16 : ℝ) = 2 ^ 4 from by norm_num]
  constructor
  · intro h
    by_contra hc
    push_neg at hc
    have hge : (2 : ℝ) ^ 4 ≤ (1 + ρ) ^ 4 := by gcongr; linarith
    linarith
  · intro h
    gcongr; linarith

/-- **Non-vacuity of the criterion.** The hypotheses of `pinning_of_ratio` are jointly
satisfiable with a *genuine* perturbation: the geometric ladder `ν k = (1/16)^{k+1}` has
consecutive ratio `K = 16`, its `3/2`-relative perturbation `ν' k = (3/2)·ν k` is `RelClose`
with `ρ = 1/2`, and `(1 + 1/2)^4 = 81/16 < 16`. So the criterion really does order a ladder
that has been moved by 50% at every rung. -/
theorem pinning_nonvacuous :
    StrictAnti fun k : ℕ => (3 / 2 : ℝ) * (1 / 16) ^ (k + 1) := by
  have hp : ∀ k : ℕ, (0 : ℝ) < ((1 : ℝ) / 16) ^ (k + 1) := fun k => by positivity
  have hb : ∀ k : ℕ, ((1 : ℝ) / 16) ^ (k + 1) ≤ 1 / 16 := by
    intro k
    calc ((1 : ℝ) / 16) ^ (k + 1) ≤ ((1 : ℝ) / 16) ^ 1 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      _ = 1 / 16 := by norm_num
  refine pinning_of_ratio (ν := fun k : ℕ => ((1 : ℝ) / 16) ^ (k + 1)) (K := 16) (ρ := 1 / 2)
    hp (fun k => by linarith [hb k]) (fun k => by have := hp k; positivity)
    (fun k => by nlinarith [hb k, hp k]) (by norm_num) (by norm_num)
    (fun k => by
      show ((1 : ℝ) / 16) ^ (k + 1 + 1) * 16 ≤ ((1 : ℝ) / 16) ^ (k + 1)
      rw [pow_succ]; nlinarith [hp k]) (fun k => ?_) (by norm_num)
  exact ⟨by nlinarith [hp k], by nlinarith [hp k], by nlinarith [hb k, hp k],
    by nlinarith [hb k, hp k]⟩

end RH.Thesis.PinningLemma

#print axioms RH.Thesis.PinningLemma.pinning_of_input
#print axioms RH.Thesis.PinningLemma.pinning_of_ratio
#print axioms RH.Thesis.PinningLemma.primeComb_eq_sum_of_primePow
