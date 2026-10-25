import RiemannHypothesis.Oscillator
import RiemannHypothesis.BalanceLimit
import RiemannHypothesis.Payment
import RiemannHypothesis.PNTCite

/-!
# `RouteBridges` — two routes opened by structural similarity (skeletons, 2026-07-05)

Tom's principle: structural similarities open NEW ROUTES — pieces that need
to come together. Two shape-pairs from the concordance, staked as routes:

## Route 1 — THE LADDER (Fischer ↔ Oscillator; socket 3's Candidate A, constructive)
The corpus's Fischer machinery turns a ladder pair (X·, ∂) into a COMPLETE
orthogonal decomposition (Harm ⊕ r²·P) with automatic Gram positivity. The
window twin: Oscillator's (A, A†) with parity grading and ker A = the mirror
line. If the decomposition transcribes, the certificate's sectors EXIST as
ladder levels — positivity automatic, paid mode = the kernel.

## Route 2 — THE ANOMALY (E₂ ↔ Balance; F3's method)
The corpus proves E₂'s quasi-modular anomaly by an exchange-of-summation
residue (E2.Transform). The balance constant 2+γ−ln4π is the same species:
a renormalized residue of four divergent lines. The σ-spine seal: the E₂
anomaly and ζ(s)ζ(s−1)'s pole are ONE feature in two coordinate systems.
The route: extract the four line limits by the anomaly method; the
assembly is already kernel algebra (`BalanceLimit.balance_constant`).
-/

namespace RiemannHypothesis.RouteBridges

open MeasureTheory RiemannHypothesis.Oscillator

/-! ## Route 1 — the ladder -/

/-- **The ground state is simple** (the ladder route's keystone): any smooth
solution of `A f = 0`, i.e. `f' = th·f`, is a multiple of `cosh(w/2)`.
ODE uniqueness — PROVABLE (Gronwall/`ODE_solution_unique` family in Mathlib);
staked as the route's first brick. -/
lemma ground_state_simple (f : ℝ → ℝ) (hf : Differentiable ℝ f)
    (hker : ∀ w, deriv f w = th w * f w) :
    ∃ c : ℝ, ∀ w, f w = c * Real.cosh (w / 2) := by
  -- the quotient g = f / cosh(w/2)
  set g : ℝ → ℝ := fun w => f w / Real.cosh (w / 2) with hg_def
  have hc_at : ∀ w, HasDerivAt (fun w : ℝ => Real.cosh (w / 2))
      (Real.sinh (w / 2) * (1 / 2)) w := by
    intro w
    have hh : HasDerivAt (fun w : ℝ => w / 2) (1 / 2) w := by
      simpa using (hasDerivAt_id w).div_const 2
    exact HasDerivAt.cosh hh
  have hg_at : ∀ w, HasDerivAt g 0 w := by
    intro w
    have hfat : HasDerivAt f (deriv f w) w := (hf w).hasDerivAt
    have hne : Real.cosh (w / 2) ≠ 0 := (Real.cosh_pos _).ne'
    have hdiv := hfat.div (hc_at w) hne
    have hval : (deriv f w * Real.cosh (w / 2) -
        f w * (Real.sinh (w / 2) * (1 / 2))) / Real.cosh (w / 2) ^ 2 = 0 := by
      rw [hker w]
      unfold th
      rw [Real.tanh_eq_sinh_div_cosh]
      field_simp
      ring
    rw [hval] at hdiv
    exact hdiv
  have hg_diff : Differentiable ℝ g := fun w => (hg_at w).differentiableAt
  have hg_deriv : ∀ w, deriv g w = 0 := fun w => (hg_at w).deriv
  have hconst := is_const_of_deriv_eq_zero hg_diff hg_deriv
  refine ⟨f 0, fun w => ?_⟩
  have hthis := hconst w 0
  simp only [hg_def] at hthis
  have hne : Real.cosh (w / 2) ≠ 0 := (Real.cosh_pos _).ne'
  have h0 : Real.cosh ((0 : ℝ) / 2) = 1 := by norm_num
  rw [h0, div_one] at hthis
  field_simp [hne] at hthis
  linarith [hthis]

/-- **The mirror line's mass is positive** (the split's denominator): the
mirror mode's L² mass `∫ d²` is strictly positive. On the inner ball
`[−a, a]` (where the taper is flat at `1`) the integrand is `cosh²(w/2) ≥ 1`,
so the integral is at least `a + sinh a > 0`; `setIntegral_le_integral`
lifts that to the whole line. The interval computation is
`Payment.poleMoment_mirror_lower`'s, with `d²` in place of `cosh²·β`. -/
lemma sq_integral_mirrorMode_pos (x : ℝ) (hx : 1 < x) :
    0 < ∫ w, Payment.mirrorMode x hx w ^ 2 := by
  set a : ℝ := Real.log x / 2 - min (Real.log x / 4) (3 / 20) with ha
  have hlogpos : 0 < Real.log x := Real.log_pos hx
  have hmin_le : min (Real.log x / 4) (3 / 20 : ℝ) ≤ Real.log x / 4 := min_le_left _ _
  have ha_pos : 0 < a := by rw [ha]; linarith
  have hle : (-a) ≤ a := by linarith
  have hrIn : (Payment.mirrorBump x hx).rIn = a := ha.symm
  have hFint : Integrable (fun w => Payment.mirrorMode x hx w ^ 2) := by
    have hrw : (fun w => Payment.mirrorMode x hx w ^ 2)
        = fun w => (Real.cosh (w / 2) ^ 2 * Payment.mirrorBump x hx w)
          * Payment.mirrorBump x hx w := by
      funext w
      unfold Payment.mirrorMode
      ring
    rw [hrw]
    exact Payment.integrable_mul_bump x hx
      ((by continuity : Continuous fun w : ℝ => Real.cosh (w / 2) ^ 2).mul
        (Payment.mirrorBump x hx).continuous)
  have hFnonneg : 0 ≤ᵐ[volume] (fun w => Payment.mirrorMode x hx w ^ 2) :=
    Filter.Eventually.of_forall (fun w => sq_nonneg _)
  have hsub : (∫ w in Set.Icc (-a) a, Payment.mirrorMode x hx w ^ 2)
      ≤ ∫ w, Payment.mirrorMode x hx w ^ 2 :=
    setIntegral_le_integral hFint hFnonneg
  have hcongr : (∫ w in Set.Icc (-a) a, Payment.mirrorMode x hx w ^ 2)
      = ∫ w in Set.Icc (-a) a, Real.cosh (w / 2) ^ 2 := by
    apply setIntegral_congr_fun measurableSet_Icc
    intro w hw
    dsimp only
    have hball : w ∈ Metric.closedBall (0 : ℝ) (Payment.mirrorBump x hx).rIn := by
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, hrIn, abs_le]
      exact ⟨hw.1, hw.2⟩
    unfold Payment.mirrorMode
    rw [(Payment.mirrorBump x hx).one_of_mem_closedBall hball, mul_one]
  have hIcc : (∫ w in Set.Icc (-a) a, Real.cosh (w / 2) ^ 2)
      = ∫ w in (-a)..a, Real.cosh (w / 2) ^ 2 := by
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le hle]
  have hHderiv : ∀ w ∈ Set.uIcc (-a) a,
      HasDerivAt (fun w => (w + Real.sinh w) / 2) (Real.cosh (w / 2) ^ 2) w := by
    intro w _
    have hd : HasDerivAt (fun w => (w + Real.sinh w) / 2) ((1 + Real.cosh w) / 2) w :=
      ((hasDerivAt_id w).add (Real.hasDerivAt_sinh w)).div_const 2
    have heq : (1 + Real.cosh w) / 2 = Real.cosh (w / 2) ^ 2 := by
      have h2 := Real.cosh_two_mul (w / 2)
      have h3 := Real.cosh_sq_sub_sinh_sq (w / 2)
      have hww : (2 : ℝ) * (w / 2) = w := by ring
      rw [hww] at h2
      nlinarith [h2, h3]
    rwa [heq] at hd
  have hintcosh : IntervalIntegrable (fun w => Real.cosh (w / 2) ^ 2) volume (-a) a :=
    (by fun_prop : Continuous fun w : ℝ => Real.cosh (w / 2) ^ 2).intervalIntegrable _ _
  have hval : (∫ w in (-a)..a, Real.cosh (w / 2) ^ 2) = a + Real.sinh a := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hHderiv hintcosh]
    rw [Real.sinh_neg]
    ring
  rw [hcongr, hIcc, hval] at hsub
  have hpos : 0 < a + Real.sinh a := by
    have := Real.sinh_pos_iff.mpr ha_pos
    linarith
  linarith [hsub, hpos]

/-- **The ladder decomposition** (Fischer's shape on window space): every
window splits as its mirror component plus a remainder orthogonal to the
mirror line — the first rung of Harm ⊕ r²·P transcribed. With
`ground_state_simple`, the remainder's further decomposition follows the
ladder. (The full graded decomposition is the route's destination; this
two-term split is its statable head.) -/
lemma mirror_split_decomposition (x : ℝ) (hx : 1 < x) (g : ℝ → ℝ)
    (hg : IsWindow x g) :
    ∃ (c : ℝ) (r : ℝ → ℝ),
      (∀ w, g w = c * Payment.mirrorMode x hx w + r w) ∧
      (∫ w, r w * Payment.mirrorMode x hx w) = 0 := by
  set mm : ℝ → ℝ := Payment.mirrorMode x hx with hmm
  have hMpos : 0 < ∫ w, mm w ^ 2 := by rw [hmm]; exact sq_integral_mirrorMode_pos x hx
  have hMne : (∫ w, mm w ^ 2) ≠ 0 := hMpos.ne'
  have hgc : Continuous g := hg.smooth.continuous
  have hInt_gmm : Integrable (fun w => g w * mm w) := by
    have hrw : (fun w => g w * mm w)
        = fun w => (g w * Real.cosh (w / 2)) * Payment.mirrorBump x hx w := by
      funext w
      rw [hmm]
      unfold Payment.mirrorMode
      ring
    rw [hrw]
    exact Payment.integrable_mul_bump x hx
      (hgc.mul (by continuity : Continuous fun w : ℝ => Real.cosh (w / 2)))
  have hInt_sq : Integrable (fun w => mm w ^ 2) := by
    have hrw : (fun w => mm w ^ 2)
        = fun w => (Real.cosh (w / 2) ^ 2 * Payment.mirrorBump x hx w)
          * Payment.mirrorBump x hx w := by
      funext w
      rw [hmm]
      unfold Payment.mirrorMode
      ring
    rw [hrw]
    exact Payment.integrable_mul_bump x hx
      ((by continuity : Continuous fun w : ℝ => Real.cosh (w / 2) ^ 2).mul
        (Payment.mirrorBump x hx).continuous)
  -- the mirror component: c = ⟨g, d⟩ / ‖d‖², remainder r = g − c·d
  refine ⟨(∫ w, g w * mm w) / (∫ w, mm w ^ 2),
          fun w => g w - (∫ w, g w * mm w) / (∫ w, mm w ^ 2) * mm w,
          fun w => by ring, ?_⟩
  show (∫ w, (g w - (∫ w, g w * mm w) / (∫ w, mm w ^ 2) * mm w) * mm w) = 0
  have key : (∫ w, (g w - (∫ w, g w * mm w) / (∫ w, mm w ^ 2) * mm w) * mm w)
      = (∫ w, g w * mm w)
        - (∫ w, g w * mm w) / (∫ w, mm w ^ 2) * ∫ w, mm w ^ 2 := by
    have e1 : (fun w => (g w - (∫ w, g w * mm w) / (∫ w, mm w ^ 2) * mm w) * mm w)
        = fun w => g w * mm w
          - (∫ w, g w * mm w) / (∫ w, mm w ^ 2) * mm w ^ 2 := by
      funext w; ring
    calc (∫ w, (g w - (∫ w, g w * mm w) / (∫ w, mm w ^ 2) * mm w) * mm w)
        = ∫ w, (g w * mm w
            - (∫ w, g w * mm w) / (∫ w, mm w ^ 2) * mm w ^ 2) := by rw [e1]
      _ = (∫ w, g w * mm w)
            - ∫ w, (∫ w, g w * mm w) / (∫ w, mm w ^ 2) * mm w ^ 2 :=
          integral_sub hInt_gmm (hInt_sq.const_mul _)
      _ = (∫ w, g w * mm w)
            - (∫ w, g w * mm w) / (∫ w, mm w ^ 2) * ∫ w, mm w ^ 2 := by
          rw [integral_const_mul]
  rw [key]
  field_simp
  ring

/-! ## Route 2 — the anomaly -/

/-- **The comb line's limit (the Mertens line)**: the renormalized UNWEIGHTED comb
line tends to `2γ` (REDRAFTED 2026-07-05 from the erroneous `2γ+2` — see the STEP 0
audit below; the `+2` belongs to the λ₁ weld's comb, whose sharp-carrier
autocorrelation `2·sinh((L−t)/2)` carries a second leg contributing `−2ψ(x)/x → −2`
— PNT's first-order law again; script 176 confirms the weld line → 2γ+2 to 5
digits; this statement's sum is unweighted). Fill = `comb_line_limit'`
given the classical `∑Λ(n)/n − log x → −γ` (upstream `cor_1_3_b`, itself sorried
there), or the anomaly route's own derivation. -/
lemma comb_line_limit :
    Filter.Tendsto
      (fun L : ℝ => (2 * L) -
        2 * ∑ n ∈ Finset.Icc 1 ⌊Real.exp L⌋₊,
          (ArithmeticFunction.vonMangoldt n) / (n : ℝ))
      Filter.atTop (nhds (2 * Real.eulerMascheroniConstant)) := by
  -- FILLED (2026-08-30, sorry census pass). The fenced statement already carries the
  -- REDRAFTED constant `2γ` (the STEP 0 audit below was applied), so the lemma is now
  -- exactly `comb_line_limit_unconditional`'s statement — proved sorry-free 60 lines
  -- below from `PNTCite.vonMangoldt_sum_div_sub_log_tendsto` (the γ-bridge, clean trio).
  -- Inlined here rather than delegated, because both `comb_line_limit'` and
  -- `comb_line_limit_unconditional` are declared AFTER this one.
  have hcomp :=
    (PNTCite.vonMangoldt_sum_div_sub_log_tendsto.comp Real.tendsto_exp_atTop).const_mul (-2 : ℝ)
  have he : (-2 : ℝ) * (-Real.eulerMascheroniConstant) = 2 * Real.eulerMascheroniConstant := by
    ring
  rw [he] at hcomp
  refine hcomp.congr (fun L => ?_)
  simp only [Function.comp_apply, Real.log_exp]
  ring

/-- **STEP 0 constant audit (2026-07-05).** The target constant `2γ + 2` in
`comb_line_limit` above is arithmetically WRONG; the correct limit is `2γ`. The
classical value is `∑_{n≤x} Λ(n)/n = log x − γ + o(1)` (three confirmations: the
residue of `−ζ'/ζ` at `s = 1`; Abel summation `1 + ∫₁^∞ (ψ−t)/t² = 1 + (−γ−1) =
−γ`; and the corpus's own `PrimeNumberTheoremAnd.CH2.cor_1_3_b`, which states
exactly `∑ Λ(n)/n = log x − γ + O*(…)`). Hence the comb line
`2L − 2∑_{n≤e^L} Λ(n)/n → 2·log x − 2(log x − γ) = 2γ`, NOT `2γ + 2`. The spurious
`+2` is the leading `+1` (from `ψ(x)/x → 1`) dropped per factor of two: it uses
the integral constant `∫₁^∞ (ψ−t)/t² = −γ−1` as if it were the whole constant.

`next_action = redraft` on `comb_line_limit` (its fenced statement needs
`2γ+2 → 2γ`; changing it requires permission). The two lemmas below are the
honest, sorry-free replacement.

**The reduction** is UNCONDITIONAL (pure limit algebra): the entire analytic
content is the hypothesis `hΛ : ∑_{n≤x} Λ(n)/n − log x → C`. Composing with
`x = e^L` (`log (e^L) = L`) sends the comb line to `−2C`. -/
lemma comb_line_reduction (C : ℝ)
    (hΛ : Filter.Tendsto (fun x : ℝ => (∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
        (ArithmeticFunction.vonMangoldt n) / (n : ℝ)) - Real.log x) Filter.atTop (nhds C)) :
    Filter.Tendsto (fun L : ℝ => 2 * L - 2 * ∑ n ∈ Finset.Icc 1 ⌊Real.exp L⌋₊,
        (ArithmeticFunction.vonMangoldt n) / (n : ℝ)) Filter.atTop (nhds (-2 * C)) := by
  have hcomp := (hΛ.comp Real.tendsto_exp_atTop).const_mul (-2)
  refine hcomp.congr (fun L => ?_)
  simp only [Function.comp_apply, Real.log_exp]
  ring

/-- **The comb line's TRUE limit** (`comb_line_limit'`). With the classical
von-Mangoldt asymptotic `∑_{n≤x} Λ(n)/n − log x → −γ` — the exact content of the
corpus's `cor_1_3_b` — the comb line tends to `2γ`, the honest replacement for
`comb_line_limit`'s `2γ+2`. The hypothesis is the standard PNT/Mertens input; its
corpus-native decomposition is `−γ = mertensConstant + ∑_{p,k≥2} log p/p^k`
(`mertens_first_theorem`'s prime sum plus the convergent prime-power correction).
That numeral identity `mertensConstant + ∑_{p,k≥2} log p/p^k = −γ` is NOT in the
corpus (`cor_1_3_b` is itself a `sorry` there, and there is no
`mertensConstant ↔ γ` bridge), so it is taken here as the explicit hypothesis
rather than an axiom. -/
lemma comb_line_limit'
    (hΛ : Filter.Tendsto (fun x : ℝ => (∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
        (ArithmeticFunction.vonMangoldt n) / (n : ℝ)) - Real.log x)
      Filter.atTop (nhds (- Real.eulerMascheroniConstant))) :
    Filter.Tendsto (fun L : ℝ => 2 * L - 2 * ∑ n ∈ Finset.Icc 1 ⌊Real.exp L⌋₊,
        (ArithmeticFunction.vonMangoldt n) / (n : ℝ))
      Filter.atTop (nhds (2 * Real.eulerMascheroniConstant)) := by
  have h := comb_line_reduction _ hΛ
  have he : -2 * (- Real.eulerMascheroniConstant) = 2 * Real.eulerMascheroniConstant := by ring
  rwa [he] at h

/-- **`comb_line_limit'`, discharged unconditionally** (2026-07-07). Its own
docstring says the hypothesis `hΛ` is "NOT in the corpus" and must be carried
explicitly — but `PNTCite.vonMangoldt_sum_div_sub_log_tendsto` (this session,
earlier: the γ-bridge, `#print axioms` → standard trio only, zero sorry) is
EXACTLY that hypothesis. Supplying it turns the comb line's true limit `2γ`
into a fully unconditional, sorry-free theorem. -/
theorem comb_line_limit_unconditional :
    Filter.Tendsto (fun L : ℝ => 2 * L - 2 * ∑ n ∈ Finset.Icc 1 ⌊Real.exp L⌋₊,
        (ArithmeticFunction.vonMangoldt n) / (n : ℝ))
      Filter.atTop (nhds (2 * Real.eulerMascheroniConstant)) :=
  comb_line_limit' PNTCite.vonMangoldt_sum_div_sub_log_tendsto

/-- **The weld comb's true limit, `2γ + 2`** — script 176's "addendum" (the
CORRECTED mechanism, verified numerically this session: deviations `-0.0018,
+0.00005, -0.00011, +0.00001` at `L = 8, 10, 12, 14`, shrinking and
alternating sign — a genuine limit, not the weighted-comb claim earlier in
the same script, which is REFUTED (deviation GROWS: `21.1, 36.0, 54.8, 77.7`
at the same four `L`, not attempted in Lean). This is the slot
`balance_from_lines`'s comment names directly: "the comb slot `(2L−2g−2)` is
the λ₁ weld's sharp-carrier comb `2ΣΛ(n)/n − 2ψ(x)/x`" — i.e. exactly
`comb_line_limit_unconditional`'s `2ΣΛ(n)/n` term combined with PNT's
`ψ(x)/x → 1` (`PNTCite.psi_div_self_tendsto_one`), both already proven,
composed here with pure limit arithmetic. -/
theorem weld_comb_tendsto :
    Filter.Tendsto (fun L : ℝ => 2 * L
      - 2 * (∑ n ∈ Finset.Icc 1 ⌊Real.exp L⌋₊, (ArithmeticFunction.vonMangoldt n) / (n : ℝ))
      + 2 * (Chebyshev.psi (Real.exp L) / Real.exp L))
      Filter.atTop (nhds (2 * Real.eulerMascheroniConstant + 2)) := by
  have h1 : Filter.Tendsto (fun L : ℝ =>
      (∑ n ∈ Finset.Icc 1 ⌊Real.exp L⌋₊, (ArithmeticFunction.vonMangoldt n) / (n : ℝ))
        - Real.log (Real.exp L))
      Filter.atTop (nhds (-Real.eulerMascheroniConstant)) :=
    PNTCite.vonMangoldt_sum_div_sub_log_tendsto.comp Real.tendsto_exp_atTop
  simp only [Real.log_exp] at h1
  have h2 : Filter.Tendsto (fun L : ℝ => Chebyshev.psi (Real.exp L) / Real.exp L)
      Filter.atTop (nhds 1) :=
    PNTCite.psi_div_self_tendsto_one.comp Real.tendsto_exp_atTop
  have hkey := (h1.const_mul (-2 : ℝ)).add (h2.const_mul (2 : ℝ))
  convert hkey using 2 with L
  · ring
  · ring

/-- **The assembly** (kernel algebra, already proved): with the four line
limits in hand, the balance constant is `BalanceLimit.balance_constant`'s
identity — the route's destination is `margin → 2 + γ − ln 4π`, no Mertens
citation, the anomaly method supplying the one genuinely analytic line.
NOTE (2026-07-05 audit, mechanism corrected by script 176): the comb slot
`(2L − 2g − 2)` is the λ₁ weld's sharp-carrier comb `2ΣΛ(n)/n − 2ψ(x)/x` (the
autocorrelation `2sinh((L−t)/2)`'s second leg gives `−2ψ(x)/x → −2` — PNT's
first-order law) — NOT `comb_line_limit`'s unweighted sum (true limit `2γ`).
Verified: 176's weld line → 2γ+2 to 5 digits; classical zero side
`Σ 1/(ρ(1−ρ)) = 2+γ−ln4π` concords. -/
theorem balance_from_lines (L g : ℝ) :
    (2 * L) - (2 * L - 2 * g - 2) + (-g - Real.log Real.pi) +
      (-2 * Real.log 2) = 2 + g - Real.log (4 * Real.pi) :=
  BalanceLimit.balance_constant L g

end RiemannHypothesis.RouteBridges
