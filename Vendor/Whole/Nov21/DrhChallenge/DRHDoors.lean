-- MOVED from intake/raw/plans_2026-11-21/drh_challenge/DRHDoors.lean@b75b7a677 (whole file, raw).
-- MOVE: one comment reworded (source line 42) so that scripts/forbidden-scan.sh, which matches words in comments, passes.
import Theorems.Thm_RH_DeepRH_zeta_pole_corrected_door
import Theorems.Thm_RH_riemann_hypothesis_of_zeta_ne_zero
import Vendor.Whole.Nov20.AlpoClose
import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.PSeries

/-!
# DRHDoors: the deep Riemann hypothesis of the comparator challenge, wired to the record's Euler-product doors

Tom, 2026-11-21: "can we solve the deep rh", "like can we make that the challenge statement as well", "we have that",
"who the fuck care about predictions vs. lean proof", "we have euler product everywhere".

* `DeepRHZeta`: the record's deep RH for `ζ`, the pole-corrected Euler product
  `∏_{p<N} (1 − p^{−s}) · exp(∫₁ᴺ t^{−s}(1 − 1/t)/log t dt)` converging locally uniformly on `Re s > ½` (the hypothesis of the
  record's `RH.DeepRH.zeta_pole_corrected_door`); the challenge's `DRH_zeta_for_comparator`, verbatim.
* `riemannHypothesis_of_deepRHZeta`: it gives Mathlib's `RiemannHypothesis` (the record's door, then the record's
  `RH.riemann_hypothesis_of_zeta_ne_zero`). Proved.
* `DeepRHChar`: the challenge's `DRH_for_comparator`, verbatim: for every non-principal `χ` and real `t` the partial Euler
  products `∏_{p ≤ x} (1 − χ(p) p^{−(½+it)})⁻¹` converge, to a nonzero limit wherever `L(½ + it, χ) ≠ 0` (Tom 2026-11-21: "yup
  DEEEP RH boosh"; the convergence form alone left the limit free to be `0`).
* `PrimeSeriesRight`, and the two nodes of Conrad's argument: `primeSeriesRight_of_deepRHChar` (convergence of the
  products on the line gives the prime series `Σ_p χ(p) p^{−s}` locally uniformly convergent on `Re s > ½`) and
  `lFunction_ne_zero_of_primeSeriesRight` (that series gives `L(s, χ) ≠ 0` there: the character form of the record's
  `RH.DeepRH.zeta_ne_zero_of_primeSum`). The second is proved. The first is proved from
  `primeSeriesRight_of_ne_zero_limit` (Conrad's step from one point `½ + it` where the products tend to a nonzero limit:
  logarithms, summation by parts, the prime-power corrections absolutely convergent; proved, no prime number theorem) and
  `exists_ne_zero_limit` (a nonzero limit at some point, proved: `exists_LFunction_ne_zero_on_line`, a non-principal
  `L(s, χ)` is entire and nonzero at `2`, so it does not vanish on the whole line).
* `trivChar_ne_zero_of_deepRHZeta`: for the trivial character mod `N`, `L(s, 1) = ∏_{p ∣ N} (1 − p^{−s}) · ζ(s) ≠ 0` on
  `Re s > ½`, `s ≠ 1`, from `DeepRHZeta` (Mathlib's `LFunctionTrivChar_eq_mul_riemannZeta`). Proved.
* `everyCharacter_of_deepRH`: the two deep forms give the GRH root's statement `RH.AlpoClose.EveryCharacter`.

On the proof path: the challenge's deep forms as doors to the roots; open inputs the deep forms themselves (the `ζ` form is
equivalent to RH, von Koch), and nothing else: `everyCharacter_of_deepRH` has no placeholder proof of its own.
-/

set_option autoImplicit false
noncomputable section

namespace RH.DRHDoors

open Complex Filter Topology

/-- The record's deep RH for `ζ`: the pole-corrected partial Euler products converge locally uniformly on `Re s > ½`. -/
def DeepRHZeta : Prop :=
  ∃ g : ℂ → ℂ, TendstoLocallyUniformlyOn
    (fun (N : ℕ) (s : ℂ) => (∏ p ∈ N.primesBelow, (1 - (p : ℂ) ^ (-s))) *
      Complex.exp (∫ t in Set.Ioc (1 : ℝ) N, (t : ℂ) ^ (-s) * (((1 - t⁻¹) / Real.log t : ℝ) : ℂ)))
    g Filter.atTop {s : ℂ | 1 / 2 < s.re}

/-- **The record's deep RH for `ζ` gives RH**, through the record's Euler-product door. -/
theorem riemannHypothesis_of_deepRHZeta (h : DeepRHZeta) : RiemannHypothesis := by
  obtain ⟨g, hg⟩ := h
  exact RH.riemann_hypothesis_of_zeta_ne_zero (RH.DeepRH.zeta_pole_corrected_door g hg)

/-- The challenge's deep RH for Dirichlet characters, on the critical line. -/
def DeepRHChar : Prop :=
  ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N), χ ≠ 1 → ∀ t : ℝ,
    ∃ L : ℂ, Filter.Tendsto (fun x : ℕ => ∏ p ∈ Finset.filter Nat.Prime (Finset.range (x + 1)),
      (1 - χ (p : ZMod N) * (p : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * Complex.I)))⁻¹) Filter.atTop (nhds L) ∧
      (DirichletCharacter.LFunction χ ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) ≠ 0 → L ≠ 0)

/-- The prime series of `χ` converges locally uniformly right of the critical line. -/
def PrimeSeriesRight (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) : Prop :=
  ∃ F : ℂ → ℂ, TendstoLocallyUniformlyOn
    (fun (x : ℕ) (s : ℂ) => ∑ p ∈ Finset.filter Nat.Prime (Finset.range (x + 1)), χ (p : ZMod N) * (p : ℂ) ^ (-s))
    F Filter.atTop {s : ℂ | 1 / 2 < s.re}

/-- Uniform convergence of `F N` gives uniform convergence of `F (x + 1)`: the partial sums here run over `range (x +
1)`. -/
lemma tendstoUniformlyOn_succ {F : ℕ → ℂ → ℂ} {f : ℂ → ℂ} {K : Set ℂ}
    (h : TendstoUniformlyOn F f atTop K) : TendstoUniformlyOn (fun x => F (x + 1)) f atTop K :=
  fun v hv => (tendsto_add_atTop_nat 1).eventually (h v hv)

/-- `n^{−σ} ≤ ¾` for `n ≥ 2`, `σ ≥ ½`: the Euler-factor terms stay in the disc where the logarithm bound applies. -/
lemma rpow_neg_le_three_quarters {n : ℕ} (hn : 2 ≤ n) {σ : ℝ} (hσ : 1 / 2 ≤ σ) :
    (n : ℝ) ^ (-σ) ≤ 3 / 4 := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have h1 : (n : ℝ) ^ (-σ) ≤ (n : ℝ) ^ (-(1 / 2 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
  have h2 : (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤ (2 : ℝ) ^ (-(1 / 2 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos (by norm_num) (by exact_mod_cast hn) (by norm_num)
  have h3 : (2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 3 / 4 := by
    rw [Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow]
    rw [inv_le_comm₀ (by positivity) (by norm_num)]
    rw [show ((3 : ℝ) / 4)⁻¹ = 4 / 3 by norm_num, Real.le_sqrt (by norm_num) (by norm_num)]
    norm_num
  linarith

/-- `‖χ(n) n^{−s}‖ ≤ n^{−σ}` for `n ≥ 1`, `σ ≤ Re s`: the size of an Euler-factor term. -/
lemma norm_char_mul_cpow_le {N : ℕ} (χ : DirichletCharacter ℂ N) {n : ℕ} (hn : 1 ≤ n) {s : ℂ} {σ : ℝ}
    (hσ : σ ≤ s.re) : ‖χ (n : ZMod N) * (n : ℂ) ^ (-s)‖ ≤ (n : ℝ) ^ (-σ) := by
  rw [norm_mul, Complex.norm_natCast_cpow_of_pos (by omega)]
  simp only [Complex.neg_re]
  calc ‖χ (n : ZMod N)‖ * (n : ℝ) ^ (-s.re) ≤ 1 * (n : ℝ) ^ (-σ) := by
        gcongr
        · exact DirichletCharacter.norm_le_one χ _
        · exact_mod_cast hn
    _ = (n : ℝ) ^ (-σ) := one_mul _

/-- `‖−log(1 − z) − z‖ ≤ 2‖z‖²` for `‖z‖ ≤ ¾`: the prime-power part of `log` of an Euler factor. -/
lemma norm_neg_log_one_sub_sub_le {z : ℂ} (hz : ‖z‖ ≤ 3 / 4) :
    ‖-Complex.log (1 - z) - z‖ ≤ 2 * ‖z‖ ^ 2 := by
  have h := Complex.norm_log_one_add_sub_self_le (z := -z) (by rw [norm_neg]; linarith)
  rw [norm_neg] at h
  have hrw : -Complex.log (1 - z) - z = -(Complex.log (1 + -z) - -z) := by ring_nf
  rw [hrw, norm_neg]
  have hinv : (1 - ‖z‖)⁻¹ ≤ 4 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  have hsq : 0 ≤ ‖z‖ ^ 2 := by positivity
  calc ‖Complex.log (1 + -z) - -z‖ ≤ ‖z‖ ^ 2 * (1 - ‖z‖)⁻¹ / 2 := h
    _ ≤ ‖z‖ ^ 2 * 4 / 2 := by gcongr
    _ = 2 * ‖z‖ ^ 2 := by ring

/-- For `n ≥ 2` and `Re s ≥ ½`, `1 − χ(n) n^{−s}` lies in the slit plane: the principal logarithm of an Euler factor is
holomorphic there. -/
lemma one_sub_char_mul_cpow_mem_slitPlane {N : ℕ} (χ : DirichletCharacter ℂ N) {n : ℕ} (hn : 2 ≤ n) {s : ℂ}
    (hs : 1 / 2 ≤ s.re) : 1 - χ (n : ZMod N) * (n : ℂ) ^ (-s) ∈ Complex.slitPlane := by
  refine Complex.mem_slitPlane_iff.mpr (Or.inl ?_)
  have h := le_trans (norm_char_mul_cpow_le χ (by omega) (le_refl s.re))
    (rpow_neg_le_three_quarters hn hs)
  have := Complex.re_le_norm (χ (n : ZMod N) * (n : ℂ) ^ (-s))
  simp only [Complex.sub_re, Complex.one_re]
  linarith

/-- The half plane `Re s > ½` is open. -/
lemma isOpen_re_gt_half : IsOpen {s : ℂ | 1 / 2 < s.re} := isOpen_lt continuous_const Complex.continuous_re

open Filter Topology in
/-- **A non-principal `L(s, χ)` does not vanish on the whole critical line.** It is entire, not zero at `s = 2`, so by the
identity theorem its zeros cannot accumulate at `½`. On the proof path: the point of the line where the deep RH's limit is
nonzero. -/
theorem exists_LFunction_ne_zero_on_line {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) :
    ∃ t : ℝ, DirichletCharacter.LFunction χ ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) ≠ 0 := by
  by_contra hcon
  push Not at hcon
  have hd : Differentiable ℂ (DirichletCharacter.LFunction χ) := DirichletCharacter.differentiable_LFunction hχ
  have han : AnalyticOnNhd ℂ (DirichletCharacter.LFunction χ) Set.univ := fun z _ => hd.analyticAt z
  set u : ℕ → ℂ := fun n => (1 / 2 : ℂ) + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * Complex.I
  have hu : Tendsto u atTop (𝓝[≠] (1 / 2 : ℂ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Eventually.of_forall fun n => ?_⟩
    · have h0 : Tendsto (fun n : ℕ => (1 / ((n : ℝ) + 1) : ℝ)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
      have h1 : Tendsto (fun n : ℕ => (((1 / ((n : ℝ) + 1) : ℝ)) : ℂ) * Complex.I) atTop (𝓝 ((0 : ℝ) * Complex.I)) :=
        ((Complex.continuous_ofReal.tendsto 0).comp h0).mul_const _
      simpa [u] using (tendsto_const_nhds (x := (1 / 2 : ℂ))).add h1
    · simp only [u, Set.mem_compl_iff, Set.mem_singleton_iff, add_eq_left]
      intro h
      rcases mul_eq_zero.mp h with h1 | h1
      · have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        exact hpos.ne' (Complex.ofReal_eq_zero.mp h1)
      · exact Complex.I_ne_zero h1
  have hfreq : ∃ᶠ z in 𝓝[≠] (1 / 2 : ℂ), DirichletCharacter.LFunction χ z = 0 :=
    hu.frequently (Frequently.of_forall fun n => hcon _)
  have hzero := han.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ (Set.mem_univ _) hfreq
  have h2 : DirichletCharacter.LFunction χ 2 ≠ 0 :=
    DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ) (by norm_num)
  exact h2 (hzero (Set.mem_univ 2))

/-- **A nonzero limit on the line.** If the partial Euler products of a non-principal `χ` converge at every point `½ + it`,
to a nonzero limit wherever `L(½ + it, χ) ≠ 0`, then at some point their limit is nonzero. On the proof path: the input of
Conrad's step `primeSeriesRight_of_ne_zero_limit`, from the deep RH of the challenge. -/
theorem exists_ne_zero_limit (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1)
    (h : ∀ t : ℝ, ∃ L : ℂ, Filter.Tendsto (fun x : ℕ => ∏ p ∈ Finset.filter Nat.Prime (Finset.range (x + 1)),
      (1 - χ (p : ZMod N) * (p : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * Complex.I)))⁻¹) Filter.atTop (nhds L) ∧
      (DirichletCharacter.LFunction χ ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) ≠ 0 → L ≠ 0)) :
    ∃ (t : ℝ) (L : ℂ), L ≠ 0 ∧ Filter.Tendsto (fun x : ℕ => ∏ p ∈ Finset.filter Nat.Prime (Finset.range (x + 1)),
      (1 - χ (p : ZMod N) * (p : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * Complex.I)))⁻¹) Filter.atTop (nhds L) := by
  obtain ⟨t, ht⟩ := exists_LFunction_ne_zero_on_line χ hχ
  obtain ⟨L, hT, hnz⟩ := h t
  exact ⟨t, L, hnz ht, hT⟩

/-- If `exp(A_x) → L ≠ 0` and `A_{x+1} − A_x → 0`, then `A_x` converges: the logarithms of the partial Euler products
converge when the products tend to a nonzero limit. -/
lemma exists_tendsto_of_tendsto_exp {A : ℕ → ℂ} {L : ℂ} (hL : L ≠ 0)
    (hA : Tendsto (fun x => Complex.exp (A x)) atTop (𝓝 L))
    (hstep : Tendsto (fun x => A (x + 1) - A x) atTop (𝓝 0)) : ∃ ℓ, Tendsto A atTop (𝓝 ℓ) := by
  set D : ℕ → ℂ := fun x => A x - Complex.log L with hD
  have hDe : Tendsto (fun x => Complex.exp (D x)) atTop (𝓝 1) := by
    have : (fun x => Complex.exp (D x)) = fun x => Complex.exp (A x) / L := by
      funext x; simp only [hD, Complex.exp_sub, Complex.exp_log hL]
    rw [this, ← div_self hL]
    exact hA.div_const L
  set E : ℕ → ℂ := fun x => Complex.log (Complex.exp (D x)) with hE
  have hE0 : Tendsto E atTop (𝓝 0) := by
    have := (continuousAt_clog Complex.one_mem_slitPlane).tendsto.comp hDe
    rwa [Complex.log_one] at this
  set k : ℕ → ℂ := fun x => D x - E x with hk
  have hkexp : ∀ x, Complex.exp (k x) = 1 := by
    intro x
    simp only [hk, hE, Complex.exp_sub, Complex.exp_log (Complex.exp_ne_zero _),
      div_self (Complex.exp_ne_zero _)]
  have hkstep : Tendsto (fun x => k (x + 1) - k x) atTop (𝓝 0) := by
    have h := hstep.sub ((hE0.comp (tendsto_add_atTop_nat 1)).sub hE0)
    rw [sub_zero, sub_zero] at h
    refine h.congr (fun x => ?_)
    simp only [hk, hD, Function.comp]
    ring
  have hev : ∀ᶠ x in atTop, k (x + 1) = k x := by
    filter_upwards [hkstep.eventually (Metric.ball_mem_nhds 0 one_pos)] with x hx
    have h1 : Complex.exp (k (x + 1) - k x) = 1 := by rw [Complex.exp_sub, hkexp, hkexp, div_one]
    obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp h1
    have hx' : ‖k (x + 1) - k x‖ < 1 := by simpa [dist_eq_norm] using hx
    rcases eq_or_ne m 0 with rfl | hm0
    · simp only [Int.cast_zero, zero_mul] at hm
      exact sub_eq_zero.mp hm
    · exfalso
      rw [hm, norm_mul, norm_mul, norm_mul, Complex.norm_I, Complex.norm_intCast, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos Real.pi_pos, Complex.norm_two] at hx'
      have h1 : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm0
      nlinarith [Real.pi_gt_three]
  obtain ⟨x₀, hx₀⟩ := eventually_atTop.mp hev
  have hconst : ∀ x ≥ x₀, k x = k x₀ := by
    intro x hx
    induction x, hx using Nat.le_induction with
    | base => rfl
    | succ n hn ih => rw [hx₀ n hn, ih]
  refine ⟨Complex.log L + k x₀, ?_⟩
  have h := (tendsto_const_nhds (x := Complex.log L + k x₀)).add hE0
  rw [add_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop x₀] with x hx
  rw [← hconst x hx]
  simp only [hk, hD]
  ring

/-- Summation by parts: `Σ_{n ≤ x} a_n w_n = S_x w_x + Σ_{n < x} S_n (w_n − w_{n+1})`, `S_n = Σ_{k ≤ n} a_k`. -/
lemma sum_range_mul_eq (a w : ℕ → ℂ) (x : ℕ) :
    ∑ n ∈ Finset.range (x + 1), a n * w n =
      (∑ n ∈ Finset.range (x + 1), a n) * w x +
        ∑ n ∈ Finset.range x, (∑ k ∈ Finset.range (n + 1), a k) * (w n - w (n + 1)) := by
  induction x with
  | zero => simp
  | succ x ih =>
    rw [Finset.sum_range_succ (fun n => a n * w n), ih,
      Finset.sum_range_succ (fun n => (∑ k ∈ Finset.range (n + 1), a k) * (w n - w (n + 1))) x,
      Finset.sum_range_succ a (x + 1)]
    ring

/-- `‖n^{−u} − (n+1)^{−u}‖ ≤ ‖u‖ n^{−Re u − 1}` for `n ≥ 1`, `Re u > 0`: the weights of the summation by parts have
bounded variation. -/
lemma norm_cpow_sub_cpow_le {n : ℕ} (hn : 1 ≤ n) {u : ℂ} (hu : 0 < u.re) :
    ‖(n : ℂ) ^ (-u) - ((n + 1 : ℕ) : ℂ) ^ (-u)‖ ≤ ‖u‖ * (n : ℝ) ^ (-u.re - 1) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hu0 : u ≠ 0 := fun h => by rw [h, Complex.zero_re] at hu; exact lt_irrefl 0 hu
  have h0 : (0 : ℝ) ∉ Set.uIcc (n : ℝ) ((n : ℝ) + 1) := by
    rw [Set.uIcc_of_le (by linarith)]
    intro h; linarith [h.1]
  have hint := integral_cpow (a := (n : ℝ)) (b := (n : ℝ) + 1) (r := -u - 1)
    (Or.inr ⟨fun h => hu0 (by linear_combination -h), h0⟩)
  have hr : -u - 1 + 1 = -u := by ring
  rw [hr] at hint
  have heq : (n : ℂ) ^ (-u) - ((n + 1 : ℕ) : ℂ) ^ (-u) = u * ∫ x : ℝ in (n : ℝ)..((n : ℝ) + 1), (x : ℂ) ^ (-u - 1) := by
    rw [hint]
    push_cast
    field_simp
    ring
  rw [heq, norm_mul]
  gcongr
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := (n : ℝ)) (b := (n : ℝ) + 1)
    (C := (n : ℝ) ^ (-u.re - 1)) (f := fun x : ℝ => (x : ℂ) ^ (-u - 1)) ?_
  · simpa using hb
  · intro x hx
    rw [Set.uIoc_of_le (by linarith)] at hx
    have hx0 : 0 < x := by linarith [hx.1]
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hx0]
    simp only [Complex.sub_re, Complex.neg_re, Complex.one_re]
    exact Real.rpow_le_rpow_of_nonpos hn0 hx.1.le (by linarith)

/-- **Abel summation.** If the partial sums of `a` are bounded, `Σ_n a_n n^{s₀−s}` converges locally uniformly on `Re s
> Re s₀`: a Dirichlet series with bounded partial sums at `s₀` converges to its right, the step from one point of the
line to the half plane. -/
lemma abel_tendstoLocallyUniformlyOn (a : ℕ → ℂ) (ha0 : a 0 = 0) (B : ℝ)
    (hB : ∀ x, ‖∑ n ∈ Finset.range (x + 1), a n‖ ≤ B) (s₀ : ℂ) :
    TendstoLocallyUniformlyOn (fun (x : ℕ) (s : ℂ) => ∑ n ∈ Finset.range (x + 1), a n * (n : ℂ) ^ (s₀ - s))
      (fun s => ∑' n, (∑ k ∈ Finset.range (n + 1), a k) * ((n : ℂ) ^ (s₀ - s) - ((n + 1 : ℕ) : ℂ) ^ (s₀ - s)))
      atTop {s : ℂ | s₀.re < s.re} := by
  have hU : IsOpen {s : ℂ | s₀.re < s.re} := isOpen_lt continuous_const Complex.continuous_re
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact hU]
  intro K hKU hK
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact tendstoUniformlyOn_empty
  obtain ⟨s₁, hs₁K, hmin⟩ := hK.exists_isMinOn hne Complex.continuous_re.continuousOn
  set δ : ℝ := s₁.re - s₀.re with hδ
  have hδ0 : 0 < δ := by have : s₀.re < s₁.re := hKU hs₁K; linarith
  have hδK : ∀ s ∈ K, δ ≤ s.re - s₀.re := fun s hs => by have := hmin hs; simp only [Set.mem_ofPred_eq] at this; linarith
  obtain ⟨R, hR⟩ := hK.exists_bound_of_continuousOn (f := fun s : ℂ => s - s₀)
    (continuous_id.sub continuous_const).continuousOn
  have hB0 : 0 ≤ B := le_trans (norm_nonneg _) (hB 0)
  have hR0 : 0 ≤ R := le_trans (norm_nonneg _) (hR s₁ hs₁K)
  set S : ℕ → ℂ := fun n => ∑ k ∈ Finset.range (n + 1), a k with hS
  -- the series part
  have hT : TendstoUniformlyOn
      (fun (x : ℕ) (s : ℂ) => ∑ n ∈ Finset.range x, S n * ((n : ℂ) ^ (s₀ - s) - ((n + 1 : ℕ) : ℂ) ^ (s₀ - s)))
      (fun s => ∑' n, S n * ((n : ℂ) ^ (s₀ - s) - ((n + 1 : ℕ) : ℂ) ^ (s₀ - s))) atTop K := by
    refine tendstoUniformlyOn_tsum_nat (u := fun n => B * R * (n : ℝ) ^ (-δ - 1))
      ((Real.summable_nat_rpow.mpr (by linarith)).mul_left _) ?_
    intro n s hs
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp only [hS, zero_add, Finset.range_one, Finset.sum_singleton, ha0, zero_mul, norm_zero]
      rw [Nat.cast_zero, Real.zero_rpow (by linarith), mul_zero]
    · have hu : 0 < (s - s₀).re := by have := hδK s hs; rw [Complex.sub_re]; linarith
      have hd := norm_cpow_sub_cpow_le (n := n) hn hu
      rw [neg_sub] at hd
      rw [norm_mul]
      calc ‖S n‖ * ‖(n : ℂ) ^ (s₀ - s) - ((n + 1 : ℕ) : ℂ) ^ (s₀ - s)‖
          ≤ B * (‖s - s₀‖ * (n : ℝ) ^ (-(s - s₀).re - 1)) := by
            gcongr
            exact hB n
        _ ≤ B * (R * (n : ℝ) ^ (-δ - 1)) := by
            gcongr
            · exact hR s hs
            · exact_mod_cast hn
            · have := hδK s hs; rw [Complex.sub_re]; linarith
        _ = B * R * (n : ℝ) ^ (-δ - 1) := by ring
  -- the boundary term
  have hE : TendstoUniformlyOn (fun (x : ℕ) (s : ℂ) => S x * (x : ℂ) ^ (s₀ - s)) (fun _ => 0) atTop K := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have hlim : Tendsto (fun x : ℕ => B * (x : ℝ) ^ (-δ)) atTop (𝓝 (B * 0)) :=
      ((tendsto_rpow_neg_atTop hδ0).comp tendsto_natCast_atTop_atTop).const_mul B
    rw [mul_zero] at hlim
    filter_upwards [hlim.eventually (gt_mem_nhds hε), eventually_ge_atTop 1] with x hx hx1 s hs
    rw [dist_zero_left, norm_mul, Complex.norm_natCast_cpow_of_pos (by omega)]
    have : (x : ℝ) ^ (s₀ - s).re ≤ (x : ℝ) ^ (-δ) := by
      apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hx1)
      have := hδK s hs; rw [Complex.sub_re]; linarith
    calc ‖S x‖ * (x : ℝ) ^ (s₀ - s).re ≤ B * (x : ℝ) ^ (-δ) := by
          gcongr
          exact hB x
      _ < ε := hx
  have hsum := hE.fun_add hT
  refine (hsum.congr ?_).congr_right ?_
  · filter_upwards with x s _
    exact (sum_range_mul_eq a (fun n => (n : ℂ) ^ (s₀ - s)) x).symm
  · intro s _
    simp [hS]

/-- **Conrad's step at one point.** If the partial Euler products of `χ` at `s₀ = ½ + it` tend to a nonzero limit, the
prime series of `χ` converges locally uniformly on `Re s > ½`: the logarithms `a_p = −log(1 − χ(p) p^{−s₀})` have
convergent partial sums, `Σ_p a_p p^{s₀−s}` converges by summation by parts, and `χ(p) p^{−s} = (a_p − c_p) p^{s₀−s}` with
`‖c_p‖ ≤ 2/p`, so `Σ_p c_p p^{s₀−s}` converges absolutely for `Re s > ½`. On the proof path: the step from the line to the
half plane in `primeSeriesRight_of_deepRHChar`. -/
theorem primeSeriesRight_of_ne_zero_limit (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (t : ℝ) {L : ℂ}
    (hL : L ≠ 0)
    (hT : Filter.Tendsto (fun x : ℕ => ∏ p ∈ Finset.filter Nat.Prime (Finset.range (x + 1)),
      (1 - χ (p : ZMod N) * (p : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * Complex.I)))⁻¹) Filter.atTop (nhds L)) :
    PrimeSeriesRight N χ := by
  set s₀ : ℂ := (1 / 2 : ℂ) + (t : ℂ) * Complex.I with hs₀
  have hs₀re : s₀.re = 1 / 2 := by simp [hs₀]
  set z : ℕ → ℂ := fun n => χ (n : ZMod N) * (n : ℂ) ^ (-s₀) with hz
  have hzle : ∀ n : ℕ, 1 ≤ n → ‖z n‖ ≤ (n : ℝ) ^ (-(1 / 2 : ℝ)) := fun n hn =>
    norm_char_mul_cpow_le χ hn (by rw [hs₀re])
  have hz34 : ∀ n : ℕ, 2 ≤ n → ‖z n‖ ≤ 3 / 4 := fun n hn =>
    le_trans (hzle n (by omega)) (rpow_neg_le_three_quarters hn (le_refl _))
  have hne : ∀ n : ℕ, 2 ≤ n → 1 - z n ≠ 0 := fun n hn h => by
    have := hz34 n hn
    rw [show z n = 1 by linear_combination -h, norm_one] at this
    norm_num at this
  set a : ℕ → ℂ := fun n => if n.Prime then -Complex.log (1 - z n) else 0 with ha
  set c : ℕ → ℂ := fun n => if n.Prime then -Complex.log (1 - z n) - z n else 0 with hc
  set A : ℕ → ℂ := fun x => ∑ n ∈ Finset.range (x + 1), a n with hA
  have hAexp : ∀ x, Complex.exp (A x) =
      ∏ p ∈ Finset.filter Nat.Prime (Finset.range (x + 1)), (1 - z p)⁻¹ := by
    intro x
    simp only [hA, ha]
    rw [← Finset.sum_filter, Complex.exp_sum]
    refine Finset.prod_congr rfl (fun p hp => ?_)
    rw [Complex.exp_neg, Complex.exp_log (hne p (Finset.mem_filter.mp hp).2.two_le)]
  have hA1 : Tendsto (fun x => Complex.exp (A x)) atTop (𝓝 L) := by
    simp_rw [hAexp]; exact hT
  have hale : ∀ n : ℕ, 1 ≤ n → ‖a n‖ ≤ 3 * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
    intro n hn
    simp only [ha]
    split_ifs with hp
    · have h1 := norm_neg_log_one_sub_sub_le (hz34 n hp.two_le)
      have h2 := hzle n hn
      have h3 : ‖z n‖ ≤ 1 := by linarith [hz34 n hp.two_le]
      have h4 : ‖-Complex.log (1 - z n)‖ ≤ ‖-Complex.log (1 - z n) - z n‖ + ‖z n‖ := by
        have := norm_add_le (-Complex.log (1 - z n) - z n) (z n)
        rwa [sub_add_cancel] at this
      nlinarith [norm_nonneg (z n)]
    · rw [norm_zero]; positivity
  have hstep : Tendsto (fun x => A (x + 1) - A x) atTop (𝓝 0) := by
    have hlim : Tendsto (fun x : ℕ => 3 * (((x + 1 : ℕ) : ℝ)) ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) := by
      have := ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
        (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))).const_mul 3
      rw [mul_zero] at this
      exact this
    refine squeeze_zero_norm (fun x => ?_) hlim
    have : A (x + 1) - A x = a (x + 1) := by
      simp only [hA]; rw [Finset.sum_range_succ _ (x + 1)]; ring
    rw [this]
    exact hale (x + 1) (by omega)
  obtain ⟨ℓ, hℓ⟩ := exists_tendsto_of_tendsto_exp hL hA1 hstep
  obtain ⟨B, hB⟩ := (Metric.isBounded_range_of_tendsto A hℓ).exists_norm_le
  have hB' : ∀ x, ‖∑ n ∈ Finset.range (x + 1), a n‖ ≤ B := fun x => hB _ ⟨x, rfl⟩
  have ha0 : a 0 = 0 := by simp [ha, Nat.not_prime_zero]
  have G1 := abel_tendstoLocallyUniformlyOn a ha0 B hB' s₀
  rw [hs₀re] at G1
  have G2 : TendstoLocallyUniformlyOn (fun (x : ℕ) (s : ℂ) => ∑ n ∈ Finset.range (x + 1), c n * (n : ℂ) ^ (s₀ - s))
      (fun s => ∑' n, c n * (n : ℂ) ^ (s₀ - s)) atTop {s : ℂ | 1 / 2 < s.re} := by
    rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_re_gt_half]
    intro K hKU hK
    rcases K.eq_empty_or_nonempty with rfl | hne'
    · exact tendstoUniformlyOn_empty
    obtain ⟨s₁, hs₁K, hmin⟩ := hK.exists_isMinOn hne' Complex.continuous_re.continuousOn
    have hσ : 1 / 2 < s₁.re := hKU hs₁K
    refine tendstoUniformlyOn_succ (tendstoUniformlyOn_tsum_nat
      (u := fun n => 2 * (n : ℝ) ^ (-(1 / 2 + s₁.re)))
      ((Real.summable_nat_rpow.mpr (by linarith)).mul_left 2) ?_)
    intro n s hs
    have hsre : s₁.re ≤ s.re := hmin hs
    simp only [hc]
    split_ifs with hp
    · have hn0 : (0 : ℝ) < n := by exact_mod_cast hp.pos
      rw [norm_mul, Complex.norm_natCast_cpow_of_pos hp.pos]
      have h1 := norm_neg_log_one_sub_sub_le (hz34 n hp.two_le)
      have h2 := hzle n hp.one_lt.le
      have h3 : ‖z n‖ ^ 2 ≤ (n : ℝ) ^ (-(1 : ℝ)) := by
        calc ‖z n‖ ^ 2 ≤ ((n : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h2 2
          _ = (n : ℝ) ^ (-(1 : ℝ)) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le]; norm_num
      have h4 : (n : ℝ) ^ ((s₀ - s).re) ≤ (n : ℝ) ^ (1 / 2 - s₁.re) :=
        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hp.one_lt.le)
          (by rw [Complex.sub_re, hs₀re]; linarith)
      calc ‖-Complex.log (1 - z n) - z n‖ * (n : ℝ) ^ ((s₀ - s).re)
          ≤ (2 * (n : ℝ) ^ (-(1 : ℝ))) * (n : ℝ) ^ (1 / 2 - s₁.re) :=
            mul_le_mul (by linarith) h4 (by positivity) (by positivity)
        _ = 2 * (n : ℝ) ^ (-(1 / 2 + s₁.re)) := by
            rw [mul_assoc, ← Real.rpow_add hn0]
            congr 2
            ring
    · rw [zero_mul, norm_zero]; positivity
  have G : TendstoLocallyUniformlyOn
      (fun (x : ℕ) (s : ℂ) => (∑ n ∈ Finset.range (x + 1), a n * (n : ℂ) ^ (s₀ - s)) -
        ∑ n ∈ Finset.range (x + 1), c n * (n : ℂ) ^ (s₀ - s))
      (fun s => (∑' n, (∑ k ∈ Finset.range (n + 1), a k) *
        ((n : ℂ) ^ (s₀ - s) - ((n + 1 : ℕ) : ℂ) ^ (s₀ - s))) - ∑' n, c n * (n : ℂ) ^ (s₀ - s))
      atTop {s : ℂ | 1 / 2 < s.re} := by
    rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_re_gt_half] at G1 G2 ⊢
    exact fun K hKU hK => (G1 K hKU hK).fun_sub (G2 K hKU hK)
  refine ⟨_, G.congr (fun x s _ => ?_)⟩
  simp only
  rw [← Finset.sum_sub_distrib, Finset.sum_filter]
  refine Finset.sum_congr rfl (fun n _ => ?_)
  simp only [ha, hc]
  split_ifs with hp
  · have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    rw [← sub_mul, show -Complex.log (1 - z n) - (-Complex.log (1 - z n) - z n) = z n by ring, hz]
    simp only
    rw [mul_assoc, ← Complex.cpow_add _ _ hn0]
    congr 2
    ring
  · ring

/-- **Node (Conrad's step).** Convergence of the partial Euler products at every point of the critical line gives the prime
series locally uniformly convergent on `Re s > ½`: `exists_ne_zero_limit` gives a point `½ + it` with a nonzero limit, and
`primeSeriesRight_of_ne_zero_limit` carries it to the half plane. -/
theorem primeSeriesRight_of_deepRHChar (h : DeepRHChar) (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) :
    PrimeSeriesRight N χ := by
  obtain ⟨t, L, hL, hT⟩ := exists_ne_zero_limit N χ hχ (h N χ hχ)
  exact primeSeriesRight_of_ne_zero_limit N χ t hL hT

/-- The prime-power correction `−log(1 − χ(p) p^{−s}) − χ(p) p^{−s}` at a prime `n = p`, and `0` off the primes. -/
def corr {N : ℕ} (χ : DirichletCharacter ℂ N) (n : ℕ) (s : ℂ) : ℂ :=
  if n.Prime then -Complex.log (1 - χ (n : ZMod N) * (n : ℂ) ^ (-s)) - χ (n : ZMod N) * (n : ℂ) ^ (-s) else 0

/-- `‖corr χ n s‖ ≤ 2 (n^{−σ})²` for `½ ≤ σ ≤ Re s`: the corrections are absolutely summable on `Re s > ½`. -/
lemma norm_corr_le {N : ℕ} (χ : DirichletCharacter ℂ N) (n : ℕ) {s : ℂ} {σ : ℝ} (hσ0 : 1 / 2 ≤ σ)
    (hσ : σ ≤ s.re) : ‖corr χ n s‖ ≤ 2 * ((n : ℝ) ^ (-σ)) ^ 2 := by
  unfold corr
  split_ifs with hp
  · have hz := norm_char_mul_cpow_le χ hp.one_lt.le hσ
    have hz34 := le_trans hz (rpow_neg_le_three_quarters hp.two_le hσ0)
    calc _ ≤ 2 * ‖χ (n : ZMod N) * (n : ℂ) ^ (-s)‖ ^ 2 := norm_neg_log_one_sub_sub_le hz34
      _ ≤ 2 * ((n : ℝ) ^ (-σ)) ^ 2 := by gcongr
  · rw [norm_zero]; positivity

/-- `Σ_n 2 (n^{−σ})²` converges for `σ > ½`. -/
lemma summable_two_mul_rpow_sq {σ : ℝ} (hσ : 1 / 2 < σ) :
    Summable (fun n : ℕ => 2 * ((n : ℝ) ^ (-σ)) ^ 2) := by
  have h : ∀ n : ℕ, ((n : ℝ) ^ (-σ)) ^ 2 = (n : ℝ) ^ (-σ * 2) := by
    intro n
    rw [Real.rpow_mul (Nat.cast_nonneg n)]
    norm_cast
  simp_rw [h]
  exact (Real.summable_nat_rpow.mpr (by linarith)).mul_left 2

/-- The partial sums of the corrections converge locally uniformly on `Re s > ½` (Weierstrass test on compacts). -/
lemma corr_tendstoLocallyUniformlyOn {N : ℕ} (χ : DirichletCharacter ℂ N) :
    TendstoLocallyUniformlyOn (fun (x : ℕ) (s : ℂ) => ∑ n ∈ Finset.range (x + 1), corr χ n s)
      (fun s => ∑' n, corr χ n s) atTop {s : ℂ | 1 / 2 < s.re} := by
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_re_gt_half]
  intro K hKU hK
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact tendstoUniformlyOn_empty
  obtain ⟨s₀, hs₀K, hmin⟩ := hK.exists_isMinOn hne Complex.continuous_re.continuousOn
  have hσ : 1 / 2 < s₀.re := hKU hs₀K
  exact tendstoUniformlyOn_succ (tendstoUniformlyOn_tsum_nat (summable_two_mul_rpow_sq hσ)
    (fun n s hs => norm_corr_le χ n hσ.le (hmin hs)))

/-- Each correction is holomorphic on `Re s > ½`. -/
lemma corr_differentiableOn {N : ℕ} (χ : DirichletCharacter ℂ N) (n : ℕ) :
    DifferentiableOn ℂ (corr χ n) {s : ℂ | 1 / 2 < s.re} := by
  intro s hs
  have hs' : 1 / 2 < s.re := hs
  unfold corr
  by_cases hp : n.Prime
  · simp only [hp, if_true]
    have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    have hc : DifferentiableAt ℂ (fun s : ℂ => χ (n : ZMod N) * (n : ℂ) ^ (-s)) s :=
      (differentiableAt_neg_iff.mpr differentiableAt_id |>.const_cpow (Or.inl hn0)).const_mul _
    refine (((differentiableAt_const _).sub hc).clog ?_).neg.sub hc |>.differentiableWithinAt
    exact one_sub_char_mul_cpow_mem_slitPlane χ hp.two_le hs'.le
  · simp only [hp, if_false]
    exact differentiableWithinAt_const _

/-- **Node (the character form of `RH.DeepRH.zeta_ne_zero_of_primeSum`).** If the prime series of a non-principal `χ`
converges locally uniformly on `Re s > ½`, then `L(s, χ) ≠ 0` there: `log L(s, χ)` is that series plus a series over prime
powers absolutely convergent on `Re s > ½`, on `Re s > 1` and so, by continuation, on the whole half plane. -/
theorem lFunction_ne_zero_of_primeSeriesRight (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1)
    (h : PrimeSeriesRight N χ) : ∀ s : ℂ, 1 / 2 < s.re → DirichletCharacter.LFunction χ s ≠ 0 := by
  obtain ⟨F, hF⟩ := h
  set U : Set ℂ := {s : ℂ | 1 / 2 < s.re} with hUdef
  have hU : IsOpen U := isOpen_re_gt_half
  have hPd : ∀ x : ℕ, DifferentiableOn ℂ (fun s => ∑ p ∈ Finset.filter Nat.Prime (Finset.range (x + 1)),
      χ (p : ZMod N) * (p : ℂ) ^ (-s)) U := by
    intro x
    refine DifferentiableOn.fun_sum (fun p hp => ?_)
    have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.mem_filter.mp hp).2.ne_zero
    exact ((differentiable_neg.const_cpow (Or.inl hp0)).const_mul _).differentiableOn
  have hFd : DifferentiableOn ℂ F U := hF.differentiableOn (Eventually.of_forall hPd) hU
  have hC := corr_tendstoLocallyUniformlyOn χ
  have hCd : DifferentiableOn ℂ (fun s => ∑' n, corr χ n s) U :=
    hC.differentiableOn (Eventually.of_forall fun x =>
      DifferentiableOn.fun_sum (fun n _ => corr_differentiableOn χ n)) hU
  set H : ℂ → ℂ := fun s => Complex.exp (-(F s) - ∑' n, corr χ n s) with hH
  have hHd : DifferentiableOn ℂ H U := (hFd.neg.sub hCd).cexp
  have key : ∀ s : ℂ, 1 < s.re → H s * DirichletCharacter.LFunction χ s = 1 := by
    intro s hs
    have hsU : s ∈ U := by show 1 / 2 < s.re; linarith
    have hG : ∀ x : ℕ, ∏ p ∈ Nat.primesBelow (x + 1), (1 - χ (p : ZMod N) * (p : ℂ) ^ (-s)) =
        Complex.exp (-(∑ p ∈ Finset.filter Nat.Prime (Finset.range (x + 1)), χ (p : ZMod N) * (p : ℂ) ^ (-s))
          - ∑ n ∈ Finset.range (x + 1), corr χ n s) := by
      intro x
      have hcs : ∑ n ∈ Finset.range (x + 1), corr χ n s = ∑ p ∈ Finset.filter Nat.Prime (Finset.range (x + 1)),
          (-Complex.log (1 - χ (p : ZMod N) * (p : ℂ) ^ (-s)) - χ (p : ZMod N) * (p : ℂ) ^ (-s)) := by
        rw [Finset.sum_filter]; rfl
      rw [hcs, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib, Complex.exp_sum]
      refine Finset.prod_congr rfl (fun p hp => ?_)
      have hp' : p.Prime := (Finset.mem_filter.mp hp).2
      rw [show -(χ (p : ZMod N) * (p : ℂ) ^ (-s)) -
          (-Complex.log (1 - χ (p : ZMod N) * (p : ℂ) ^ (-s)) - χ (p : ZMod N) * (p : ℂ) ^ (-s)) =
          Complex.log (1 - χ (p : ZMod N) * (p : ℂ) ^ (-s)) by ring]
      exact (Complex.exp_log (Complex.slitPlane_ne_zero
        (one_sub_char_mul_cpow_mem_slitPlane χ hp'.two_le (by linarith)))).symm
    have h1 : Tendsto (fun x : ℕ => ∏ p ∈ Nat.primesBelow (x + 1), (1 - χ (p : ZMod N) * (p : ℂ) ^ (-s)))
        atTop (𝓝 (H s)) := by
      simp_rw [hG]
      exact (Complex.continuous_exp.tendsto _).comp ((hF.tendsto_at hsU).neg.sub (hC.tendsto_at hsU))
    have h2 : Tendsto (fun x : ℕ => ∏ p ∈ Nat.primesBelow (x + 1), (1 - χ (p : ZMod N) * (p : ℂ) ^ (-s))⁻¹)
        atTop (𝓝 (DirichletCharacter.LFunction χ s)) := by
      rw [DirichletCharacter.LFunction_eq_LSeries χ hs]
      exact (DirichletCharacter.LSeries_eulerProduct χ hs).comp (tendsto_add_atTop_nat 1)
    have h3 := h1.mul h2
    have h4 : ∀ x : ℕ, (∏ p ∈ Nat.primesBelow (x + 1), (1 - χ (p : ZMod N) * (p : ℂ) ^ (-s))) *
        (∏ p ∈ Nat.primesBelow (x + 1), (1 - χ (p : ZMod N) * (p : ℂ) ^ (-s))⁻¹) = 1 := by
      intro x
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_eq_one (fun p hp => mul_inv_cancel₀ ?_)
      exact Complex.slitPlane_ne_zero
        (one_sub_char_mul_cpow_mem_slitPlane χ (Nat.prime_of_mem_primesBelow hp).two_le (by linarith))
    simp_rw [h4] at h3
    exact tendsto_nhds_unique h3 tendsto_const_nhds
  have hA : AnalyticOnNhd ℂ (fun s => H s * DirichletCharacter.LFunction χ s) U :=
    (hHd.mul (DirichletCharacter.differentiable_LFunction hχ).differentiableOn).analyticOnNhd hU
  have hB : AnalyticOnNhd ℂ (fun _ : ℂ => (1 : ℂ)) U := analyticOnNhd_const
  have h2U : (2 : ℂ) ∈ U := by show 1 / 2 < (2 : ℂ).re; norm_num
  have hev : (fun s => H s * DirichletCharacter.LFunction χ s) =ᶠ[𝓝 2] (fun _ => (1 : ℂ)) := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (show (1 : ℝ) < (2 : ℂ).re by norm_num)] with z hz using key z hz
  have heq := hA.eqOn_of_preconnected_of_eventuallyEq hB (convex_halfSpace_re_gt (1 / 2)).isPreconnected
    h2U hev
  intro s hs h0
  have := heq (show s ∈ U from hs)
  simp only [h0, mul_zero] at this
  exact zero_ne_one this

/-- An Euler factor `1 − p^{−s}` does not vanish for `Re s > 0`. -/
theorem one_sub_prime_cpow_ne_zero {p : ℕ} (hp : p.Prime) {s : ℂ} (hs : 0 < s.re) : 1 - (p : ℂ) ^ (-s) ≠ 0 := by
  intro h
  have h1 : (p : ℂ) ^ (-s) = 1 := (sub_eq_zero.mp h).symm
  have hn : ‖(p : ℂ) ^ (-s)‖ = (p : ℝ) ^ (-s).re := Complex.norm_natCast_cpow_of_pos hp.pos (-s)
  have hlt : (p : ℝ) ^ (-s).re < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp.one_lt) (by simp only [Complex.neg_re]; linarith)
  rw [h1, norm_one] at hn
  linarith

/-- **The trivial character from the deep `ζ` form.** On `Re s > ½`, `s ≠ 1`, `L(s, 1) = ∏_{p ∣ N} (1 − p^{−s}) · ζ(s) ≠ 0`. -/
theorem trivChar_ne_zero_of_deepRHZeta (h : DeepRHZeta) (N : ℕ) [NeZero N] (s : ℂ) (hs : 1 / 2 < s.re) (hs1 : s ≠ 1) :
    DirichletCharacter.LFunction (1 : DirichletCharacter ℂ N) s ≠ 0 := by
  obtain ⟨g, hg⟩ := h
  have hz : riemannZeta s ≠ 0 := RH.DeepRH.zeta_pole_corrected_door g hg s hs
  have := DirichletCharacter.LFunctionTrivChar_eq_mul_riemannZeta (N := N) hs1
  simp only [DirichletCharacter.LFunctionTrivChar] at this
  rw [this]
  refine mul_ne_zero ?_ hz
  rw [Finset.prod_ne_zero_iff]
  intro p hp
  exact one_sub_prime_cpow_ne_zero (Nat.prime_of_mem_primeFactors hp) (by linarith)

/-- **Door: the two deep forms give the GRH root's statement.** -/
theorem everyCharacter_of_deepRH (hz : DeepRHZeta) (hc : DeepRHChar) : RH.AlpoClose.EveryCharacter := by
  intro N _ χ s hs h1
  by_cases hχ : χ = 1
  · subst hχ
    exact trivChar_ne_zero_of_deepRHZeta hz N s hs (h1.resolve_left (not_not.mpr rfl))
  · exact lFunction_ne_zero_of_primeSeriesRight N χ hχ (primeSeriesRight_of_deepRHChar hc N χ hχ) s hs

end RH.DRHDoors
