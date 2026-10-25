/-
# KnifeT2Pow — the k-fold generalization of the window IBP decay (H2 of the
domination_2026 / annihilator retirement)

Rebuild-rule search (SHOWN, per CLAUDE.md's "search sphere packing first" rule,
transposed to this tree's own corpus, per `PROOF_SKETCH.md`/`LIBRARY_MAP.md`):
`RiemannHypothesis/GuinandWeil.lean` already carries the double-IBP
(`k = 1`) template this file generalizes — `ibp_step2` (one integration by
parts against `e^{iτw}`, PUBLIC), `exp_supp_bound` (the drift-vs-support
crude bound, PUBLIC), `mellinWindow_decay_uniform` (the `k = 1` uniform-in-σ
result, PUBLIC). Those three are REUSED verbatim below (not reproved); the
new content is the k-fold generalization itself: (1) `osc_iterate_ibp`
iterates `ibp_step2` via `iteratedDeriv` (Mathlib's OWN derivative-ladder
machinery — `ContDiff.iterate_deriv`, `iteratedDeriv_succ`,
`HasCompactSupport.of_isClosed_subset` + `support_deriv_subset` — supplies
smoothness/continuity/compact-support propagation to EVERY order for free,
no hand Leibniz/Hermite bookkeeping needed for THIS part); (2)
`osc_decay_Cpow` is the `2k`-fold generalization of `GuinandWeil.osc_decay_C2`
(itself PUBLIC and reused for its INTERPOLATION SHAPE, not its content —
`osc_decay_C2` is `k = 1`-specific in its case-split algebra, so this file
reproves the interpolation for general `k` rather than importing it,
isolated into `osc_decay_Cpow_algebra`, a pure real-inequality lemma with no
integral content); (3) the window-specific Leibniz expansion of `hAmp g c :=
(g:ℂ)·exp(c·w)`'s iterated derivatives DOES use Mathlib's OWN general
Leibniz rule for one-variable `iteratedDeriv` of a product —
`iteratedDeriv_fun_mul` (`Mathlib/Analysis/Calculus/IteratedDeriv/Lemmas.lean`,
confirmed public via local search, NOT the hand-derived Hermite-polynomial
route the H2 dispatch flagged as the "iterate the rule" fallback — Mathlib's
own Leibniz identity supplies the SAME content for free, since `hAmp`'s
second factor `exp(c·w)` has the trivial closed-form ladder `c^m·exp(c·w)`
and `g`'s own ladder needs no closed form at all, only integrability); (4)
the σ-uniform integral bound over `[a,b]` reuses `GuinandWeil.exp_supp_bound`
termwise against the FIXED (σ-independent) sup `K := |a-½|+|b-½|`, exactly
`mellinWindow_decay_uniform`'s own `K, E` idiom (GuinandWeil.lean:432-434),
generalized from order 2 to order `2k` via the Leibniz sum instead of a
hand-expanded `h, h1, h2` triple.

## The construction

`mellinWindow_decay_uniform_pow (k) (x) (hx) (g) (hg : IsWindow x g) (a b) :
∃ C, 0 ≤ C ∧ ∀ σ ∈ [a,b], ∀ τ, ‖mellinWindow g (σ+τI)‖ ≤ C/(1+τ²)^k` — the
arbitrary-order generalization of `GuinandWeil.mellinWindow_decay_uniform`
(order 1). Route: `mellinWindow g (σ+τI) = ∫ hAmp g (σ-½) w · e^{iτw} dw`
(elementary `Complex.exp_add` split, `c := σ-½` REAL so `‖c‖ = |c|`); apply
`osc_decay_Cpow k` to bound this by `(2^k·∫‖hAmp g c‖ + 2^k·∫‖iteratedDeriv
(2k) (hAmp g c)‖)/(1+τ²)^k`; bound BOTH integrals uniformly in `σ ∈ [a,b]`
via `integral_norm_iteratedDeriv_hAmp_le` (order `0` and order `2k`
instances) — a FIXED (σ-independent) constant since `K := |a-½|+|b-½|`
dominates `|c|` uniformly and `L := log(x)/2` is `g`'s own (σ-independent)
support radius.

## Rules honoured

One new file; no axioms; no `native_decide`. `GuinandWeil.lean` is
untouched (read-only) — `ibp_step2`, `exp_supp_bound` imported and reused
verbatim; no lemma here duplicates a *public* GuinandWeil declaration's
CONTENT (the `k`-generalizations are genuinely new, matching only the
$k=1$ template's SHAPE per the header's own account above). No sorries.
-/
import RiemannHypothesis.GuinandWeil

namespace RiemannHypothesis.KnifeT2Pow

open MeasureTheory Complex
open RiemannHypothesis RiemannHypothesis.ExplicitFormulaWindows RiemannHypothesis.GuinandWeil

/-! ## Stage 0 — the general derivative-ladder toolkit (polymorphic in the
codomain: reused both for `g : ℝ → ℝ` and for `hAmp g c : ℝ → ℂ`). Mathlib's
own `ContDiff.iterate_deriv` / `iteratedDeriv_succ` / `support_deriv_subset`
supply smoothness, continuity, and compact-support propagation to EVERY
order for free — no hand Leibniz/Hermite bookkeeping. -/

section Ladder

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem tsupport_iteratedDeriv_subset {f : ℝ → F} (n : ℕ) :
    tsupport (iteratedDeriv n f) ⊆ tsupport f := by
  induction n with
  | zero => simp [iteratedDeriv_zero]
  | succ n ih =>
    rw [iteratedDeriv_succ]
    exact (closure_minimal support_deriv_subset isClosed_closure).trans ih

theorem hasCompactSupport_iteratedDeriv {f : ℝ → F} (hf : HasCompactSupport f) (n : ℕ) :
    HasCompactSupport (iteratedDeriv n f) :=
  hf.of_isClosed_subset (isClosed_tsupport _) (tsupport_iteratedDeriv_subset n)

theorem contDiff_iteratedDeriv {f : ℝ → F} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (n : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (iteratedDeriv n f) := by
  have := hf.iterate_deriv n
  rwa [← iteratedDeriv_eq_iterate] at this

theorem continuous_iteratedDeriv {f : ℝ → F} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (n : ℕ) :
    Continuous (iteratedDeriv n f) :=
  (contDiff_iteratedDeriv hf n).continuous

theorem hasDerivAt_iteratedDeriv_succ {f : ℝ → F} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (n : ℕ) (w : ℝ) :
    HasDerivAt (iteratedDeriv n f) (iteratedDeriv (n + 1) f w) w := by
  have hd : Differentiable ℝ (iteratedDeriv n f) :=
    (contDiff_infty_iff_deriv.mp (contDiff_iteratedDeriv hf n)).1
  rw [iteratedDeriv_succ]
  exact (hd w).hasDerivAt

end Ladder

/-! ## Stage 1 — the m-fold oscillatory IBP identity and the `2k`-fold decay
interpolation. Purely about `F : ℝ → ℂ` with `ContDiff ℝ ⊤ F` and
`HasCompactSupport F`; NO window-specific content (reused for `hAmp g c`
below). `ibp_step2` (Stage 0's single step) is `GuinandWeil.ibp_step2`,
imported verbatim. -/

/-- **The m-fold IBP identity**: iterating `GuinandWeil.ibp_step2` `m` times
via the `iteratedDeriv` ladder (Stage 0), for ANY `ContDiff ⊤` compactly
supported `F : ℝ → ℂ`. -/
theorem osc_iterate_ibp (F : ℝ → ℂ) (hF : ContDiff ℝ (⊤ : ℕ∞) F) (hFcs : HasCompactSupport F)
    (m : ℕ) (τ : ℝ) (hτ : τ ≠ 0) :
    (∫ w : ℝ, F w * Complex.exp ((τ : ℂ) * (w : ℂ) * Complex.I))
      = (-(1 / ((τ : ℂ) * Complex.I))) ^ m
        * ∫ w : ℝ, iteratedDeriv m F w * Complex.exp ((τ : ℂ) * (w : ℂ) * Complex.I) := by
  induction m with
  | zero => simp
  | succ n ih =>
    rw [ih]
    have hFn_cont : Continuous (iteratedDeriv n F) := continuous_iteratedDeriv hF n
    have hFn1_cont : Continuous (iteratedDeriv (n + 1) F) := continuous_iteratedDeriv hF (n + 1)
    have hFn_cs : HasCompactSupport (iteratedDeriv n F) := hasCompactSupport_iteratedDeriv hFcs n
    have hFn1_cs : HasCompactSupport (iteratedDeriv (n + 1) F) :=
      hasCompactSupport_iteratedDeriv hFcs (n + 1)
    have hFn_deriv : ∀ w, HasDerivAt (iteratedDeriv n F) (iteratedDeriv (n + 1) F w) w :=
      fun w => hasDerivAt_iteratedDeriv_succ hF n w
    rw [ibp_step2 (iteratedDeriv n F) (iteratedDeriv (n + 1) F) τ hτ hFn_deriv hFn_cont hFn1_cont
      hFn_cs hFn1_cs]
    ring

/-- Pure real-inequality core of the interpolation (isolated for a small
context): given a flat bound `I ≤ D0` (always) and a decay bound `I ≤
D2k/τ^(2k)` (for `τ ≠ 0`), `I ≤ (2^k·D0 + 2^k·D2k)/(1+τ²)^k` by a case split
on `|τ| ≤ 1` vs `|τ| > 1` — the `k`-fold generalization of `osc_decay_C2`'s
`(1+τ²)` algebra. -/
theorem osc_decay_Cpow_algebra (k : ℕ) (τ D0 D2k I : ℝ)
    (hD0nn : 0 ≤ D0) (hD2knn : 0 ≤ D2k) (hflat : I ≤ D0)
    (hdecayne : τ ≠ 0 → I ≤ D2k / τ ^ (2 * k)) :
    I ≤ (2 ^ k * D0 + 2 ^ k * D2k) / (1 + τ ^ 2) ^ k := by
  have hτ2knn : (0 : ℝ) ≤ τ ^ (2 * k) := by rw [pow_mul]; positivity
  rw [le_div_iff₀ (by positivity : (0 : ℝ) < (1 + τ ^ 2) ^ k)]
  rcases le_or_gt (|τ|) 1 with hτle | hτgt
  · have h2 : (1 + τ ^ 2) ^ k ≤ 2 ^ k := by
      apply pow_le_pow_left₀ (by positivity)
      have hb := sq_le_sq' (abs_le.mp hτle).1 (abs_le.mp hτle).2
      rw [one_pow] at hb
      linarith [hb]
    calc I * (1 + τ ^ 2) ^ k ≤ D0 * 2 ^ k := mul_le_mul hflat h2 (by positivity) hD0nn
      _ ≤ 2 ^ k * D0 + 2 ^ k * D2k := by
          have heq : D0 * 2 ^ k = 2 ^ k * D0 := mul_comm _ _
          rw [heq]
          linarith [mul_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) k) hD2knn]
  · have hτ0 : τ ≠ 0 := by intro h; rw [h] at hτgt; simp at hτgt; linarith
    have hτsq : 1 < τ ^ 2 := by nlinarith [sq_abs τ, hτgt]
    have hτ2kpos : (0 : ℝ) < τ ^ (2 * k) := by rw [pow_mul]; positivity
    have hdecay : I ≤ D2k / τ ^ (2 * k) := hdecayne hτ0
    have h2 : (1 + τ ^ 2) ^ k ≤ (2 * τ ^ 2) ^ k := by
      apply pow_le_pow_left₀ (by positivity)
      linarith
    have hDdivnn : (0 : ℝ) ≤ D2k / τ ^ (2 * k) := div_nonneg hD2knn hτ2knn
    have hcnn : (0 : ℝ) ≤ (1 + τ ^ 2) ^ k := by positivity
    calc I * (1 + τ ^ 2) ^ k ≤ (D2k / τ ^ (2 * k)) * (2 * τ ^ 2) ^ k :=
          mul_le_mul hdecay h2 hcnn hDdivnn
      _ = D2k * 2 ^ k := by
          have hτ2k : τ ^ (2 * k) = (τ ^ 2) ^ k := by rw [pow_mul]
          have hne : τ ^ (2 * k) ≠ 0 := ne_of_gt hτ2kpos
          rw [mul_pow, hτ2k]
          field_simp
      _ ≤ 2 ^ k * D0 + 2 ^ k * D2k := by
          have heq : D2k * 2 ^ k = 2 ^ k * D2k := mul_comm _ _
          rw [heq]
          linarith [mul_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) k) hD0nn]

/-- **The `2k`-fold oscillatory decay bound**, the general engine: for ANY
`ContDiff ⊤` compactly supported `F : ℝ → ℂ`, `‖∫ F·e^{iτw}‖ ≤ (2^k·∫‖F‖ +
2^k·∫‖iteratedDeriv (2k) F‖)/(1+τ²)^k` — the `k = 1` case is exactly
`GuinandWeil.osc_decay_C2`'s conclusion shape (with `2k = 2`). -/
theorem osc_decay_Cpow (k : ℕ) (F : ℝ → ℂ) (hF : ContDiff ℝ (⊤ : ℕ∞) F)
    (hFcs : HasCompactSupport F) (τ : ℝ) :
    ‖∫ w : ℝ, F w * Complex.exp ((τ : ℂ) * (w : ℂ) * Complex.I)‖
      ≤ (2 ^ k * (∫ w, ‖F w‖) + 2 ^ k * (∫ w, ‖iteratedDeriv (2 * k) F w‖)) / (1 + τ ^ 2) ^ k := by
  have hD0nn : (0 : ℝ) ≤ ∫ w, ‖F w‖ := integral_nonneg (fun w => norm_nonneg _)
  have hD2knn : (0 : ℝ) ≤ ∫ w, ‖iteratedDeriv (2 * k) F w‖ :=
    integral_nonneg (fun w => norm_nonneg _)
  have hτ2knn : ∀ τ' : ℝ, (0 : ℝ) ≤ τ' ^ (2 * k) := fun τ' => by rw [pow_mul]; positivity
  have hnorm1 : ∀ w : ℝ, ‖Complex.exp ((τ : ℂ) * (w : ℂ) * Complex.I)‖ = 1 := by
    intro w
    rw [show (τ : ℂ) * (w : ℂ) * Complex.I = ((τ * w : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I (τ * w)
  have hflat : ‖∫ w : ℝ, F w * Complex.exp ((τ : ℂ) * (w : ℂ) * Complex.I)‖ ≤ ∫ w, ‖F w‖ := by
    calc ‖∫ w : ℝ, F w * Complex.exp ((τ : ℂ) * (w : ℂ) * Complex.I)‖
        ≤ ∫ w : ℝ, ‖F w * Complex.exp ((τ : ℂ) * (w : ℂ) * Complex.I)‖ :=
          norm_integral_le_integral_norm _
      _ = ∫ w, ‖F w‖ := by congr 1; funext w; rw [norm_mul, hnorm1 w, mul_one]
  have hdecayne : τ ≠ 0 → ‖∫ w : ℝ, F w * Complex.exp ((τ : ℂ) * (w : ℂ) * Complex.I)‖
      ≤ (∫ w, ‖iteratedDeriv (2 * k) F w‖) / τ ^ (2 * k) := by
    intro hτ0
    rw [osc_iterate_ibp F hF hFcs (2 * k) τ hτ0]
    have hcpow : ‖(-(1 / ((τ : ℂ) * Complex.I))) ^ (2 * k)‖ = 1 / τ ^ (2 * k) := by
      rw [norm_pow]
      have h1 : ‖(-(1 / ((τ : ℂ) * Complex.I)))‖ = 1 / |τ| := by
        rw [norm_neg, norm_div, norm_one, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
          Real.norm_eq_abs]
      rw [h1, div_pow, one_pow]
      congr 1
      calc |τ| ^ (2 * k) = (|τ| ^ 2) ^ k := by rw [pow_mul]
        _ = (τ ^ 2) ^ k := by rw [sq_abs]
        _ = τ ^ (2 * k) := by rw [pow_mul]
    rw [norm_mul, hcpow]
    have hb : ‖∫ w : ℝ, iteratedDeriv (2 * k) F w * Complex.exp ((τ : ℂ) * (w : ℂ) * Complex.I)‖
        ≤ ∫ w, ‖iteratedDeriv (2 * k) F w‖ := by
      calc ‖∫ w : ℝ, iteratedDeriv (2 * k) F w * Complex.exp ((τ : ℂ) * (w : ℂ) * Complex.I)‖
          ≤ ∫ w : ℝ, ‖iteratedDeriv (2 * k) F w * Complex.exp ((τ : ℂ) * (w : ℂ) * Complex.I)‖ :=
            norm_integral_le_integral_norm _
        _ = ∫ w, ‖iteratedDeriv (2 * k) F w‖ := by
            congr 1; funext w; rw [norm_mul, hnorm1 w, mul_one]
    calc 1 / τ ^ (2 * k)
          * ‖∫ w : ℝ, iteratedDeriv (2 * k) F w * Complex.exp ((τ : ℂ) * (w : ℂ) * Complex.I)‖
        ≤ 1 / τ ^ (2 * k) * (∫ w, ‖iteratedDeriv (2 * k) F w‖) := by
          apply mul_le_mul_of_nonneg_left hb
          have := hτ2knn τ
          positivity
      _ = (∫ w, ‖iteratedDeriv (2 * k) F w‖) / τ ^ (2 * k) := by ring
  exact osc_decay_Cpow_algebra k τ (∫ w, ‖F w‖) (∫ w, ‖iteratedDeriv (2 * k) F w‖) _
    hD0nn hD2knn hflat hdecayne

/-! ## Stage 2 — the dressed amplitude `hAmp g c := (g:ℂ)·exp(c·w)` (`c` real):
Leibniz expansion (Mathlib's OWN `iteratedDeriv_fun_mul`), smoothness, and
compact-support transfer from `g`. -/

/-- The window's Mellin amplitude at REAL drift `c`, matching `mellinWindow`'s
own `exp((ρ-½)w)` factor split at `c := σ-½` (the real part). -/
noncomputable def hAmp (g : ℝ → ℝ) (c : ℝ) : ℝ → ℂ :=
  fun w => (g w : ℂ) * Complex.exp ((c : ℂ) * (w : ℂ))

theorem contDiff_ofReal_comp (g : ℝ → ℝ) (hg : ContDiff ℝ (⊤ : ℕ∞) g) :
    ContDiff ℝ (⊤ : ℕ∞) (fun w : ℝ => (g w : ℂ)) :=
  Complex.ofRealCLM.contDiff.comp hg

theorem contDiff_cexp_linear (c : ℂ) : ContDiff ℝ (⊤ : ℕ∞) (fun w : ℝ => Complex.exp (c * (w : ℂ))) := by
  have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun w : ℝ => (w : ℂ)) := Complex.ofRealCLM.contDiff
  have h2 : ContDiff ℝ (⊤ : ℕ∞) (fun w : ℝ => c * (w : ℂ)) := by
    simpa [smul_eq_mul] using h1.const_smul c
  exact Complex.contDiff_exp.comp h2

theorem contDiff_hAmp (g : ℝ → ℝ) (hg : ContDiff ℝ (⊤ : ℕ∞) g) (c : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (hAmp g c) :=
  (contDiff_ofReal_comp g hg).mul (contDiff_cexp_linear (c : ℂ))

theorem support_hAmp_eq (g : ℝ → ℝ) (c : ℝ) :
    Function.support (hAmp g c) = Function.support g := by
  ext w
  simp only [hAmp, Function.mem_support, ne_eq]
  constructor
  · intro h hg0
    exact h (by rw [hg0]; simp)
  · intro hg0 h
    apply hg0
    have hexp_ne : Complex.exp ((c : ℂ) * (w : ℂ)) ≠ 0 := Complex.exp_ne_zero _
    rcases mul_eq_zero.mp h with h1 | h1
    · exact_mod_cast h1
    · exact absurd h1 hexp_ne

theorem hasCompactSupport_hAmp (g : ℝ → ℝ) (hgcs : HasCompactSupport g) (c : ℝ) :
    HasCompactSupport (hAmp g c) := by
  unfold HasCompactSupport tsupport
  rw [support_hAmp_eq]
  exact hgcs

theorem iteratedDeriv_ofReal_comp (g : ℝ → ℝ) (hg : ContDiff ℝ (⊤ : ℕ∞) g) (n : ℕ) (w : ℝ) :
    iteratedDeriv n (fun w : ℝ => (g w : ℂ)) w = ((iteratedDeriv n g w : ℝ) : ℂ) := by
  induction n generalizing w with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ, iteratedDeriv_succ]
    have hgnd : Differentiable ℝ (iteratedDeriv n g) :=
      (contDiff_infty_iff_deriv.mp (contDiff_iteratedDeriv hg n)).1
    have heq2 : iteratedDeriv n (fun w => (g w : ℂ)) = fun w => ((iteratedDeriv n g w : ℝ) : ℂ) :=
      funext ih
    rw [heq2]
    exact ((hgnd w).hasDerivAt).ofReal_comp.deriv

theorem iteratedDeriv_cexp_linear (c : ℂ) (m : ℕ) (w : ℝ) :
    iteratedDeriv m (fun w : ℝ => Complex.exp (c * (w : ℂ))) w = c ^ m * Complex.exp (c * (w : ℂ)) := by
  induction m generalizing w with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ]
    have heq : iteratedDeriv n (fun w : ℝ => Complex.exp (c * (w : ℂ)))
        = (fun w : ℝ => c ^ n * Complex.exp (c * (w : ℂ))) := funext ih
    rw [heq]
    have hinner : HasDerivAt (fun w : ℝ => c * (w : ℂ)) c w := by
      simpa using ((hasDerivAt_id w).ofReal_comp).const_mul c
    have hexp : HasDerivAt (fun w : ℝ => Complex.exp (c * (w : ℂ))) (Complex.exp (c * (w : ℂ)) * c) w :=
      hinner.cexp
    have hd : HasDerivAt (fun w : ℝ => c ^ n * Complex.exp (c * (w : ℂ)))
        (c ^ n * (Complex.exp (c * (w : ℂ)) * c)) w := hexp.const_mul (c ^ n)
    rw [hd.deriv]
    ring

/-- **The Leibniz expansion of `hAmp`'s iterated derivative** (Mathlib's own
`iteratedDeriv_fun_mul`, not a hand-derived Hermite recursion): a finite sum
over `g`'s own derivative ladder (no closed form needed for `g`) times the
trivial `exp`-ladder `c^(n-i)·exp(c·w)`. -/
theorem iteratedDeriv_hAmp_eq (g : ℝ → ℝ) (hg : ContDiff ℝ (⊤ : ℕ∞) g) (c : ℝ) (n : ℕ) (w : ℝ) :
    iteratedDeriv n (hAmp g c) w
      = ∑ i ∈ Finset.range (n + 1), (n.choose i : ℂ) * ((iteratedDeriv i g w : ℝ) : ℂ)
          * ((c : ℂ) ^ (n - i) * Complex.exp ((c : ℂ) * (w : ℂ))) := by
  have hf : ContDiffAt ℝ (n : ℕ∞) (fun w : ℝ => (g w : ℂ)) w :=
    (contDiff_ofReal_comp g hg).contDiffAt.of_le (by exact_mod_cast le_top)
  have hgg : ContDiffAt ℝ (n : ℕ∞) (fun w : ℝ => Complex.exp ((c : ℂ) * (w : ℂ))) w :=
    (contDiff_cexp_linear (c : ℂ)).contDiffAt.of_le (by exact_mod_cast le_top)
  show iteratedDeriv n (fun w => (g w : ℂ) * Complex.exp ((c : ℂ) * (w : ℂ))) w = _
  rw [iteratedDeriv_fun_mul hf hgg]
  apply Finset.sum_congr rfl
  intro i _
  rw [iteratedDeriv_ofReal_comp g hg i w, iteratedDeriv_cexp_linear (c : ℂ) (n - i) w]

/-- The Leibniz expansion's crude norm bound, `exp(c·w)` factored out. -/
theorem norm_iteratedDeriv_hAmp_le (g : ℝ → ℝ) (hg : ContDiff ℝ (⊤ : ℕ∞) g) (c : ℝ) (n : ℕ) (w : ℝ) :
    ‖iteratedDeriv n (hAmp g c) w‖
      ≤ Real.exp (c * w)
        * ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * |iteratedDeriv i g w| * |c| ^ (n - i) := by
  rw [iteratedDeriv_hAmp_eq g hg c n w]
  have hstep : ‖∑ i ∈ Finset.range (n + 1), (n.choose i : ℂ) * ((iteratedDeriv i g w : ℝ) : ℂ)
        * ((c : ℂ) ^ (n - i) * Complex.exp ((c : ℂ) * (w : ℂ)))‖
      ≤ ∑ i ∈ Finset.range (n + 1), ‖(n.choose i : ℂ) * ((iteratedDeriv i g w : ℝ) : ℂ)
        * ((c : ℂ) ^ (n - i) * Complex.exp ((c : ℂ) * (w : ℂ)))‖ := norm_sum_le _ _
  refine hstep.trans (le_of_eq ?_)
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [norm_mul, norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs,
    norm_pow, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
  have hre : ((c : ℂ) * (w : ℂ)).re = c * w := by simp
  rw [hre]
  ring

/-! ## Stage 3 — the σ-uniform integral bound (the `exp_supp_bound` termwise
idiom, `mellinWindow_decay_uniform`'s own `K, E` construction generalized
from `n = 0, 2` to arbitrary `n`). -/

/-- **The uniform derivative-integral bound**: for `g` supported in `[-L,L]`
and `|c| ≤ K`, `∫‖iteratedDeriv n (hAmp g c)‖` is bounded by a `c`-FREE
expression (`E := exp(K·L)` swallows the drift, `K^(n-i)` swallows `|c|^(n-i)
≤ K^(n-i)`, `∫|iteratedDeriv i g|` are `c`-independent finite integrals). -/
theorem integral_norm_iteratedDeriv_hAmp_le (g : ℝ → ℝ) (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (hgcs : HasCompactSupport g)
    (L : ℝ) (hL : 0 ≤ L) (hgsupp : ∀ w, L < |w| → g w = 0)
    (K : ℝ) (hK : 0 ≤ K) (c : ℝ) (hc : |c| ≤ K) (E : ℝ) (hE : Real.exp (K * L) ≤ E) (n : ℕ) :
    ∫ w, ‖iteratedDeriv n (hAmp g c) w‖
      ≤ E * ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * (∫ w, |iteratedDeriv i g w|) * K ^ (n - i) := by
  have htsupp_g : tsupport g ⊆ Set.Icc (-L) L := by
    apply closure_minimal _ isClosed_Icc
    intro w hw
    rw [Set.mem_Icc]
    exact abs_le.mp (not_lt.mp fun h => (Function.mem_support.mp hw) (hgsupp w h))
  have hsupp_gi : ∀ i : ℕ, ∀ w, L < |w| → iteratedDeriv i g w = 0 := by
    intro i w hw
    apply image_eq_zero_of_notMem_tsupport
    intro hmem
    have hin : w ∈ Set.Icc (-L) L := htsupp_g (tsupport_iteratedDeriv_subset i hmem)
    rw [Set.mem_Icc] at hin
    exact (not_le.mpr hw) (abs_le.mpr hin)
  have hint_gi : ∀ i : ℕ, Integrable (fun w => |iteratedDeriv i g w|) := by
    intro i
    have hcont : Continuous (fun w => |iteratedDeriv i g w|) :=
      (continuous_iteratedDeriv hg i).abs
    have hcs : HasCompactSupport (fun w => |iteratedDeriv i g w|) := by
      apply HasCompactSupport.of_support_subset_isCompact
        (K := Set.Icc (-L) L) isCompact_Icc
      intro w hw
      rw [Set.mem_Icc]
      exact abs_le.mp (not_lt.mp fun h => (Function.mem_support.mp hw) (by
        simp [hsupp_gi i w h]))
    exact hcont.integrable_of_hasCompactSupport hcs
  have hterm_int : ∀ i : ℕ,
      Integrable (fun w => (n.choose i : ℝ) * |iteratedDeriv i g w| * K ^ (n - i)) := by
    intro i
    have h1 : Integrable (fun w => (n.choose i : ℝ) * |iteratedDeriv i g w|) :=
      (hint_gi i).const_mul _
    exact h1.mul_const _
  set Φ : ℝ → ℝ :=
      fun w => ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * |iteratedDeriv i g w| * K ^ (n - i)
    with hΦdef
  have hΦnn : ∀ w, 0 ≤ Φ w := by
    intro w; rw [hΦdef]; exact Finset.sum_nonneg (fun i _ => by positivity)
  have hΦsupp : ∀ w, L < |w| → Φ w = 0 := by
    intro w hw
    rw [hΦdef]
    exact Finset.sum_eq_zero (fun i _ => by rw [hsupp_gi i w hw]; ring)
  have hΦint : Integrable Φ := integrable_finset_sum _ (fun i _ => hterm_int i)
  have hbound : ∀ w, ‖iteratedDeriv n (hAmp g c) w‖ ≤ E * Φ w := by
    intro w
    have hns := norm_iteratedDeriv_hAmp_le g hg c n w
    have hsum_le : ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * |iteratedDeriv i g w| * |c| ^ (n - i)
        ≤ Φ w := by
      rw [hΦdef]
      apply Finset.sum_le_sum
      intro i _
      gcongr
    have hexpnn : (0 : ℝ) ≤ Real.exp (c * w) := (Real.exp_pos _).le
    have hstep1 : Real.exp (c * w)
        * ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * |iteratedDeriv i g w| * |c| ^ (n - i)
        ≤ Real.exp (c * w) * Φ w := mul_le_mul_of_nonneg_left hsum_le hexpnn
    have hesb := exp_supp_bound Φ L hL hΦsupp c K E hK hc hE w
    rw [Real.norm_eq_abs, abs_of_nonneg (hΦnn w)] at hesb
    have hstep2 : Real.exp (c * w) * Φ w ≤ E * Φ w := by
      rw [mul_comm (Real.exp (c * w)) (Φ w)]; exact hesb
    linarith [hns, hstep1, hstep2]
  have hLHSint : Integrable (fun w => ‖iteratedDeriv n (hAmp g c) w‖) := by
    have hcsA : HasCompactSupport (hAmp g c) := hasCompactSupport_hAmp g hgcs c
    have hcsD : HasCompactSupport (iteratedDeriv n (hAmp g c)) :=
      hasCompactSupport_iteratedDeriv hcsA n
    have hCD : ContDiff ℝ (⊤ : ℕ∞) (hAmp g c) := contDiff_hAmp g hg c
    have hcontD : Continuous (iteratedDeriv n (hAmp g c)) := continuous_iteratedDeriv hCD n
    exact hcontD.norm.integrable_of_hasCompactSupport hcsD.norm
  have hRHSint : Integrable (fun w => E * Φ w) := hΦint.const_mul E
  calc ∫ w, ‖iteratedDeriv n (hAmp g c) w‖ ≤ ∫ w, E * Φ w :=
        integral_mono hLHSint hRHSint hbound
    _ = E * ∫ w, Φ w := integral_const_mul E Φ
    _ = E * ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * (∫ w, |iteratedDeriv i g w|) * K ^ (n - i) := by
        congr 1
        rw [hΦdef, integral_finset_sum _ (fun i _ => hterm_int i)]
        apply Finset.sum_congr rfl
        intro i _
        rw [integral_mul_const]
        congr 1
        exact integral_const_mul (n.choose i : ℝ) (fun w => |iteratedDeriv i g w|)

/-! ## Stage 4 — assembly: `mellinWindow g (σ+τI) = ∫ hAmp g (σ-½)·e^{iτw}`,
applied through `osc_decay_Cpow` with the Stage 3 uniform bounds at orders
`0` and `2k`. -/

theorem mellinWindow_eq_hAmp_osc (g : ℝ → ℝ) (σ τ : ℝ) :
    mellinWindow g ((σ : ℂ) + (τ : ℂ) * Complex.I)
      = ∫ w : ℝ, hAmp g (σ - 1 / 2) w * Complex.exp ((τ : ℂ) * (w : ℂ) * Complex.I) := by
  unfold mellinWindow hAmp
  congr 1
  funext w
  rw [show ((σ : ℂ) + (τ : ℂ) * Complex.I - 1 / 2) * (w : ℂ)
      = ((σ - 1 / 2 : ℝ) : ℂ) * (w : ℂ) + (τ : ℂ) * (w : ℂ) * Complex.I by push_cast; ring]
  rw [Complex.exp_add]
  ring

/-- **THE k-FOLD GENERALIZATION** (H2 of the domination_2026 retirement): the
window's Mellin transform decays like `1/(1+τ²)^k` UNIFORMLY over `σ ∈
[a,b]`, for EVERY `k` — the arbitrary-order generalization of
`GuinandWeil.mellinWindow_decay_uniform` (its `k = 1` case, up to the
interpolation constant's exact form). -/
theorem mellinWindow_decay_uniform_pow (k : ℕ) (x : ℝ) (hx : 1 < x) (g : ℝ → ℝ)
    (hg : IsWindow x g) (a b : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ σ ∈ Set.Icc a b, ∀ τ : ℝ,
      ‖mellinWindow g ((σ : ℂ) + (τ : ℂ) * Complex.I)‖ ≤ C / (1 + τ ^ 2) ^ k := by
  set L : ℝ := Real.log x / 2 with hLdef
  have hLnonneg : 0 ≤ L := by
    have : 0 ≤ Real.log x := Real.log_nonneg hx.le
    rw [hLdef]; linarith
  have hgsupp : ∀ w, L < |w| → g w = 0 := hg.support
  have hgcs : HasCompactSupport g := by
    apply HasCompactSupport.of_support_subset_isCompact
      (K := Set.Icc (-L) L) isCompact_Icc
    intro w hw
    rw [Set.mem_Icc]
    exact abs_le.mp (not_lt.mp fun h => (Function.mem_support.mp hw) (hgsupp w h))
  set K : ℝ := |a - 1 / 2| + |b - 1 / 2| with hKdef
  have hKnonneg : 0 ≤ K := by rw [hKdef]; positivity
  set E : ℝ := Real.exp (K * L) with hEdef
  have hEbound : Real.exp (K * L) ≤ E := le_refl _
  -- the two σ-independent constants, at orders 0 and 2k
  set D0 : ℝ := E * (∫ w, |g w|) with hD0def
  set D2k : ℝ := E * ∑ i ∈ Finset.range (2 * k + 1),
      (((2 * k).choose i : ℝ)) * (∫ w, |iteratedDeriv i g w|) * K ^ (2 * k - i) with hD2kdef
  have hD0nn : 0 ≤ D0 := by
    rw [hD0def]; exact mul_nonneg (Real.exp_pos _).le (integral_nonneg (fun w => abs_nonneg _))
  have hD2knn : 0 ≤ D2k := by
    rw [hD2kdef]
    apply mul_nonneg (Real.exp_pos _).le
    apply Finset.sum_nonneg
    intro i _
    have : (0:ℝ) ≤ ∫ w, |iteratedDeriv i g w| := integral_nonneg (fun w => abs_nonneg _)
    positivity
  refine ⟨2 ^ k * D0 + 2 ^ k * D2k, by positivity, fun σ hσ τ => ?_⟩
  rw [Set.mem_Icc] at hσ
  obtain ⟨hσa, hσb⟩ := hσ
  have hσc : |σ - 1 / 2| ≤ K := by
    rw [hKdef, abs_le]
    constructor
    · nlinarith [neg_abs_le (a - 1 / 2), abs_nonneg (b - 1 / 2), hσa]
    · nlinarith [le_abs_self (b - 1 / 2), abs_nonneg (a - 1 / 2), hσb]
  set c : ℝ := σ - 1 / 2 with hcdef
  rw [mellinWindow_eq_hAmp_osc g σ τ]
  have hgC : ContDiff ℝ (⊤ : ℕ∞) g := hg.smooth
  have hAmpC : ContDiff ℝ (⊤ : ℕ∞) (hAmp g c) := contDiff_hAmp g hgC c
  have hAmpCS : HasCompactSupport (hAmp g c) := hasCompactSupport_hAmp g hgcs c
  have hOsc := osc_decay_Cpow k (hAmp g c) hAmpC hAmpCS τ
  have hbound0 : ∫ w, ‖hAmp g c w‖ ≤ D0 := by
    have h0 := integral_norm_iteratedDeriv_hAmp_le g hgC hgcs L hLnonneg hgsupp K hKnonneg c hσc
      E hEbound 0
    have heq0 : E * ∑ i ∈ Finset.range (0 + 1),
        (Nat.choose 0 i : ℝ) * (∫ w, |iteratedDeriv i g w|) * K ^ (0 - i) = E * ∫ w, |g w| := by
      rw [Finset.sum_range_one]; simp
    rw [heq0] at h0
    rw [hD0def]
    exact h0
  have hbound2k : ∫ w, ‖iteratedDeriv (2 * k) (hAmp g c) w‖ ≤ D2k := by
    have h1 := integral_norm_iteratedDeriv_hAmp_le g hgC hgcs L hLnonneg hgsupp K hKnonneg c hσc
      E hEbound (2 * k)
    rw [hD2kdef]
    exact h1
  have hcomb : 2 ^ k * (∫ w, ‖hAmp g c w‖) + 2 ^ k * (∫ w, ‖iteratedDeriv (2 * k) (hAmp g c) w‖)
      ≤ 2 ^ k * D0 + 2 ^ k * D2k := by
    have h1 : (0:ℝ) ≤ 2 ^ k := by positivity
    have hA := mul_le_mul_of_nonneg_left hbound0 h1
    have hB := mul_le_mul_of_nonneg_left hbound2k h1
    linarith [hA, hB]
  refine hOsc.trans ?_
  gcongr

end RiemannHypothesis.KnifeT2Pow
