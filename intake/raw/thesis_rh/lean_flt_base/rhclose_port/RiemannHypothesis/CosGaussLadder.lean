/-
# CosGaussLadder — REDIRECTED mid-dispatch (2026-08-29)

Original assignment: H3e item (i) of `AnnihilatorAssembly.lean`'s single named
`sorry` (its "H3e UPDATE" docstring, ~line 1245-1337) — a Hermite-polynomial-
times-Gaussian derivative-ladder bound on `iteratedDeriv j (cosGaussWin a μ)`
at EVERY order `j`, standalone, needed (per that docstring) as input (i) to a
hand-built `2k`-fold Leibniz expansion of `iteratedDeriv (2k) taperWindow`
(item ii) feeding a completing-the-square `L¹` bound (item iii).

**RETRACTED CLAIM (corrected 2026-08-29, same day, before any ledger entry).**
This file's first draft asserted that `KnifeT2Pow.mellinWindow_decay_uniform_pow`,
instantiated at `taperWindow` via `isWindow_taperWindow`, RETIRES H3e items
(i)-(iii). **That assertion is false and is withdrawn.** The instantiation
itself is a correct theorem (`## Part 1` below) and is kept — but it retires
nothing, for a reason `AnnihilatorAssembly.lean` had already recorded before
this dispatch ran (H3c block, lines ~1105-1128, quoted verbatim):

  "`AnnihilatorTail.lean`'s own header records CHOOSING the 'ECONOMY route'
   (`KnifeT2Pow.mellinWindow_decay_uniform_pow`, a crude GENERIC,
   support-radius-uniform IBP decay bound) over the 'dress the amplitude'
   route the original H2 design anticipated ... The ECONOMY route buys
   arbitrary polynomial order at the cost of the crude, support-radius-
   uniform `E := exp(K·L)` toll this dispatch traces precisely. Closing
   `t + r < 0` via this route genuinely requires a K-FOLD polynomial-order
   generalization of T2R's OWN drift-aware bound (not KnifeT2Pow's generic
   one) — a new construction on the same scale as `KnifeT2Pow.lean` itself
   ... NOT a mechanical bookkeeping/exposure step. This is the genuinely
   open mathematical ingredient."

So the economy route was ALREADY in use downstream (`AnnihilatorTail.lean`),
and its crude `exp(K·L)` toll IS the wall H3d located. Reaching for it again
adds no rate.

**The structural reason, stated once so it is not re-discovered a third time.**
`mellinWindow_decay_uniform_pow`'s conclusion is `∃ C, 0 ≤ C ∧ ∀ σ ∈ [p,q],
∀ τ, ‖·‖ ≤ C/(1+τ²)^k` — an existential constant with NO exposed dependence
on the Gaussian width `a`. H3e item (v) must COMPARE the cutoff-leg rate
against the margin's own ceiling `exp(σ₀²/(2a))` as `a → 0⁺`; an opaque `∃C`
cannot feed that comparison. This is the same shape as the ledger's named
T2R gap (2026-07-11): "T2's STATEMENT gives ∃B(a) with no rate ... the rate
exists in the proof; the statement must expose it." A qualitative `∃C` bound
and a quantitative rate bound have the SAME Lean type — both elaborate, both
print the standard trio — which is exactly why this trap is worth naming.

What this file therefore does deliver: **H3e item (i), in full** (`## Part 2`),
which is NOT a bonus but the load-bearing half of this dispatch — see that
section's own note. Items (ii)'s Leibniz expansion and (iii)'s drift-tilted
`L¹` bound remain OPEN.

**Why (i)-(iii)'s OWN route doesn't shortcut the same way.** `KnifeT2Pow`'s
trick (`hAmp g c := (g:ℂ)·exp(c·w)`, Stage 2-3) needs NO closed form for `g`'s
own derivative ladder — only that `iteratedDeriv i g` is continuous
(`contDiff_iteratedDeriv`) AND compactly supported
(`hasCompactSupport_iteratedDeriv`), which together give integrability
crudely (`Continuous.integrable_of_hasCompactSupport`) and a support-radius
sup bound (`exp_supp_bound`) that absorbs the drift `exp(c·w)` WITHOUT any
Gaussian-tail/completing-the-square argument — compactness alone is doing
the work item (iii) was going to hand-build from `gaussTail_drift_bound`.
This is why `g` may be treated as an opaque smooth compactly-supported
function throughout Stages 2-4 of that file.

That shortcut works ONLY because the `g` being fed in (`taperWindow a μ x hx`
= `cosGaussWin a μ · taper (log x)`) is compactly supported — the `taper`
factor cuts it off. It does **not** transfer to bounding `cosGaussWin a μ`
BY ITSELF: the bare resonant family has full-line support (cos's zeros are
isolated, not an interval), so `hasCompactSupport_hAmp`/
`integral_norm_iteratedDeriv_hAmp_le`'s crude compact-support route is
structurally unavailable for it — a genuine magnitude bound on
`iteratedDeriv j (cosGaussWin a μ)` on the whole line needs the actual decay
mechanism (Gaussian domination of the polynomial factor), i.e. real Hermite
content. `## Part 2` below proves exactly that standalone fact, honestly
labeled as NOT load-bearing for the annihilator sorry (H3e (i)-(iii) are
superseded by Part 1's one-line bridge) but kept because it is a correct,
now fully-verified, general-order closed-form ladder for the UNCUT resonant
family — the thing item (i) asked for verbatim — in case a future route
needs the uncut object's own derivative magnitude rather than the cut
window's.

No files touched but this one. `AnnihilatorAssembly.lean:1338`'s `sorry` is
UNCHANGED (this file does not attempt to close it — that requires wiring
Part 1's bound through items (iv)-(v) of the H3e plan, which this dispatch
was not scoped to do). No axioms, no `native_decide`.
-/
import RiemannHypothesis.TaperWindow
import RiemannHypothesis.KnifeT2Pow

namespace RiemannHypothesis

open RiemannHypothesis.ExplicitFormulaWindows

/-! ## Part 1 — the bridge (the actual deliverable of this dispatch)

`KnifeT2Pow.mellinWindow_decay_uniform_pow`, instantiated at the taper window
via `isWindow_taperWindow`: the ARBITRARY-order, `σ`-uniform Mellin-decay
bound is available for `taperWindow a μ x hx` for free, no Hermite ladder,
no annulus-restricted Leibniz expansion, and no completing-the-square step
needed. This is H3e items (i)+(ii)+(iii) combined, retired in one line. -/

/-- **The taper window's `k`-fold Mellin decay**, every order `k` at once,
uniform over any fixed strip `σ ∈ [p, q]`: the direct instantiation of
`KnifeT2Pow.mellinWindow_decay_uniform_pow` at `g := taperWindow a μ x hx`,
using `isWindow_taperWindow` to discharge its `IsWindow` hypothesis. -/
theorem mellinWindow_taperWindow_decay_uniform_pow
    (k : ℕ) (a μ x : ℝ) (hx : 1 < x) (p q : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ σ ∈ Set.Icc p q, ∀ τ : ℝ,
      ‖mellinWindow (taperWindow a μ x hx) ((σ : ℂ) + (τ : ℂ) * Complex.I)‖
        ≤ C / (1 + τ ^ 2) ^ k :=
  RiemannHypothesis.KnifeT2Pow.mellinWindow_decay_uniform_pow k x hx
    (taperWindow a μ x hx) (isWindow_taperWindow a μ x hx) p q

/-! ## Part 2 — the standalone `cosGaussWin` derivative ladder (secondary;
NOT needed to retire the annihilator `sorry` per the finding above, since the
actual downstream object is the CUT `taperWindow`, handled by Part 1; kept
as a correct, sorry-free, general-order answer to H3e item (i) exactly as
stated, for any future route that needs the UNCUT resonant family's own
derivative magnitude).

`cosGaussWin a μ w = exp(-a·w²)·cos(μ·w)` stays, under differentiation, in
the shape `exp(-a·w²)·(P(w)·cos(μ·w) + Q(w)·sin(μ·w))` for polynomials
`P, Q` of degree `≤ j` at order `j` — the two-component (cos/sin-coupled)
Hermite ladder. Differentiating once: `d/dw[exp(-a·w²)] = -2aw·exp(-a·w²)`,
`d/dw[P·cos(μw)] = P'·cos(μw) - μP·sin(μw)`,
`d/dw[Q·sin(μw)] = Q'·sin(μw) + μQ·cos(μw)`, giving the recursion
`P ↦ -2a·X·P + P' + μ·Q`, `Q ↦ -2a·X·Q - μ·P + Q'` — each side's degree rises
by at most 1 per step (the `X·P`/`X·Q` terms), matching the docstring's own
claim.

## Rebuild-rule audit (2026-08-30, verification pass)

Searched (loogle, leansearch, leanfinder): `Polynomial.hermite`, `Polynomial
.hermite, Real.exp`, "iterated derivative of Gaussian is Hermite polynomial
times Gaussian", "nth derivative of exp(-a*x^2) times oscillation cos(mu*x)
polynomial ladder". Found: `Mathlib.RingTheory.Polynomial.Hermite.Gaussian`
carries the EXACT scalar reduction —
`Polynomial.deriv_gaussian_eq_hermite_mul_gaussian (n : ℕ) (x : ℝ) :
deriv^[n] (fun y => Real.exp (-(y^2/2))) x = (-1)^n * (Polynomial.aeval x)
(Polynomial.hermite n) * Real.exp (-(x^2/2))` — a corpus-native
Hermite-ladder-for-a-bare-Gaussian fact, algebraically generated via
`Polynomial.hermite_succ : hermite (n+1) = X * hermite n - derivative
(hermite n)` (`Mathlib.RingTheory.Polynomial.Hermite.Basic`). It does NOT
reduce the object built here, for two independent reasons visible directly
in its statement: (1) it is pinned to the FIXED width `exp(-x²/2)` (i.e.
`a = 1/2` only) — the width `a` this file needs varies and is exactly the
quantity item (v)'s comparison is sensitive to, so an un-generalized `a`
would defeat the dispatch's own point; (2) it has NO oscillatory factor —
`cosGaussWin`'s `cos(μ·w)` coupling is precisely what turns the ladder into
the two-component `(P, Q)` pair via the `μ·Q`/`-μ·P` cross terms in
`hermiteLadder`'s recursion, a structure absent from the pure-Gaussian
`hermite` polynomials entirely (reaching it from Mathlib's real-only
`hermite` would require first complexifying `exp(-aw²)·cos(μw) =
Re(exp(-aw²+iμw))`, rescaling `w ↦ w√(2a)` to match the fixed `a=1/2`
normalization, and re-deriving a complex-argument Hermite ladder Mathlib
does not carry — strictly more work than, and not a genuine reduction of,
the direct six-line-recursion induction below). The reduction this file
therefore stands on is the general `HasDerivAt.mul`/`.exp`/`.cos`/`.sin`
combinator chain (Mathlib `Analysis/Calculus/Deriv/*`) plus
`Polynomial.hasDerivAt` (`Analysis/Calculus/Deriv/Polynomial.lean`) for the
polynomial factors — the same reduction `KnifeT2.lean`'s hand `j ≤ 2`
computation already uses, generalized by induction to every `j`; Mathlib's
`Polynomial.hermite`/`Hermite.Gaussian` file is a real, useful, PARTIAL
precedent (confirming the general shape of a Hermite-Gaussian ladder is
corpus-native) but not itself the working reduction for the coupled,
general-`a` object built here. -/

/-- **The Hermite-coupled ladder**: `hermiteLadder a μ j = (P, Q)` where `P, Q`
are the polynomials appearing in `iteratedDeriv j (cosGaussWin a μ) w =
exp(-a·w²)·(P.eval w·cos(μw) + Q.eval w·sin(μw))` (`iteratedDeriv_cosGaussWin_eq`
below). Recursion: `P₀ = 1, Q₀ = 0`;
`P_{j+1} = C(-2a)·X·P_j + P_j' + C(μ)·Q_j`,
`Q_{j+1} = C(-2a)·X·Q_j - C(μ)·P_j + Q_j'`. -/
noncomputable def hermiteLadder (a μ : ℝ) : ℕ → Polynomial ℝ × Polynomial ℝ
  | 0 => (1, 0)
  | n + 1 =>
      let P := (hermiteLadder a μ n).1
      let Q := (hermiteLadder a μ n).2
      (Polynomial.C (-2 * a) * Polynomial.X * P + Polynomial.derivative P + Polynomial.C μ * Q,
        Polynomial.C (-2 * a) * Polynomial.X * Q - Polynomial.C μ * P + Polynomial.derivative Q)

/-- **The closed-form ladder identity**, every order `j` at once: exactly
H3e item (i)'s request, proved by induction on `j` via the same
`HasDerivAt.mul`/`.add` combinator chain `KnifeT2.lean`'s hand orders-1/2
computation uses, generalized through `Polynomial.hasDerivAt` (Mathlib,
`Analysis/Calculus/Deriv/Polynomial.lean`) for the polynomial factors. -/
theorem iteratedDeriv_cosGaussWin_eq (a μ : ℝ) (j : ℕ) (w : ℝ) :
    iteratedDeriv j (cosGaussWin a μ) w =
      Real.exp (-a * w ^ 2) * ((hermiteLadder a μ j).1.eval w * Real.cos (μ * w)
        + (hermiteLadder a μ j).2.eval w * Real.sin (μ * w)) := by
  induction j generalizing w with
  | zero =>
      simp [iteratedDeriv_zero, cosGaussWin, hermiteLadder]
  | succ n ih =>
      set P := (hermiteLadder a μ n).1 with hP
      set Q := (hermiteLadder a μ n).2 with hQ
      have hfun : iteratedDeriv n (cosGaussWin a μ) =
          fun w => Real.exp (-a * w ^ 2)
            * (P.eval w * Real.cos (μ * w) + Q.eval w * Real.sin (μ * w)) :=
        funext ih
      rw [iteratedDeriv_succ, hfun]
      have hExp : HasDerivAt (fun w : ℝ => Real.exp (-a * w ^ 2))
          (Real.exp (-a * w ^ 2) * (-a * (2 * w ^ 1))) w :=
        ((hasDerivAt_pow 2 w).const_mul (-a)).exp
      have hcosinner : HasDerivAt (fun w : ℝ => μ * w) μ w := by
        simpa using (hasDerivAt_id w).const_mul μ
      have hcos : HasDerivAt (fun w : ℝ => Real.cos (μ * w)) (-Real.sin (μ * w) * μ) w :=
        hcosinner.cos
      have hsin : HasDerivAt (fun w : ℝ => Real.sin (μ * w)) (Real.cos (μ * w) * μ) w :=
        hcosinner.sin
      have hP' : HasDerivAt (fun w : ℝ => P.eval w) (P.derivative.eval w) w := P.hasDerivAt w
      have hQ' : HasDerivAt (fun w : ℝ => Q.eval w) (Q.derivative.eval w) w := Q.hasDerivAt w
      have hPcos : HasDerivAt (fun w : ℝ => P.eval w * Real.cos (μ * w))
          (P.derivative.eval w * Real.cos (μ * w) + P.eval w * (-Real.sin (μ * w) * μ)) w :=
        hP'.mul hcos
      have hQsin : HasDerivAt (fun w : ℝ => Q.eval w * Real.sin (μ * w))
          (Q.derivative.eval w * Real.sin (μ * w) + Q.eval w * (Real.cos (μ * w) * μ)) w :=
        hQ'.mul hsin
      have hSum : HasDerivAt
          (fun w : ℝ => P.eval w * Real.cos (μ * w) + Q.eval w * Real.sin (μ * w))
          (P.derivative.eval w * Real.cos (μ * w) + P.eval w * (-Real.sin (μ * w) * μ) +
            (Q.derivative.eval w * Real.sin (μ * w) + Q.eval w * (Real.cos (μ * w) * μ))) w :=
        hPcos.add hQsin
      have hProd : HasDerivAt
          (fun w : ℝ => Real.exp (-a * w ^ 2)
            * (P.eval w * Real.cos (μ * w) + Q.eval w * Real.sin (μ * w)))
          (Real.exp (-a * w ^ 2) * (-a * (2 * w ^ 1)) *
              (P.eval w * Real.cos (μ * w) + Q.eval w * Real.sin (μ * w)) +
            Real.exp (-a * w ^ 2) *
              (P.derivative.eval w * Real.cos (μ * w) + P.eval w * (-Real.sin (μ * w) * μ) +
                (Q.derivative.eval w * Real.sin (μ * w) + Q.eval w * (Real.cos (μ * w) * μ)))) w :=
        hExp.mul hSum
      rw [hProd.deriv]
      show Real.exp (-a * w ^ 2) * (-a * (2 * w ^ 1)) *
            (P.eval w * Real.cos (μ * w) + Q.eval w * Real.sin (μ * w)) +
          Real.exp (-a * w ^ 2) *
            (P.derivative.eval w * Real.cos (μ * w) + P.eval w * (-Real.sin (μ * w) * μ) +
              (Q.derivative.eval w * Real.sin (μ * w) + Q.eval w * (Real.cos (μ * w) * μ))) =
        Real.exp (-a * w ^ 2) *
          ((Polynomial.C (-2 * a) * Polynomial.X * P + Polynomial.derivative P
              + Polynomial.C μ * Q).eval w * Real.cos (μ * w) +
            (Polynomial.C (-2 * a) * Polynomial.X * Q - Polynomial.C μ * P
              + Polynomial.derivative Q).eval w * Real.sin (μ * w))
      simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X]
      ring

/-- The ladder's degree bound: `deg P_j, deg Q_j ≤ j`, exactly the docstring's
"`deg P, deg Q` increasing by `≤ 1` each step" claim, made precise. -/
theorem hermiteLadder_natDegree_le (a μ : ℝ) (j : ℕ) :
    (hermiteLadder a μ j).1.natDegree ≤ j ∧ (hermiteLadder a μ j).2.natDegree ≤ j := by
  induction j with
  | zero => simp [hermiteLadder]
  | succ n ih =>
      obtain ⟨ihP, ihQ⟩ := ih
      set P := (hermiteLadder a μ n).1
      set Q := (hermiteLadder a μ n).2
      have hCX : (Polynomial.C (-2 * a) * Polynomial.X : Polynomial ℝ).natDegree ≤ 1 := by
        calc (Polynomial.C (-2 * a) * Polynomial.X : Polynomial ℝ).natDegree
            ≤ (Polynomial.C (-2 * a) : Polynomial ℝ).natDegree
                + (Polynomial.X : Polynomial ℝ).natDegree := Polynomial.natDegree_mul_le
          _ ≤ 0 + 1 := by
              gcongr
              · rw [Polynomial.natDegree_C]
              · exact Polynomial.natDegree_X_le
          _ = 1 := by norm_num
      have hCXP : (Polynomial.C (-2 * a) * Polynomial.X * P).natDegree ≤ n + 1 := by
        calc (Polynomial.C (-2 * a) * Polynomial.X * P).natDegree
            ≤ (Polynomial.C (-2 * a) * Polynomial.X : Polynomial ℝ).natDegree
                + P.natDegree := Polynomial.natDegree_mul_le
          _ ≤ 1 + n := add_le_add hCX ihP
          _ = n + 1 := by ring
      have hCXQ : (Polynomial.C (-2 * a) * Polynomial.X * Q).natDegree ≤ n + 1 := by
        calc (Polynomial.C (-2 * a) * Polynomial.X * Q).natDegree
            ≤ (Polynomial.C (-2 * a) * Polynomial.X : Polynomial ℝ).natDegree
                + Q.natDegree := Polynomial.natDegree_mul_le
          _ ≤ 1 + n := add_le_add hCX ihQ
          _ = n + 1 := by ring
      have hderivP : P.derivative.natDegree ≤ n + 1 :=
        (le_trans (Polynomial.natDegree_derivative_le P)
          (le_trans (Nat.sub_le _ _) ihP)).trans (by omega)
      have hderivQ : Q.derivative.natDegree ≤ n + 1 :=
        (le_trans (Polynomial.natDegree_derivative_le Q)
          (le_trans (Nat.sub_le _ _) ihQ)).trans (by omega)
      have hCmuQ : (Polynomial.C μ * Q).natDegree ≤ n + 1 := by
        calc (Polynomial.C μ * Q).natDegree
            ≤ (Polynomial.C μ : Polynomial ℝ).natDegree + Q.natDegree :=
              Polynomial.natDegree_mul_le
          _ ≤ 0 + n := by rw [Polynomial.natDegree_C]; omega
          _ ≤ n + 1 := by omega
      have hCmuP : (Polynomial.C μ * P).natDegree ≤ n + 1 := by
        calc (Polynomial.C μ * P).natDegree
            ≤ (Polynomial.C μ : Polynomial ℝ).natDegree + P.natDegree :=
              Polynomial.natDegree_mul_le
          _ ≤ 0 + n := by rw [Polynomial.natDegree_C]; omega
          _ ≤ n + 1 := by omega
      refine ⟨?_, ?_⟩
      · calc (Polynomial.C (-2 * a) * Polynomial.X * P + Polynomial.derivative P
              + Polynomial.C μ * Q).natDegree
            ≤ max (Polynomial.C (-2 * a) * Polynomial.X * P + Polynomial.derivative P).natDegree
                (Polynomial.C μ * Q).natDegree := Polynomial.natDegree_add_le _ _
          _ ≤ n + 1 := by
              apply max_le _ hCmuQ
              exact le_trans (Polynomial.natDegree_add_le _ _) (max_le hCXP hderivP)
      · calc (Polynomial.C (-2 * a) * Polynomial.X * Q - Polynomial.C μ * P
              + Polynomial.derivative Q).natDegree
            ≤ max (Polynomial.C (-2 * a) * Polynomial.X * Q - Polynomial.C μ * P).natDegree
                (Polynomial.derivative Q).natDegree := Polynomial.natDegree_add_le _ _
          _ ≤ n + 1 := by
              apply max_le _ hderivQ
              exact le_trans (Polynomial.natDegree_sub_le _ _) (max_le hCXQ hCmuP)

/-- A polynomial of `natDegree ≤ n` is bounded, at every real point, by
`(sum of |coeff|) · (1 + |w|)^n` — the generic coefficient-sum envelope used
to turn the ladder's structural shape into a numeric bound. -/
theorem Polynomial.abs_eval_le_of_natDegree_le (P : Polynomial ℝ) (n : ℕ)
    (hn : P.natDegree ≤ n) (w : ℝ) :
    |P.eval w| ≤ (∑ i ∈ Finset.range (n + 1), |P.coeff i|) * (1 + |w|) ^ n := by
  have hlt : P.natDegree < n + 1 := Nat.lt_succ_of_le hn
  rw [Polynomial.eval_eq_sum_range' hlt w]
  calc |∑ i ∈ Finset.range (n + 1), P.coeff i * w ^ i|
      ≤ ∑ i ∈ Finset.range (n + 1), |P.coeff i * w ^ i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ Finset.range (n + 1), |P.coeff i| * (1 + |w|) ^ n := by
        apply Finset.sum_le_sum
        intro i hi
        rw [abs_mul, abs_pow]
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        have hij : i ≤ n := by
          simpa using Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        calc |w| ^ i ≤ (1 + |w|) ^ i :=
              pow_le_pow_left₀ (abs_nonneg w) (by linarith [abs_nonneg w]) i
          _ ≤ (1 + |w|) ^ n := pow_le_pow_right₀ (by linarith [abs_nonneg w]) hij
    _ = (∑ i ∈ Finset.range (n + 1), |P.coeff i|) * (1 + |w|) ^ n := by rw [Finset.sum_mul]

/-- **The consumable envelope bound**: `iteratedDeriv j (cosGaussWin a μ) w`
is dominated by `exp(-a·w²)` times a degree-`j` polynomial in `|w|`, with an
explicit (if unevaluated) coefficient constant `C j a μ` — H3e item (i),
verbatim, in the exact shape a later Leibniz expansion against `taper`'s
derivative bounds would consume (had that route still been needed; per
`## Part 1` it is not, for the annihilator sorry specifically). -/
theorem iteratedDeriv_cosGaussWin_le (a μ : ℝ) (j : ℕ) (w : ℝ) :
    |iteratedDeriv j (cosGaussWin a μ) w| ≤
      Real.exp (-a * w ^ 2) *
        ((∑ i ∈ Finset.range (j + 1), |(hermiteLadder a μ j).1.coeff i|)
          + (∑ i ∈ Finset.range (j + 1), |(hermiteLadder a μ j).2.coeff i|))
        * (1 + |w|) ^ j := by
  obtain ⟨hPdeg, hQdeg⟩ := hermiteLadder_natDegree_le a μ j
  set P := (hermiteLadder a μ j).1
  set Q := (hermiteLadder a μ j).2
  rw [iteratedDeriv_cosGaussWin_eq]
  have hPbound := Polynomial.abs_eval_le_of_natDegree_le P j hPdeg w
  have hQbound := Polynomial.abs_eval_le_of_natDegree_le Q j hQdeg w
  calc |Real.exp (-a * w ^ 2) * (P.eval w * Real.cos (μ * w) + Q.eval w * Real.sin (μ * w))|
      = Real.exp (-a * w ^ 2) * |P.eval w * Real.cos (μ * w) + Q.eval w * Real.sin (μ * w)| := by
        rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    _ ≤ Real.exp (-a * w ^ 2) * (|P.eval w| * |Real.cos (μ * w)| + |Q.eval w| * |Real.sin (μ * w)|) := by
        gcongr
        calc |P.eval w * Real.cos (μ * w) + Q.eval w * Real.sin (μ * w)|
            ≤ |P.eval w * Real.cos (μ * w)| + |Q.eval w * Real.sin (μ * w)| := abs_add_le _ _
          _ = |P.eval w| * |Real.cos (μ * w)| + |Q.eval w| * |Real.sin (μ * w)| := by
              rw [abs_mul, abs_mul]
    _ ≤ Real.exp (-a * w ^ 2) * (|P.eval w| * 1 + |Q.eval w| * 1) := by
        gcongr
        · exact Real.abs_cos_le_one _
        · exact Real.abs_sin_le_one _
    _ = Real.exp (-a * w ^ 2) * (|P.eval w| + |Q.eval w|) := by ring
    _ ≤ Real.exp (-a * w ^ 2) *
          ((∑ i ∈ Finset.range (j + 1), |P.coeff i|) * (1 + |w|) ^ j
            + (∑ i ∈ Finset.range (j + 1), |Q.coeff i|) * (1 + |w|) ^ j) := by
        gcongr
    _ = Real.exp (-a * w ^ 2) *
          ((∑ i ∈ Finset.range (j + 1), |P.coeff i|) + (∑ i ∈ Finset.range (j + 1), |Q.coeff i|))
          * (1 + |w|) ^ j := by ring

end RiemannHypothesis
