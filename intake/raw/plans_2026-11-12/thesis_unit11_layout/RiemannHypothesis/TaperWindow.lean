import RiemannHypothesis.KnifeConstruction
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# The explicit taper — an `x`-uniform replacement for `Payment.mirrorBump`

**H3d's confirmed wall** (`AnnihilatorAssembly.lean`, the sorry at
`exists_window_weilForm_neg_annihilator`): `Payment.mirrorBump` is built via
`ContDiffBump.apply`, whose underlying data is `someContDiffBumpBase ℝ :=

**CORRECTION 2026-09-04.** Any claim above that no concrete alternative to the opaque
`ContDiffBump` API exists in the package is FALSE:
`SpherePacking/ForMathlib/RadialSchwartz/Cutoff.lean:27` builds one from the same
`Real.smoothTransition` primitive this file uses, committed roughly two months earlier.
See `RHClose/PROOF-PATH.md`.
Nonempty.some hb.out` (`Mathlib/Analysis/Calculus/BumpFunction/Basic.lean`) —
an OPAQUE `Classical.choice` witness with no known derivative-magnitude bound
at any order, let alone one uniform as the window level `x → ∞` (equivalently
the transition ratio `R := rOut/rIn → 1⁺`, since the transition width is
pinned to `δ = 3/20` while `rIn = (log x)/2 → ∞`). This file builds a
DIFFERENT, concretely-defined taper from `Real.smoothTransition`
(`Mathlib/Analysis/SpecialFunctions/SmoothTransition.lean`, itself built from
`expNegInvGlue`, no `Classical.choice`) carrying EXPLICIT, `x`-independent
(indeed `L`-independent) derivative bounds at every order — piece (1) of
THE TAPER CAMPAIGN, the load-bearing foundation for pieces (2)–(4).

## Rebuild-rule audit

`Real.smoothTransition` (Mathlib, `SmoothTransition.lean`) supplies the four
qualitative facts (`zero_of_nonpos`, `one_of_one_le`, `nonneg`, `le_one`) and
`ContDiff` at every order, exactly the public interface `ContDiffBumpBase`
exposes for `Payment.mirrorBump` — but here the CONCRETE formula is visible,
so `Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas`'s one-dimensional
calculus (`iteratedDeriv_comp_const_mul`, `iteratedDeriv_comp_const_add`,
`iteratedDeriv_fun_mul` — the Leibniz rule stated DIRECTLY for `iteratedDeriv`
on a field, not merely `iteratedFDeriv`) turns qualitative smoothness into a
quantitative, `L`-uniform bound at every derivative order. No corpus
(Sphere-Packing-Lean) file was found carrying an analogous explicit-taper
construction (searched: `ContDiffBump`, `smoothTransition`, `bump function`,
`partition of unity`, `cutoff function` — the package's own bump-function use
is entirely through the same opaque `ContDiffBump` API, e.g.
`Dim8/MagicFunction/g/CohnElkies/*`; no concrete alternative construction).
The reduction this file stands on is `Real.smoothTransition` itself
(Mathlib) plus `IteratedDeriv/Lemmas.lean`'s one-dimensional calculus.
-/

namespace RiemannHypothesis

open Real

/-! ## The taper -/

/-- **The fixed transition width**: `δ = 3/20`, matching `Payment.mirrorBump`'s
own fixed width (`Payment.lean:68–83`, `δ = min(L/4, 3/20)`, which equals
`3/20` once `L ≥ 4·(3/20) = 3/5`, i.e. `x ≥ e^{3/5}` — the taper built here
is the SAME fixed-width design, made concrete). -/
noncomputable def taperδ : ℝ := 3 / 20

theorem taperδ_pos : (0 : ℝ) < taperδ := by unfold taperδ; norm_num

/-- The left factor: `Real.smoothTransition ((L/2 − w)/δ)`, `= 1` for
`w ≤ L/2 − δ`, `= 0` for `w ≥ L/2`. -/
noncomputable def taperFactor1 (L w : ℝ) : ℝ := Real.smoothTransition ((L / 2 - w) / taperδ)

/-- The right factor: `Real.smoothTransition ((L/2 + w)/δ)`, `= 1` for
`w ≥ −(L/2 − δ)`, `= 0` for `w ≤ −L/2`. -/
noncomputable def taperFactor2 (L w : ℝ) : ℝ := Real.smoothTransition ((L / 2 + w) / taperδ)

/-- **The explicit taper**: flat at `1` on `|w| ≤ L/2 − δ`, vanishing on
`|w| ≥ L/2`, transition width EXACTLY `δ = 3/20` on both sides — the concrete
replacement for `Payment.mirrorBump (x := exp L) _`. -/
noncomputable def taper (L w : ℝ) : ℝ := taperFactor1 L w * taperFactor2 L w

theorem taper_apply (L w : ℝ) : taper L w = taperFactor1 L w * taperFactor2 L w := rfl

/-! ## Smoothness -/

theorem taperFactor1_contDiff (L : ℝ) {n : ℕ∞} : ContDiff ℝ n (taperFactor1 L) := by
  unfold taperFactor1
  have haff : ContDiff ℝ n (fun w : ℝ => (L / 2 - w) / taperδ) := by fun_prop
  exact Real.smoothTransition.contDiff.comp haff

theorem taperFactor2_contDiff (L : ℝ) {n : ℕ∞} : ContDiff ℝ n (taperFactor2 L) := by
  unfold taperFactor2
  have haff : ContDiff ℝ n (fun w : ℝ => (L / 2 + w) / taperδ) := by fun_prop
  exact Real.smoothTransition.contDiff.comp haff

theorem taper_contDiff (L : ℝ) {n : ℕ∞} : ContDiff ℝ n (taper L) :=
  (taperFactor1_contDiff L).mul (taperFactor2_contDiff L)

/-! ## Evenness -/

theorem taper_even (L w : ℝ) : taper L (-w) = taper L w := by
  unfold taper taperFactor1 taperFactor2
  have e1 : (L / 2 - -w) / taperδ = (L / 2 + w) / taperδ := by ring
  have e2 : (L / 2 + -w) / taperδ = (L / 2 - w) / taperδ := by ring
  rw [e1, e2, mul_comm]

/-! ## Eq-one on the flat core -/

theorem taper_eq_one (L w : ℝ) (h : |w| ≤ L / 2 - taperδ) : taper L w = 1 := by
  have hw1 : w ≤ L / 2 - taperδ := (abs_le.mp h).2
  have hw2 : -(L / 2 - taperδ) ≤ w := (abs_le.mp h).1
  unfold taper taperFactor1 taperFactor2
  have h1 : (1 : ℝ) ≤ (L / 2 - w) / taperδ := by
    rw [le_div_iff₀ taperδ_pos]; linarith
  have h2 : (1 : ℝ) ≤ (L / 2 + w) / taperδ := by
    rw [le_div_iff₀ taperδ_pos]; linarith
  rw [Real.smoothTransition.one_of_one_le h1, Real.smoothTransition.one_of_one_le h2, mul_one]

/-! ## Support: vanishes beyond `L/2` -/

theorem taper_support (L w : ℝ) (h : L / 2 < |w|) : taper L w = 0 := by
  unfold taper taperFactor1 taperFactor2
  rw [lt_abs] at h
  rcases h with h | h
  · have h1 : (L / 2 - w) / taperδ ≤ 0 := by
      apply div_nonpos_of_nonpos_of_nonneg _ taperδ_pos.le
      linarith
    rw [Real.smoothTransition.zero_of_nonpos h1, zero_mul]
  · have h2 : (L / 2 + w) / taperδ ≤ 0 := by
      apply div_nonpos_of_nonpos_of_nonneg _ taperδ_pos.le
      linarith
    rw [Real.smoothTransition.zero_of_nonpos h2, mul_zero]

/-! ## Range -/

theorem taper_nonneg (L w : ℝ) : 0 ≤ taper L w :=
  mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)

theorem taper_le_one (L w : ℝ) : taper L w ≤ 1 := by
  have h1 := Real.smoothTransition.le_one ((L / 2 - w) / taperδ)
  have h2 := Real.smoothTransition.le_one ((L / 2 + w) / taperδ)
  have h2' := Real.smoothTransition.nonneg ((L / 2 + w) / taperδ)
  calc taperFactor1 L w * taperFactor2 L w ≤ 1 * 1 := mul_le_mul h1 h2 h2' zero_le_one
    _ = 1 := by ring

/-! ## The `x`-uniform derivative bounds — THE WHOLE POINT

`Real.smoothTransition` is constant (`0` resp. `1`) outside `[0,1]`, so every
derivative of order `≥ 1` vanishes there; continuity on the compact `[0,1]`
then gives a bound at every order, with NO dependence on the evaluation
point. Composing with the FIXED affine maps `w ↦ (L/2 ∓ w)/δ` (chain rule,
`iteratedDeriv_comp_const_mul`/`_comp_const_add`) multiplies this bound by
the FIXED constant `(1/δ)^n` — no `L`-dependence enters, because `δ` is
fixed, unlike `Payment.mirrorBump`'s underlying `ContDiffBumpBase`, whose
public interface carries no such bound at any order. -/

/-- **`Real.smoothTransition`'s own derivatives are bounded, uniformly in the
evaluation point, at every order.** Route: `smoothTransition` is constant
outside `[0,1]` (`zero_of_nonpos`/`one_of_one_le`), so `iteratedDeriv n`
(`n ≥ 1`) vanishes on the open sets `Iio 0`/`Ioi 1`
(`Set.EqOn.iteratedDeriv_of_isOpen` + `iteratedDeriv_const`); continuity of
`iteratedDeriv n smoothTransition` (`ContDiff.continuous_iteratedDeriv`) on
the compact `Icc 0 1` then gives a global bound
(`IsCompact.exists_bound_of_continuousOn`). The `n = 0` case is `nonneg`/
`le_one` directly. -/
theorem smoothTransition_iteratedDeriv_bounded (n : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t : ℝ, |iteratedDeriv n Real.smoothTransition t| ≤ B := by
  rcases Nat.eq_zero_or_pos n with hn0 | hnpos
  · subst hn0
    refine ⟨1, zero_le_one, fun t => ?_⟩
    rw [iteratedDeriv_zero, abs_le]
    exact ⟨by linarith [Real.smoothTransition.nonneg t], Real.smoothTransition.le_one t⟩
  · have hzero_left : Set.EqOn (iteratedDeriv n Real.smoothTransition) (fun _ => 0) (Set.Iio 0) := by
      have heq : Set.EqOn Real.smoothTransition (fun _ => (0 : ℝ)) (Set.Iio 0) :=
        fun t ht => Real.smoothTransition.zero_of_nonpos (le_of_lt ht)
      have hderiv := heq.iteratedDeriv_of_isOpen isOpen_Iio n
      intro t ht
      rw [hderiv ht, iteratedDeriv_const]
      simp [hnpos.ne']
    have hzero_right : Set.EqOn (iteratedDeriv n Real.smoothTransition) (fun _ => 0) (Set.Ioi 1) := by
      have heq : Set.EqOn Real.smoothTransition (fun _ => (1 : ℝ)) (Set.Ioi 1) :=
        fun t ht => Real.smoothTransition.one_of_one_le (le_of_lt ht)
      have hderiv := heq.iteratedDeriv_of_isOpen isOpen_Ioi n
      intro t ht
      rw [hderiv ht, iteratedDeriv_const]
      simp [hnpos.ne']
    have hcont : Continuous (iteratedDeriv n Real.smoothTransition) :=
      (Real.smoothTransition.contDiff (n := ⊤)).continuous_iteratedDeriv n (by exact_mod_cast le_top)
    obtain ⟨M, hM⟩ := IsCompact.exists_bound_of_continuousOn (s := Set.Icc (0 : ℝ) 1)
      isCompact_Icc hcont.continuousOn
    have hM0 : 0 ≤ M := le_trans (norm_nonneg _) (hM 0 (by norm_num))
    refine ⟨M, hM0, fun t => ?_⟩
    rcases lt_or_ge t 0 with ht | ht
    · rw [hzero_left ht]; simpa using hM0
    rcases lt_or_ge 1 t with ht1 | ht1
    · rw [hzero_right ht1]; simpa using hM0
    · exact hM t ⟨ht, ht1⟩

/-- **Chain rule for `smoothTransition` under a fixed affine reparametrization**
`w ↦ c + b·w`: `iteratedDeriv n (fun w => T(c + b·w)) w = b^n · iteratedDeriv n
T (c + b·w)`. Built from `iteratedDeriv_comp_const_mul` (precompose by `b·`)
and `iteratedDeriv_comp_const_add` (precompose by `c+`), composed. -/
theorem smoothTransition_affine_iteratedDeriv (c b : ℝ) (n : ℕ) (w : ℝ) :
    iteratedDeriv n (fun w => Real.smoothTransition (c + b * w)) w
      = b ^ n * iteratedDeriv n Real.smoothTransition (c + b * w) := by
  have hS : ContDiff ℝ (n : ℕ∞) (fun u => Real.smoothTransition (c + u)) := by
    have h1 : ContDiff ℝ (n : ℕ∞) (fun u : ℝ => c + u) := contDiff_const.add contDiff_id
    exact (Real.smoothTransition.contDiff (n := (n : ℕ∞))).comp h1
  have hstep1 : iteratedDeriv n (fun w => (fun u => Real.smoothTransition (c + u)) (b * w)) w
      = b ^ n * iteratedDeriv n (fun u => Real.smoothTransition (c + u)) (b * w) :=
    congrFun (iteratedDeriv_comp_const_mul hS b) w
  have hstep2 : iteratedDeriv n (fun u => Real.smoothTransition (c + u)) (b * w)
      = iteratedDeriv n Real.smoothTransition (c + b * w) :=
    congrFun (iteratedDeriv_comp_const_add n Real.smoothTransition c) (b * w)
  rw [← hstep2]
  exact hstep1

theorem taperFactor1_iteratedDeriv (L : ℝ) (n : ℕ) (w : ℝ) :
    iteratedDeriv n (taperFactor1 L) w
      = (-(1 / taperδ)) ^ n * iteratedDeriv n Real.smoothTransition ((L / 2 - w) / taperδ) := by
  unfold taperFactor1
  have heq : (fun w => Real.smoothTransition ((L / 2 - w) / taperδ))
      = (fun w => Real.smoothTransition ((L / (2 * taperδ)) + (-(1 / taperδ)) * w)) := by
    funext w; congr 1; ring
  rw [heq, smoothTransition_affine_iteratedDeriv]
  congr 2
  ring

theorem taperFactor2_iteratedDeriv (L : ℝ) (n : ℕ) (w : ℝ) :
    iteratedDeriv n (taperFactor2 L) w
      = (1 / taperδ) ^ n * iteratedDeriv n Real.smoothTransition ((L / 2 + w) / taperδ) := by
  unfold taperFactor2
  have heq : (fun w => Real.smoothTransition ((L / 2 + w) / taperδ))
      = (fun w => Real.smoothTransition ((L / (2 * taperδ)) + (1 / taperδ) * w)) := by
    funext w; congr 1; ring
  rw [heq, smoothTransition_affine_iteratedDeriv]
  congr 2
  ring

/-- **`taperFactor1`'s derivatives are bounded, uniformly in `L` and `w`.** -/
theorem taperFactor1_iteratedDeriv_bounded (n : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ L w : ℝ, ‖iteratedDeriv n (taperFactor1 L) w‖ ≤ M := by
  obtain ⟨B, hB0, hB⟩ := smoothTransition_iteratedDeriv_bounded n
  have hδnn : (0 : ℝ) ≤ 1 / taperδ := le_of_lt (div_pos one_pos taperδ_pos)
  refine ⟨(1 / taperδ) ^ n * B, mul_nonneg (pow_nonneg hδnn n) hB0, fun L w => ?_⟩
  rw [taperFactor1_iteratedDeriv, Real.norm_eq_abs, abs_mul]
  have hbabs : |(-(1 / taperδ)) ^ n| = (1 / taperδ) ^ n := by
    rw [abs_pow, abs_neg, abs_of_pos (div_pos one_pos taperδ_pos)]
  rw [hbabs]
  exact mul_le_mul_of_nonneg_left (hB _) (pow_nonneg hδnn n)

/-- **`taperFactor2`'s derivatives are bounded, uniformly in `L` and `w`.** -/
theorem taperFactor2_iteratedDeriv_bounded (n : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ L w : ℝ, ‖iteratedDeriv n (taperFactor2 L) w‖ ≤ M := by
  obtain ⟨B, hB0, hB⟩ := smoothTransition_iteratedDeriv_bounded n
  have hδnn : (0 : ℝ) ≤ 1 / taperδ := le_of_lt (div_pos one_pos taperδ_pos)
  refine ⟨(1 / taperδ) ^ n * B, mul_nonneg (pow_nonneg hδnn n) hB0, fun L w => ?_⟩
  rw [taperFactor2_iteratedDeriv, Real.norm_eq_abs, abs_mul]
  have hbabs : |(1 / taperδ) ^ n| = (1 / taperδ) ^ n := by
    rw [abs_pow, abs_of_pos (div_pos one_pos taperδ_pos)]
  rw [hbabs]
  exact mul_le_mul_of_nonneg_left (hB _) (pow_nonneg hδnn n)

/-- **THE `x`-UNIFORM DERIVATIVE BOUND (the campaign's foundation).** Every
derivative of `taper L` is bounded by a constant depending on the order `n`
ALONE — no dependence on `L` (hence none on the window level `x = exp L`) or
on the evaluation point `w`. Leibniz (`iteratedDeriv_fun_mul`, the product
rule stated directly for `iteratedDeriv`) plus the two factor bounds above. -/
theorem taper_iteratedDeriv_bounded (n : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ L w : ℝ, ‖iteratedDeriv n (taper L) w‖ ≤ M := by
  choose B hB0 hB using smoothTransition_iteratedDeriv_bounded
  set M : ℝ := ∑ i ∈ Finset.range (n + 1),
      (n.choose i : ℝ) * ((1 / taperδ) ^ i * B i) * ((1 / taperδ) ^ (n - i) * B (n - i))
    with hMdef
  have hδnn : (0 : ℝ) ≤ 1 / taperδ := le_of_lt (div_pos one_pos taperδ_pos)
  have hM0 : 0 ≤ M := by
    apply Finset.sum_nonneg
    intro i _
    have h1 : (0 : ℝ) ≤ (1 / taperδ) ^ i * B i := mul_nonneg (pow_nonneg hδnn i) (hB0 i)
    have h2 : (0 : ℝ) ≤ (1 / taperδ) ^ (n - i) * B (n - i) :=
      mul_nonneg (pow_nonneg hδnn (n - i)) (hB0 (n - i))
    have h3 : (0 : ℝ) ≤ (n.choose i : ℝ) := Nat.cast_nonneg _
    exact mul_nonneg (mul_nonneg h3 h1) h2
  refine ⟨M, hM0, fun L w => ?_⟩
  have hmul : iteratedDeriv n (taper L) w
      = ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * iteratedDeriv i (taperFactor1 L) w
          * iteratedDeriv (n - i) (taperFactor2 L) w :=
    iteratedDeriv_fun_mul (taperFactor1_contDiff L).contDiffAt (taperFactor2_contDiff L).contDiffAt
  rw [hmul]
  refine le_trans (norm_sum_le _ _) ?_
  rw [hMdef]
  apply Finset.sum_le_sum
  intro i _
  have e1 : ‖(n.choose i : ℝ) * iteratedDeriv i (taperFactor1 L) w
      * iteratedDeriv (n - i) (taperFactor2 L) w‖
      = (n.choose i : ℝ) * ‖iteratedDeriv i (taperFactor1 L) w‖
        * ‖iteratedDeriv (n - i) (taperFactor2 L) w‖ := by
    rw [norm_mul, norm_mul, Real.norm_natCast]
  rw [e1]
  have hf1 : ‖iteratedDeriv i (taperFactor1 L) w‖ ≤ (1 / taperδ) ^ i * B i := by
    rw [taperFactor1_iteratedDeriv, Real.norm_eq_abs, abs_mul]
    have hbabs : |(-(1 / taperδ)) ^ i| = (1 / taperδ) ^ i := by
      rw [abs_pow, abs_neg, abs_of_pos (div_pos one_pos taperδ_pos)]
    rw [hbabs]
    exact mul_le_mul_of_nonneg_left (hB i _) (pow_nonneg hδnn i)
  have hf2 : ‖iteratedDeriv (n - i) (taperFactor2 L) w‖ ≤ (1 / taperδ) ^ (n - i) * B (n - i) := by
    rw [taperFactor2_iteratedDeriv, Real.norm_eq_abs, abs_mul]
    have hbabs : |(1 / taperδ) ^ (n - i)| = (1 / taperδ) ^ (n - i) := by
      rw [abs_pow, abs_of_pos (div_pos one_pos taperδ_pos)]
    rw [hbabs]
    exact mul_le_mul_of_nonneg_left (hB (n - i) _) (pow_nonneg hδnn (n - i))
  have hnn : (0 : ℝ) ≤ (n.choose i : ℝ) := Nat.cast_nonneg _
  calc (n.choose i : ℝ) * ‖iteratedDeriv i (taperFactor1 L) w‖
        * ‖iteratedDeriv (n - i) (taperFactor2 L) w‖
      ≤ (n.choose i : ℝ) * ((1 / taperδ) ^ i * B i) * ‖iteratedDeriv (n - i) (taperFactor2 L) w‖ := by
        gcongr
    _ ≤ (n.choose i : ℝ) * ((1 / taperδ) ^ i * B i) * ((1 / taperδ) ^ (n - i) * B (n - i)) := by
        gcongr
        exact mul_nonneg hnn (mul_nonneg (pow_nonneg hδnn i) (hB0 i))

/-! ## The taper window family (piece (2)) — the `Payment.mirrorBump`-free
resonant window, replacing `KnifeConstruction.detunedWindow`'s cutoff factor
by `taper` throughout. Mirrors `KnifeConstruction.detunedWindow`/
`detunedWindow_isWindow` verbatim, factor for factor. -/

/-- **The taper window**: the resonant family `cosGaussWin a μ` cut by the
EXPLICIT taper at level `x` (`L := log x`), replacing `Payment.mirrorBump`. -/
noncomputable def taperWindow (a μ x : ℝ) (_hx : 1 < x) : ℝ → ℝ :=
  fun w => cosGaussWin a μ w * taper (Real.log x) w

theorem taperWindow_apply (a μ x : ℝ) (hx : 1 < x) (w : ℝ) :
    taperWindow a μ x hx w = cosGaussWin a μ w * taper (Real.log x) w := rfl

/-- **The taper window is a genuine window**, at every `(a, μ, x)` — the same
smoothness/evenness/support argument as `KnifeConstruction.detunedWindow_
isWindow`, with `taper`'s own smoothness/evenness/support (proved above from
`Real.smoothTransition` directly, no `ContDiffBump` opacity) standing in for
`Payment.mirrorBump`'s. -/
theorem isWindow_taperWindow (a μ x : ℝ) (hx : 1 < x) :
    IsWindow x (taperWindow a μ x hx) := by
  have hg0_contDiff : ContDiff ℝ (⊤ : ℕ∞) (cosGaussWin a μ) := by
    show ContDiff ℝ (⊤ : ℕ∞) (fun w => Real.exp (-a * w ^ 2) * Real.cos (μ * w))
    exact (Real.contDiff_exp.comp (contDiff_const.mul (contDiff_id.pow 2))).mul
      (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))
  have hg0_even : ∀ w, cosGaussWin a μ (-w) = cosGaussWin a μ w := by
    intro w
    rw [cosGaussWin_apply, cosGaussWin_apply, neg_sq, show μ * (-w) = -(μ * w) from by ring,
      Real.cos_neg]
  refine ⟨?_, ?_, ?_⟩
  · show ContDiff ℝ (⊤ : ℕ∞) (fun w => cosGaussWin a μ w * taper (Real.log x) w)
    exact hg0_contDiff.mul (taper_contDiff (Real.log x))
  · intro w
    rw [taperWindow_apply, taperWindow_apply, taper_even (Real.log x) w, hg0_even w]
  · intro w hw
    rw [taperWindow_apply]
    have hz : taper (Real.log x) w = 0 := taper_support (Real.log x) w hw
    rw [hz, mul_zero]

end RiemannHypothesis
