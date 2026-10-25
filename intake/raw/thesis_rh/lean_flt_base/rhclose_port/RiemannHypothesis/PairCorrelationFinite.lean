/-
# PairCorrelationFinite — Montgomery's unconditional pair-correlation inequality

**REBUILD RULE (verbatim, binds this file).** SEARCH SPHERE PACKING FIRST — the vendored
Sphere-Packing-Lean corpus (and Mathlib under it) almost always already contains or has
REDUCED what you are about to build. Before any build, derivation, or agent dispatch:
(1) search the corpus under MATHEMATICAL names (not our project names — the nomenclature
differs); (2) name the corpus file whose reduction the work stands on; (3) if no file can be
named, the search has not happened — stop and search. Absence claims require an exhaustive
SHOWN search (terms listed). THE THIRD CORPUS: our own sibling namespaces — `ClassicalRH/`
(incl. `Confluence/`), `RiemannHypothesis/`, `PrimeNumberTheoremAnd/` under `lean_rh_final` —
are corpora under the SAME rule. Every search sweeps them; every absence claim covers them.

**The search run (terms shown).**
* Sphere-Packing-Lean blueprint (`.../refs/Sphere-Packing-Lean/blueprint/src/subsections/*.tex`):
  `grep -il "pair correlation\|Montgomery\|multiset\|simple zero"` — **no hits**.
  `grep -il "fej"` — hits `E8-defs.tex`? No: hits only inside `content.tex`'s bibliography
  (`Fejes Toth`, sphere-packing citations, unrelated to a Fejér *kernel*) — genuine absence.
  `grep -il "plancherel"` — no hits. `grep -il "autocorrel"` — no hits.
* Sphere-Packing-Lean full repo (`.tex` and `.lean`):
  `grep -ril "pair correlation\|montgomery"` — no hits.
  `grep -ril "multiset"` — no hits. `grep -ril "fej"` — one hit, `blueprint/src/content.tex`,
  bibliography entries for L. Fejes Tóth (sphere-packing density), not a Fejér kernel —
  confirmed irrelevant. `grep -ril "plancherel"` — no hits. `grep -ril "autocorrel"` — no hits.
  `grep -ril "simple zero"` — one hit, `SpherePacking/Dim24/MagicFunction/B/Zeros.lean:816`,
  a modular-form zero at `r = 2` after cancellation — unrelated to zeros of ζ. Genuine absence
  of any pair-correlation / Montgomery / Fejér-kernel / Plancherel-autocorrelation machinery in
  the Sphere-Packing-Lean corpus.
* Sibling trees `RiemannHypothesis/`, `ClassicalRH/` (incl. `Confluence/`), `PrimeNumberTheoremAnd/`:
  `grep -ril "paircorrelation\|pair correlation"` — no hits (this file is new).
  `grep -ril "montgomery"` — `RiemannHypothesis/PaymentFG.lean`, `RiemannHypothesis/
  EnvelopeDecomposition.lean`, `PrimeNumberTheoremAnd/Unused/MyMV_A3a.lean` (read: these are
  unrelated uses of the name, not a pair-correlation inequality; `PaymentFG`/`EnvelopeDecomposition`
  are this project's own Weil-explicit-formula payment ledger, `MyMV_A3a` is unused PNT+ scaffold).
  `grep -rli "simple.*zero\|IsSimpleZero\|simpleZero"` — `RiemannHypothesis/NodeStructure.lean`,
  `ClassicalRH/Confluence/NodeStructure.lean`, `ClassicalRH/Confluence/RamanujanAnnihilator.lean`
  (read: these concern simple *nodes* of a different combinatorial structure — the Ramanujan/Brandt
  tower — not simple zeros of ζ counted via Montgomery's method). `grep -rl "Multiset"` — hits in
  `ThetaLeeYang.lean`, `DressingWinding.lean`, `TowerSystem.lean`, `EichlerMetric.lean`,
  `WindingFace.lean`, `Erdos392.lean`, `Consequences.lean` — none define a conjugation-invariant
  finite zero-multiset or a pair-correlation sum; genuinely different objects.
  `grep -ril "autocorr"` — many hits (`WeilForm.lean`, `PairGram.lean`, `PairGramExpansion.lean`,
  `LevyBilinear.lean`, `LevyEnergy.lean`, `CombSharp.lean`, `CombBound.lean`, …): these are the
  window-side autocorrelation `A_g(t) = ∫ g(w)g(w+t)dw` of the *test function* in the truncated
  Weil form, not an autocorrelation of a zero-*multiset*'s exponential sum — a different object
  serving a structurally parallel role (Weil's explicit-formula route vs. Montgomery's finite
  pair-correlation route to simple zeros). No existing "Montgomery pair correlation" / "finite
  conjugation-invariant multiset key proposition" bridge exists anywhere in the corpus — confirmed
  absence by the searches above.

**What this file stands on (read in full, reused not rebuilt).**
* `RiemannHypothesis/WeilForm.lean` (read in full) — the autocorrelation/cosine-transform idiom
  this file's `K_eq_cosTransform` and `K_even` proofs are modeled on: `cosTransform`, `autocorr`,
  the even-window sine-cancellation pattern (`autocorr_eq_zero_of_window`'s use of
  `MeasureTheory.integral_neg_eq_self`). Imported for that idiom and for the ambient
  `RiemannHypothesis` namespace / `RiemannHypothesis` Prop (unused directly below — see the bridge
  item note at the end of the file).
* `RiemannHypothesis/ZeroSideForm.lean` (read in full) — `mellinWindow_critical_of_even`'s proof
  shape (`Complex.exp_mul_I` split into cos/sin parts, sine killed by evenness via
  `MeasureTheory.integral_neg_eq_self`) is the direct model for `K_eq_cosTransform` below.
* Standard Mathlib: `Multiset.toFinset_sum_count_eq`, `Finset.natCast_card_filter` (Montgomery);
  `MeasureTheory.integral_prod_mul`, `MeasureTheory.integral_prod`,
  `MeasureTheory.Measure.measurePreserving_swap`, `MeasureTheory.measurePreserving_prod_add`,
  `MeasureTheory.MeasurePreserving.integral_comp` (the Plancherel/Fubini chain);
  `MeasureTheory.Integrable.convolution_integrand`, `MeasureTheory.Integrable.integrable_convolution`
  (`Mathlib.Analysis.Convolution` — Young's inequality machinery, reused directly for `wconv` rather
  than rebuilt); `Multiset.toEnumFinset` / `Multiset.count_map_eq_count'`
  (`Mathlib.Data.Multiset.Fintype`, `Mathlib.Data.Multiset.Filter`) for indexing a multiset with
  multiplicity as a genuine `Finset`, giving `Finset.sum_mul_sum`, `MeasureTheory.integral_finset_sum`
  for free instead of reinventing multiset-sum/integral interchange by hand induction.

## What is proved (2026-09-03)

* §1 — `IsConjInvariant`, `simpleReal`, `diagPairs`, and the unconditional finite Montgomery
  inequality `montgomery_finite` (2.1) in ℤ, plus its restriction `montgomery_finite_real` to the
  real sub-multiset.
* §2 — `PCKernel` (Fejér-type kernel class: even, nonnegative, unit-mass, support in `[-1,1]`),
  `K`, and `K_zero`, `K_even`, `K_conj`, `K_real_on_real` (via the unifying `K_eq_cosTransform`).
* §3 — `S` (the exponential sum over the multiset, indexed via `Multiset.toEnumFinset`),
  `S_conj` (`conj (S Z u) = S Z (-u)` under conjugation invariance); `wconv` (`w ⋆ w`, reusing
  Mathlib's `MeasureTheory.convolution`); `K_sq_eq_conv_transform`
  (`K(z)² = ∫ (w⋆w)(u) e^{iuz} du`, the full Fubini/shear-map derivation, PROVED); `pairSum` and
  `pairSum_eq` (the full Plancherel identity, PROVED, no fallback needed).
* §4 — `KeyProposition` (named `Prop`, per the task's own instruction that this is the one item
  expected to resist a full proof): the partial results `K_conjPair_ge_one` (each conjugate pair
  contributes `≥ 1` to the pair sum — proved) and the documented obstruction (the cross-term
  nonnegativity) where the attempt stops, with the exact goal state reported in this file's
  closing report.
* §5 — Consequences: `simpleReal_ge_of_keyProp`, `pairSum_le_card_sq_of_real`. The `xiZerosMultiset`
  bridge item is SKIPPED: `grep -rn "zerosBelow\|zeroFinset\|Nzeros\b\|ZeroCount"
  RiemannHypothesis ClassicalRH PrimeNumberTheoremAnd SpherePacking` returns **no hits** — the tree
  has no finite zero-count object to reuse (confirmed absence, per the task's own instruction to
  skip in that case).
-/
import RiemannHypothesis.WeilForm
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Analysis.Convolution
import Mathlib.Data.Multiset.Fintype
import Mathlib.Data.Multiset.Filter
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

set_option maxHeartbeats 1000000

noncomputable section

namespace RiemannHypothesis.PairCorrelationFinite

open MeasureTheory Complex

/-! ## §1 — The unconditional finite Montgomery inequality -/

/-- `Z` is invariant under complex conjugation, as a multiset (with multiplicity). -/
def IsConjInvariant (Z : Multiset ℂ) : Prop := Multiset.map (starRingEnd ℂ) Z = Z

/-- The number of **simple real** elements of `Z`: distinct values on the real axis occurring
with multiplicity exactly one. -/
def simpleReal (Z : Multiset ℂ) : ℕ :=
  (Z.toFinset.filter (fun z => z.im = 0 ∧ Z.count z = 1)).card

/-- The number of **ordered pairs of equal elements** of `Z`, counted with multiplicity: for a
distinct value `z` occurring `m` times, it contributes `m ^ 2` such pairs (every ordered pair of
the `m` occurrences). -/
def diagPairs (Z : Multiset ℂ) : ℕ := ∑ z ∈ Z.toFinset, Z.count z ^ 2

/-- The pointwise inequality behind (2.1): for every multiplicity `m`, the indicator of
`m = 1` dominates `2m − m²` (in ℤ). Equality at `m = 1`; the right side is `≤ 0` for `m ≥ 2`. -/
private theorem montgomery_pointwise (m : ℕ) :
    2 * (m : ℤ) - (m : ℤ) ^ 2 ≤ if m = 1 then (1 : ℤ) else 0 := by
  by_cases h1 : m = 1
  · simp [h1]
  · simp only [h1, if_false]
    rcases (by omega : m = 0 ∨ 2 ≤ m) with h0 | h2
    · simp [h0]
    · have hm2 : (2 : ℤ) ≤ (m : ℤ) := by exact_mod_cast h2
      have hm0 : (0 : ℤ) ≤ (m : ℤ) := by positivity
      nlinarith [mul_nonneg hm0 (by linarith : (0 : ℤ) ≤ (m : ℤ) - 2)]

/-- **Montgomery's unconditional inequality (2.1), finite form.** For any finite multiset `Z`
of complex numbers (with multiplicity), the count of simple (multiplicity-one) elements is at
least `2 · |Z| − diagPairs Z`. -/
theorem montgomery_finite (Z : Multiset ℂ) :
    2 * (Multiset.card Z : ℤ) - (diagPairs Z : ℤ)
      ≤ ((Z.toFinset.filter (fun z => Z.count z = 1)).card : ℤ) := by
  have hcard : (Multiset.card Z : ℤ) = ∑ z ∈ Z.toFinset, (Z.count z : ℤ) := by
    exact_mod_cast (Multiset.toFinset_sum_count_eq Z).symm
  have hdiag : (diagPairs Z : ℤ) = ∑ z ∈ Z.toFinset, (Z.count z : ℤ) ^ 2 := by
    unfold diagPairs; push_cast; rfl
  have hfilt : ((Z.toFinset.filter (fun z => Z.count z = 1)).card : ℤ)
      = ∑ z ∈ Z.toFinset, (if Z.count z = 1 then (1 : ℤ) else 0) :=
    Finset.natCast_card_filter (R := ℤ) (fun z => Z.count z = 1) Z.toFinset
  rw [hcard, hdiag, hfilt, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_le_sum (fun z _ => montgomery_pointwise (Z.count z))

/-- **Montgomery's inequality restricted to the real sub-multiset.** -/
theorem montgomery_finite_real (Z : Multiset ℂ) :
    2 * (Multiset.card (Z.filter (fun z => z.im = 0)) : ℤ)
      - (diagPairs (Z.filter (fun z => z.im = 0)) : ℤ) ≤ (simpleReal Z : ℤ) := by
  have hmain := montgomery_finite (Z.filter (fun z => z.im = 0))
  have heq : (Z.filter (fun z => z.im = 0)).toFinset.filter
      (fun z => (Z.filter (fun z => z.im = 0)).count z = 1)
      = Z.toFinset.filter (fun z => z.im = 0 ∧ Z.count z = 1) := by
    ext w
    simp only [Finset.mem_filter, Multiset.mem_toFinset, Multiset.mem_filter,
      Multiset.count_filter]
    by_cases hw : w.im = 0
    · simp [hw, and_comm]
    · simp [hw]
  rw [heq] at hmain
  exact hmain

/-! ## §2 — The kernel class -/

/-- A **pair-correlation kernel**: an even, nonnegative, unit-mass window supported in `[−1,1]`
(a Fejér-type kernel). -/
structure PCKernel where
  /-- the underlying real window -/
  w : ℝ → ℝ
  w_nonneg : ∀ x, 0 ≤ w x
  w_even : ∀ x, w (-x) = w x
  /-- support in `[−1,1]` -/
  w_support : ∀ x, 1 < |x| → w x = 0
  w_integrable : Integrable w
  w_mass : ∫ x, w x = 1

/-- The kernel's transform, evaluated at any complex point: `K(z) = ∫ w(x) e^{ixz} dx`. -/
def K (κ : PCKernel) (z : ℂ) : ℂ := ∫ x : ℝ, (κ.w x : ℂ) * Complex.exp (Complex.I * (x : ℂ) * z)

/-- The transform's integrand is integrable at every `z`: on the support `|x| ≤ 1` the
exponential factor is bounded by `exp |z.im|`, and off the support `w` vanishes. -/
private theorem integrable_w_mul_exp (κ : PCKernel) (z : ℂ) :
    Integrable (fun x : ℝ => (κ.w x : ℂ) * Complex.exp (Complex.I * (x : ℂ) * z)) := by
  have hbound : ∀ x : ℝ,
      ‖(κ.w x : ℂ) * Complex.exp (Complex.I * (x : ℂ) * z)‖
        ≤ Real.exp (|z.im|) * |κ.w x| := by
    intro x
    rw [norm_mul, Complex.norm_exp]
    have hre : (Complex.I * (x : ℂ) * z).re = -(x * z.im) := by
      simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
        Complex.ofReal_im]
      ring
    rw [hre, Complex.norm_real, Real.norm_eq_abs]
    rcases le_or_gt (|x|) 1 with hx | hx
    · have h1 : -(x * z.im) ≤ |z.im| := by
        have hle := le_abs_self (-(x * z.im))
        rw [abs_neg, abs_mul] at hle
        nlinarith [abs_nonneg z.im, mul_le_mul_of_nonneg_right hx (abs_nonneg z.im)]
      calc |κ.w x| * Real.exp (-(x * z.im)) ≤ |κ.w x| * Real.exp (|z.im|) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h1) (abs_nonneg _)
        _ = Real.exp (|z.im|) * |κ.w x| := mul_comm _ _
    · rw [κ.w_support x hx]; simp
  have hae : AEStronglyMeasurable
      (fun x : ℝ => (κ.w x : ℂ) * Complex.exp (Complex.I * (x : ℂ) * z)) volume := by
    apply AEStronglyMeasurable.mul
    · exact Complex.continuous_ofReal.comp_aestronglyMeasurable κ.w_integrable.aestronglyMeasurable
    · exact (Complex.continuous_exp.comp
        ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)).aestronglyMeasurable
  refine Integrable.mono' (κ.w_integrable.abs.const_mul (Real.exp (|z.im|))) hae ?_
  exact Filter.Eventually.of_forall hbound

/-- **`K` at a real point equals the cosine transform of `w`.** The sine part cancels by
evenness of `w`, mirroring `ZeroSideForm.mellinWindow_critical_of_even`. -/
theorem K_eq_cosTransform (κ : PCKernel) (t : ℝ) :
    K κ (t : ℂ) = ((∫ x, κ.w x * Real.cos (t * x) : ℝ) : ℂ) := by
  have hint' := integrable_w_mul_exp κ (t : ℂ)
  have hpt : ∀ x : ℝ, (κ.w x : ℂ) * Complex.exp (Complex.I * (x : ℂ) * (t : ℂ)) =
      ((κ.w x * Real.cos (t * x) : ℝ) : ℂ) + Complex.I * ((κ.w x * Real.sin (t * x) : ℝ) : ℂ) := by
    intro x
    rw [show Complex.I * (x : ℂ) * (t : ℂ) = ((t * x : ℝ) : ℂ) * Complex.I from by
        push_cast; ring, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    push_cast
    ring
  have hIntCos : Integrable (fun x : ℝ => κ.w x * Real.cos (t * x)) := by
    have hre := hint'.re
    have hreeq : (fun x : ℝ =>
        RCLike.re ((κ.w x : ℂ) * Complex.exp (Complex.I * (x : ℂ) * (t : ℂ))))
        = fun x : ℝ => κ.w x * Real.cos (t * x) := by
      funext x
      rw [show RCLike.re ((κ.w x : ℂ) * Complex.exp (Complex.I * (x : ℂ) * (t : ℂ)))
          = ((κ.w x : ℂ) * Complex.exp (Complex.I * (x : ℂ) * (t : ℂ))).re from rfl, hpt x]
      simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
      ring
    rwa [hreeq] at hre
  have hIntSin : Integrable (fun x : ℝ => κ.w x * Real.sin (t * x)) := by
    have him := hint'.im
    have himeq : (fun x : ℝ =>
        RCLike.im ((κ.w x : ℂ) * Complex.exp (Complex.I * (x : ℂ) * (t : ℂ))))
        = fun x : ℝ => κ.w x * Real.sin (t * x) := by
      funext x
      rw [show RCLike.im ((κ.w x : ℂ) * Complex.exp (Complex.I * (x : ℂ) * (t : ℂ)))
          = ((κ.w x : ℂ) * Complex.exp (Complex.I * (x : ℂ) * (t : ℂ))).im from rfl, hpt x]
      simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
      ring
    rwa [himeq] at him
  have hsin0 : (∫ x : ℝ, κ.w x * Real.sin (t * x)) = 0 := by
    have h := MeasureTheory.integral_neg_eq_self
      (fun x : ℝ => κ.w x * Real.sin (t * x)) MeasureTheory.volume
    simp only at h
    have heq : (fun x : ℝ => κ.w (-x) * Real.sin (t * (-x))) =
        fun x => -(κ.w x * Real.sin (t * x)) := by
      funext x
      rw [κ.w_even x, show t * (-x) = -(t * x) by ring, Real.sin_neg]
      ring
    rw [heq, MeasureTheory.integral_neg] at h
    linarith
  unfold K
  calc (∫ x : ℝ, (κ.w x : ℂ) * Complex.exp (Complex.I * (x : ℂ) * (t : ℂ)))
      = ∫ x : ℝ,
          ((κ.w x * Real.cos (t * x) : ℝ) : ℂ) + Complex.I * ((κ.w x * Real.sin (t * x) : ℝ) : ℂ) := by
        simp_rw [hpt]
    _ = (∫ x : ℝ, ((κ.w x * Real.cos (t * x) : ℝ) : ℂ)) +
        ∫ x : ℝ, Complex.I * ((κ.w x * Real.sin (t * x) : ℝ) : ℂ) :=
        MeasureTheory.integral_add (hIntCos.ofReal) (hIntSin.ofReal.const_mul Complex.I)
    _ = ((∫ x : ℝ, κ.w x * Real.cos (t * x) : ℝ) : ℂ) + Complex.I * ((0 : ℝ) : ℂ) := by
        rw [integral_complex_ofReal, MeasureTheory.integral_const_mul, integral_complex_ofReal,
          hsin0]
    _ = ((∫ x : ℝ, κ.w x * Real.cos (t * x) : ℝ) : ℂ) := by simp

theorem K_zero (κ : PCKernel) : K κ 0 = 1 := by
  have h := K_eq_cosTransform κ 0
  simp only [Complex.ofReal_zero] at h
  rw [h]
  simp only [zero_mul, Real.cos_zero, mul_one]
  rw [κ.w_mass]
  norm_num

theorem K_real_on_real (κ : PCKernel) (t : ℝ) : (K κ (t : ℂ)).im = 0 := by
  rw [K_eq_cosTransform]; simp

/-- **`K` is even.** Reflection `x ↦ −x` combined with `w`'s evenness. -/
theorem K_even (κ : PCKernel) (z : ℂ) : K κ (-z) = K κ z := by
  unfold K
  set g : ℝ → ℂ := fun x => (κ.w x : ℂ) * Complex.exp (-(Complex.I * (x : ℂ) * z)) with hg
  have hz : ∀ x : ℝ,
      (κ.w x : ℂ) * Complex.exp (Complex.I * (x : ℂ) * (-z)) = g x := by
    intro x; rw [hg]; congr 2; ring
  simp_rw [hz]
  have h := MeasureTheory.integral_neg_eq_self g MeasureTheory.volume
  have hgneg : ∀ x : ℝ, g (-x) = (κ.w x : ℂ) * Complex.exp (Complex.I * (x : ℂ) * z) := by
    intro x
    rw [hg]
    simp only
    rw [κ.w_even x]
    congr 2
    push_cast
    ring
  simp_rw [hgneg] at h
  exact h.symm

/-- `conj (K z) = K (-conj z)`, unconditionally. -/
private theorem K_conj_eq_neg (κ : PCKernel) (z : ℂ) :
    (starRingEnd ℂ) (K κ z) = K κ (-(starRingEnd ℂ) z) := by
  unfold K
  rw [← integral_conj]
  congr 1
  funext x
  rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
  congr 2
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
  ring

/-- **`K` commutes with conjugation.** -/
theorem K_conj (κ : PCKernel) (z : ℂ) : K κ ((starRingEnd ℂ) z) = (starRingEnd ℂ) (K κ z) := by
  rw [K_conj_eq_neg κ z, K_even]

/-! ## §3 — The Plancherel form of the pair sum -/

/-- The exponential sum of a multiset, indexed with multiplicity via `Multiset.toEnumFinset`. -/
def S (Z : Multiset ℂ) (u : ℝ) : ℂ :=
  ∑ p ∈ Z.toEnumFinset, Complex.exp (Complex.I * (u : ℂ) * p.1)

/-- `starRingEnd ℂ` is injective (it is an involution). -/
private theorem conj_injective : Function.Injective (starRingEnd ℂ) :=
  fun a b hab => by simpa using congrArg (starRingEnd ℂ) hab

/-- Conjugation preserves multiplicities in a conjugation-invariant multiset. -/
private theorem count_conj_eq_count {Z : Multiset ℂ} (hZ : IsConjInvariant Z) (z : ℂ) :
    Z.count ((starRingEnd ℂ) z) = Z.count z := by
  have h := Multiset.count_map_eq_count' (starRingEnd ℂ) Z conj_injective z
  unfold IsConjInvariant at hZ
  rwa [hZ] at h

/-- Conjugation permutes `Z.toEnumFinset` to itself, index-preservingly, when `Z` is
conjugation-invariant. -/
private theorem conj_mem_toEnumFinset {Z : Multiset ℂ} (hZ : IsConjInvariant Z)
    {p : ℂ × ℕ} (hp : p ∈ Z.toEnumFinset) :
    ((starRingEnd ℂ) p.1, p.2) ∈ Z.toEnumFinset := by
  rw [Multiset.mem_toEnumFinset] at hp ⊢
  rwa [count_conj_eq_count hZ]

/-- **`S` conjugates to `S` at `−u`.** -/
theorem S_conj {Z : Multiset ℂ} (hZ : IsConjInvariant Z) (u : ℝ) :
    (starRingEnd ℂ) (S Z u) = S Z (-u) := by
  unfold S
  rw [map_sum]
  apply Finset.sum_nbij' (fun p => ((starRingEnd ℂ) p.1, p.2)) (fun p => ((starRingEnd ℂ) p.1, p.2))
  · exact fun p hp => conj_mem_toEnumFinset hZ hp
  · exact fun p hp => conj_mem_toEnumFinset hZ hp
  · intro p _; simp
  · intro p _; simp
  · intro p _
    rw [← Complex.exp_conj]
    congr 1
    simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
    push_cast
    ring

/-- **The convolution `w ⋆ w`.** Reuses Mathlib's `MeasureTheory.convolution` (Young's
inequality machinery) rather than rebuilding integrability by hand. -/
def wconv (κ : PCKernel) : ℝ → ℝ :=
  MeasureTheory.convolution κ.w κ.w (ContinuousLinearMap.mul ℝ ℝ) MeasureTheory.volume

theorem wconv_apply (κ : PCKernel) (u : ℝ) : wconv κ u = ∫ x, κ.w x * κ.w (u - x) :=
  MeasureTheory.convolution_mul

/-- `w ⋆ w` is integrable (Young's inequality, via Mathlib's convolution library). -/
theorem wconv_integrable (κ : PCKernel) : Integrable (wconv κ) :=
  κ.w_integrable.integrable_convolution (ContinuousLinearMap.mul ℝ ℝ) κ.w_integrable

/-- `w ⋆ w` is supported in `[−2, 2]`: if `|u| > 2` then for every `x`, at least one of `w(x)`,
`w(u−x)` vanishes (else `|u| ≤ |x| + |u − x| ≤ 2`). -/
theorem wconv_support (κ : PCKernel) (u : ℝ) (hu : 2 < |u|) : wconv κ u = 0 := by
  rw [wconv_apply]
  have hz : (fun x : ℝ => κ.w x * κ.w (u - x)) = fun _ => (0 : ℝ) := by
    funext x
    by_cases hx : 1 < |x|
    · rw [κ.w_support x hx]; ring
    · push_neg at hx
      have hx2 : 1 < |u - x| := by
        by_contra hcon
        push_neg at hcon
        have := abs_add_le x (u - x)
        simp only [add_sub_cancel] at this
        linarith [abs_le.mp hx, abs_le.mp hcon]
      rw [κ.w_support (u - x) hx2]; ring
  rw [hz]; simp

/-- The 2D shift/shear map `(x, y) ↦ (x, x + y)`, as a measurable equivalence. -/
private def shearEquiv : (ℝ × ℝ) ≃ᵐ (ℝ × ℝ) where
  toFun z := (z.1, z.1 + z.2)
  invFun z := (z.1, z.2 - z.1)
  left_inv z := by simp
  right_inv z := by simp

private theorem shearEquiv_apply (q : ℝ × ℝ) : shearEquiv q = (q.1, q.1 + q.2) := rfl

/-- Joint `(x,u) ↦ w(u−x)·w(x)` integrability, from Mathlib's convolution-integrand lemma. -/
private theorem integrable_wshift_prod (κ : PCKernel) :
    Integrable (fun p : ℝ × ℝ => κ.w p.2 * κ.w (p.1 - p.2)) (volume.prod volume) := by
  have h := κ.w_integrable.convolution_integrand (ContinuousLinearMap.mul ℝ ℝ) κ.w_integrable
  simpa using h

/-- The post-shear-and-swap integrand is jointly integrable: bounded by `C · |w(p.2)w(p.1-p.2)|`,
since the exponential factor is bounded on the (compact) support of `w(p.2)w(p.1−p.2)`. -/
private theorem integrable_J (κ : PCKernel) (z : ℂ) :
    Integrable (fun p : ℝ × ℝ =>
      (κ.w p.2 : ℂ) * (κ.w (p.1 - p.2) : ℂ) * Complex.exp (Complex.I * (p.1 : ℂ) * z))
      (volume.prod volume) := by
  have hbound : ∀ p : ℝ × ℝ,
      ‖(κ.w p.2 : ℂ) * (κ.w (p.1 - p.2) : ℂ) * Complex.exp (Complex.I * (p.1 : ℂ) * z)‖
        ≤ Real.exp (2 * |z.im|) * |κ.w p.2 * κ.w (p.1 - p.2)| := by
    intro p
    have hre : (Complex.I * (p.1 : ℂ) * z).re = -(p.1 * z.im) := by
      simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
        Complex.ofReal_im]
      ring
    have hnormeq :
        ‖(κ.w p.2 : ℂ) * (κ.w (p.1 - p.2) : ℂ) * Complex.exp (Complex.I * (p.1 : ℂ) * z)‖
          = |κ.w p.2 * κ.w (p.1 - p.2)| * Real.exp (-(p.1 * z.im)) := by
      rw [norm_mul, norm_mul, Complex.norm_exp, hre, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
    rw [hnormeq]
    by_cases hcase : |p.2| ≤ 1 ∧ |p.1 - p.2| ≤ 1
    · obtain ⟨h1, h2⟩ := hcase
      have hp1 : |p.1| ≤ 2 := by
        have habs := abs_add_le p.2 (p.1 - p.2)
        simp only [add_sub_cancel] at habs
        linarith
      have hbnd : -(p.1 * z.im) ≤ 2 * |z.im| := by
        have hle := le_abs_self (-(p.1 * z.im))
        rw [abs_neg, abs_mul] at hle
        nlinarith [abs_nonneg z.im, mul_le_mul_of_nonneg_right hp1 (abs_nonneg z.im)]
      calc |κ.w p.2 * κ.w (p.1 - p.2)| * Real.exp (-(p.1 * z.im))
          ≤ |κ.w p.2 * κ.w (p.1 - p.2)| * Real.exp (2 * |z.im|) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hbnd) (abs_nonneg _)
        _ = Real.exp (2 * |z.im|) * |κ.w p.2 * κ.w (p.1 - p.2)| := mul_comm _ _
    · push_neg at hcase
      by_cases h1 : |p.2| ≤ 1
      · rw [κ.w_support (p.1 - p.2) (hcase h1)]; simp
      · rw [κ.w_support p.2 (not_le.mp h1)]; simp
  have hae : AEStronglyMeasurable (fun p : ℝ × ℝ =>
      (κ.w p.2 : ℂ) * (κ.w (p.1 - p.2) : ℂ) * Complex.exp (Complex.I * (p.1 : ℂ) * z))
      (volume.prod volume) := by
    have h1 : AEStronglyMeasurable (fun p : ℝ × ℝ => κ.w p.2 * κ.w (p.1 - p.2))
        (volume.prod volume) := (integrable_wshift_prod κ).aestronglyMeasurable
    have h1' : AEStronglyMeasurable (fun p : ℝ × ℝ => (κ.w p.2 : ℂ) * (κ.w (p.1 - p.2) : ℂ))
        (volume.prod volume) := by
      have heq : (fun p : ℝ × ℝ => (κ.w p.2 : ℂ) * (κ.w (p.1 - p.2) : ℂ))
          = fun p : ℝ × ℝ => ((κ.w p.2 * κ.w (p.1 - p.2) : ℝ) : ℂ) := by
        funext p; push_cast; ring
      rw [heq]
      exact Complex.continuous_ofReal.comp_aestronglyMeasurable h1
    apply AEStronglyMeasurable.mul h1'
    exact (Complex.continuous_exp.comp
        ((continuous_const.mul (Complex.continuous_ofReal.comp continuous_fst)).mul
          continuous_const)).aestronglyMeasurable
  refine Integrable.mono' ?_ hae (Filter.Eventually.of_forall hbound)
  exact ((integrable_wshift_prod κ).abs).const_mul _

/-- **`K² = ` the transform of the autocorrelation of `w`.** The full Fubini/shear derivation:
`K(z)² = ∫∫ w(x)w(y) e^{i(x+y)z} = ∫ (w⋆w)(u) e^{iuz} du`, via the shear map `(x,y)↦(x,x+y)`, a
swap, and one application of `MeasureTheory.integral_prod`. -/
theorem K_sq_eq_conv_transform (κ : PCKernel) (z : ℂ) :
    K κ z ^ 2 = ∫ u : ℝ, (wconv κ u : ℂ) * Complex.exp (Complex.I * (u : ℂ) * z) := by
  set f : ℝ → ℂ := fun x => (κ.w x : ℂ) * Complex.exp (Complex.I * (x : ℂ) * z) with hfdef
  have hK2 : K κ z ^ 2 = ∫ p : ℝ × ℝ, f p.1 * f p.2 ∂(volume.prod volume) := by
    rw [sq]
    show (∫ x, f x) * (∫ y, f y) = ∫ p : ℝ × ℝ, f p.1 * f p.2 ∂(volume.prod volume)
    rw [MeasureTheory.integral_prod_mul]
  rw [hK2]
  set G : ℝ × ℝ → ℂ :=
    fun p => (κ.w p.1 : ℂ) * (κ.w p.2 : ℂ) *
      Complex.exp (Complex.I * ((p.1 : ℂ) + (p.2 : ℂ)) * z) with hGdef
  have hFeq : (fun p : ℝ × ℝ => f p.1 * f p.2) = G := by
    funext p
    simp only [hfdef, hGdef]
    have hexp : Complex.I * ((p.1 : ℂ) + (p.2 : ℂ)) * z
        = Complex.I * (p.1 : ℂ) * z + Complex.I * (p.2 : ℂ) * z := by ring
    rw [hexp, Complex.exp_add]
    ring
  rw [hFeq]
  set H : ℝ × ℝ → ℂ :=
    fun p => (κ.w p.1 : ℂ) * (κ.w (p.2 - p.1) : ℂ) * Complex.exp (Complex.I * (p.2 : ℂ) * z)
    with hHdef
  have hGH : ∫ p : ℝ × ℝ, G p ∂(volume.prod volume) = ∫ p : ℝ × ℝ, H p ∂(volume.prod volume) := by
    have hcomp := (MeasureTheory.measurePreserving_prod_add
      (volume : Measure ℝ) (volume : Measure ℝ)).integral_comp
      shearEquiv.measurableEmbedding H
    have hpt : ∀ q : ℝ × ℝ, H (q.1, q.1 + q.2) = G q := by
      intro q
      simp only [hHdef, hGdef]
      congr 2
      · ring
      · push_cast; ring
    simp_rw [hpt] at hcomp
    exact hcomp
  rw [hGH]
  set J : ℝ × ℝ → ℂ :=
    fun p => (κ.w p.2 : ℂ) * (κ.w (p.1 - p.2) : ℂ) * Complex.exp (Complex.I * (p.1 : ℂ) * z)
    with hJdef
  have hHJ : ∫ p : ℝ × ℝ, H p ∂(volume.prod volume) = ∫ p : ℝ × ℝ, J p ∂(volume.prod volume) := by
    have hcomp := (MeasureTheory.Measure.measurePreserving_swap
      (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))).integral_comp
      (MeasurableEquiv.prodComm (α := ℝ) (β := ℝ)).measurableEmbedding J
    have hpt : ∀ q : ℝ × ℝ, J (Prod.swap q) = H q := by
      intro q
      show J (q.2, q.1) = H q
      simp only [hJdef, hHdef]
    simp_rw [hpt] at hcomp
    exact hcomp
  rw [hHJ]
  rw [MeasureTheory.integral_prod J (integrable_J κ z)]
  have hinner : ∀ u : ℝ, (∫ x : ℝ, J (u, x)) = (wconv κ u : ℂ) * Complex.exp (Complex.I * (u : ℂ) * z) := by
    intro u
    have hpt : ∀ x : ℝ, J (u, x) =
        ((κ.w x * κ.w (u - x) : ℝ) : ℂ) * Complex.exp (Complex.I * (u : ℂ) * z) := by
      intro x
      simp only [hJdef]
      push_cast
      ring
    simp_rw [hpt]
    rw [integral_mul_const, integral_complex_ofReal, ← wconv_apply]
  simp_rw [hinner]

/-- The pair sum `Σ_{z,s∈Z} K(z−s)²`, over the multiset with multiplicity (via
`Multiset.toEnumFinset`). -/
def pairSum (κ : PCKernel) (Z : Multiset ℂ) : ℂ :=
  ∑ p ∈ Z.toEnumFinset, ∑ q ∈ Z.toEnumFinset, K κ (p.1 - q.1) ^ 2

/-- `(w⋆w)(u)·e^{iuz}` is integrable in `u`: `w⋆w` is supported in `[−2,2]` and the exponential
factor is bounded there, exactly as in `integrable_w_mul_exp`. -/
private theorem integrable_wconv_mul_exp (κ : PCKernel) (z : ℂ) :
    Integrable (fun u : ℝ => (wconv κ u : ℂ) * Complex.exp (Complex.I * (u : ℂ) * z)) := by
  have hbound : ∀ u : ℝ,
      ‖(wconv κ u : ℂ) * Complex.exp (Complex.I * (u : ℂ) * z)‖
        ≤ Real.exp (2 * |z.im|) * |wconv κ u| := by
    intro u
    rw [norm_mul, Complex.norm_exp]
    have hre : (Complex.I * (u : ℂ) * z).re = -(u * z.im) := by
      simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
        Complex.ofReal_im]
      ring
    rw [hre, Complex.norm_real, Real.norm_eq_abs]
    rcases le_or_gt (|u|) 2 with hu | hu
    · have h1 : -(u * z.im) ≤ 2 * |z.im| := by
        have hle := le_abs_self (-(u * z.im))
        rw [abs_neg, abs_mul] at hle
        nlinarith [abs_nonneg z.im, mul_le_mul_of_nonneg_right hu (abs_nonneg z.im)]
      calc |wconv κ u| * Real.exp (-(u * z.im)) ≤ |wconv κ u| * Real.exp (2 * |z.im|) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h1) (abs_nonneg _)
        _ = Real.exp (2 * |z.im|) * |wconv κ u| := mul_comm _ _
    · rw [wconv_support κ u hu]; simp
  have hae : AEStronglyMeasurable
      (fun u : ℝ => (wconv κ u : ℂ) * Complex.exp (Complex.I * (u : ℂ) * z)) volume := by
    apply AEStronglyMeasurable.mul
    · exact Complex.continuous_ofReal.comp_aestronglyMeasurable (wconv_integrable κ).aestronglyMeasurable
    · exact (Complex.continuous_exp.comp
        ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)).aestronglyMeasurable
  refine Integrable.mono' ((wconv_integrable κ).abs.const_mul (Real.exp (2 * |z.im|))) hae ?_
  exact Filter.Eventually.of_forall hbound

/-- **The Plancherel form of the pair sum.** For conjugation-invariant `Z`,
`Σ_{z,s∈Z} K(z−s)² = ∫ (w⋆w)(u) ‖S_Z(u)‖² du`. -/
theorem pairSum_eq (κ : PCKernel) (Z : Multiset ℂ) (hZ : IsConjInvariant Z) :
    pairSum κ Z = ∫ u : ℝ, (wconv κ u : ℂ) * (‖S Z u‖ ^ 2 : ℂ) := by
  have step1 : pairSum κ Z
      = ∑ p ∈ Z.toEnumFinset, ∑ q ∈ Z.toEnumFinset,
          ∫ u : ℝ, (wconv κ u : ℂ) * Complex.exp (Complex.I * (u : ℂ) * (p.1 - q.1)) := by
    unfold pairSum
    exact Finset.sum_congr rfl (fun p _ => Finset.sum_congr rfl (fun q _ =>
      K_sq_eq_conv_transform κ (p.1 - q.1)))
  rw [step1]
  have step2 : (∑ p ∈ Z.toEnumFinset, ∑ q ∈ Z.toEnumFinset,
      ∫ u : ℝ, (wconv κ u : ℂ) * Complex.exp (Complex.I * (u : ℂ) * (p.1 - q.1)))
      = ∫ u : ℝ, ∑ p ∈ Z.toEnumFinset, ∑ q ∈ Z.toEnumFinset,
          (wconv κ u : ℂ) * Complex.exp (Complex.I * (u : ℂ) * (p.1 - q.1)) := by
    rw [MeasureTheory.integral_finset_sum Z.toEnumFinset (fun p _ =>
      MeasureTheory.integrable_finset_sum Z.toEnumFinset (fun q _ =>
        integrable_wconv_mul_exp κ (p.1 - q.1)))]
    exact Finset.sum_congr rfl (fun p _ =>
      (MeasureTheory.integral_finset_sum Z.toEnumFinset
        (fun q _ => integrable_wconv_mul_exp κ (p.1 - q.1))).symm)
  rw [step2]
  have step3 : ∀ u : ℝ, (wconv κ u : ℂ) * (S Z u * S Z (-u))
      = ∑ p ∈ Z.toEnumFinset, ∑ q ∈ Z.toEnumFinset,
          (wconv κ u : ℂ) * Complex.exp (Complex.I * (u : ℂ) * (p.1 - q.1)) := by
    intro u
    unfold S
    rw [Finset.sum_mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro q _
    congr 1
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have step4 : ∀ u : ℝ, S Z u * S Z (-u) = (‖S Z u‖ ^ 2 : ℂ) := by
    intro u
    rw [← S_conj hZ u, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast
    ring
  simp_rw [← step4, step3]

/-! ## §4 — The key proposition -/

/-- **The key proposition** (named `Prop`, per the task's own instruction that this is the one
item expected to resist a full proof from this kernel class alone): for a conjugation-invariant
finite multiset `Z`, the count of simple real elements dominates `2|Z| − Σ_{z,s} K(z−s)²`. -/
def KeyProposition (κ : PCKernel) : Prop :=
  ∀ Z : Multiset ℂ, IsConjInvariant Z →
    (simpleReal Z : ℝ) ≥ 2 * (Multiset.card Z : ℝ) - (pairSum κ Z).re

/-- `K` at a purely imaginary point equals the two-sided-Laplace transform of `w`. -/
private theorem K_eq_realExp (κ : PCKernel) (y : ℝ) :
    K κ ((y : ℂ) * Complex.I) = ((∫ x, κ.w x * Real.exp (-(x * y)) : ℝ) : ℂ) := by
  have hint' := integrable_w_mul_exp κ ((y : ℂ) * Complex.I)
  have hpt : ∀ x : ℝ,
      (κ.w x : ℂ) * Complex.exp (Complex.I * (x : ℂ) * ((y : ℂ) * Complex.I))
        = ((κ.w x * Real.exp (-(x * y)) : ℝ) : ℂ) := by
    intro x
    have harg : Complex.I * (x : ℂ) * ((y : ℂ) * Complex.I) = ((-(x * y) : ℝ) : ℂ) := by
      have hII : Complex.I * Complex.I = -1 := Complex.I_mul_I
      have : Complex.I * (x : ℂ) * ((y : ℂ) * Complex.I)
          = (Complex.I * Complex.I) * ((x : ℂ) * (y : ℂ)) := by ring
      rw [this, hII]; push_cast; ring
    rw [harg]
    push_cast; ring
  have hIntRe : Integrable (fun x : ℝ => κ.w x * Real.exp (-(x * y))) := by
    have hre := hint'.re
    have hreeq : (fun x : ℝ =>
        RCLike.re ((κ.w x : ℂ) * Complex.exp (Complex.I * (x : ℂ) * ((y : ℂ) * Complex.I))))
        = fun x : ℝ => κ.w x * Real.exp (-(x * y)) := by
      funext x
      show ((κ.w x : ℂ) * Complex.exp (Complex.I * (x : ℂ) * ((y : ℂ) * Complex.I))).re
          = κ.w x * Real.exp (-(x * y))
      rw [hpt x, Complex.ofReal_re]
    rwa [hreeq] at hre
  unfold K
  simp_rw [hpt]
  rw [integral_complex_ofReal]

private theorem cosh_le_exp_abs (t : ℝ) : Real.cosh t ≤ Real.exp |t| := by
  rw [Real.cosh_eq]
  have h1 : Real.exp t ≤ Real.exp |t| := Real.exp_le_exp.mpr (le_abs_self t)
  have h2 : Real.exp (-t) ≤ Real.exp |t| := Real.exp_le_exp.mpr (neg_le_abs t)
  linarith

private theorem abs_sinh_le_exp_abs (t : ℝ) : |Real.sinh t| ≤ Real.exp |t| := by
  rw [Real.abs_sinh]
  calc Real.sinh |t| ≤ Real.cosh |t| := (Real.sinh_lt_cosh |t|).le
    _ ≤ Real.exp |t| := by have h := cosh_le_exp_abs |t|; rwa [abs_abs] at h

/-- **Each conjugate pair contributes at least `1`** to the pair sum: `K(iy) ≥ 1` for every real
`y` (prompt's route (ii), with `z = iy = 2iδ`). Uses `w`'s evenness to cancel the odd (sinh)
part and `cosh ≥ 1` against the unit mass `∫w = 1`. -/
theorem K_pureImag_ge_one (κ : PCKernel) (y : ℝ) : 1 ≤ (K κ ((y : ℂ) * Complex.I)).re := by
  rw [K_eq_realExp]
  simp only [Complex.ofReal_re]
  have hIntCosh : Integrable (fun x : ℝ => κ.w x * Real.cosh (x * y)) := by
    have hbound : ∀ x : ℝ, ‖κ.w x * Real.cosh (x * y)‖ ≤ Real.exp (|y|) * |κ.w x| := by
      intro x
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (by positivity : (0:ℝ) ≤ Real.cosh (x * y))]
      rcases le_or_gt (|x|) 1 with hx | hx
      · have hxy : |x * y| ≤ |y| := by
          rw [abs_mul]
          calc |x| * |y| ≤ 1 * |y| := mul_le_mul_of_nonneg_right hx (abs_nonneg _)
            _ = |y| := one_mul _
        have hc : Real.cosh (x * y) ≤ Real.exp (|y|) :=
          (cosh_le_exp_abs (x * y)).trans (Real.exp_le_exp.mpr hxy)
        calc |κ.w x| * Real.cosh (x * y) ≤ |κ.w x| * Real.exp (|y|) :=
              mul_le_mul_of_nonneg_left hc (abs_nonneg _)
          _ = Real.exp (|y|) * |κ.w x| := by ring
      · rw [κ.w_support x hx]; simp
    have hae : AEStronglyMeasurable (fun x : ℝ => κ.w x * Real.cosh (x * y)) volume :=
      κ.w_integrable.aestronglyMeasurable.mul
        (Real.continuous_cosh.comp (continuous_id.mul continuous_const)).aestronglyMeasurable
    exact Integrable.mono' (κ.w_integrable.abs.const_mul (Real.exp (|y|))) hae
      (Filter.Eventually.of_forall hbound)
  have hIntSinh : Integrable (fun x : ℝ => κ.w x * Real.sinh (x * y)) := by
    have hbound : ∀ x : ℝ, ‖κ.w x * Real.sinh (x * y)‖ ≤ Real.exp (|y|) * |κ.w x| := by
      intro x
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      rcases le_or_gt (|x|) 1 with hx | hx
      · have hxy : |x * y| ≤ |y| := by
          rw [abs_mul]
          calc |x| * |y| ≤ 1 * |y| := mul_le_mul_of_nonneg_right hx (abs_nonneg _)
            _ = |y| := one_mul _
        have hs : |Real.sinh (x * y)| ≤ Real.exp (|y|) :=
          (abs_sinh_le_exp_abs (x * y)).trans (Real.exp_le_exp.mpr hxy)
        calc |κ.w x| * |Real.sinh (x * y)| ≤ |κ.w x| * Real.exp (|y|) :=
              mul_le_mul_of_nonneg_left hs (abs_nonneg _)
          _ = Real.exp (|y|) * |κ.w x| := by ring
      · rw [κ.w_support x hx]; simp
    have hae : AEStronglyMeasurable (fun x : ℝ => κ.w x * Real.sinh (x * y)) volume :=
      κ.w_integrable.aestronglyMeasurable.mul
        (Real.continuous_sinh.comp (continuous_id.mul continuous_const)).aestronglyMeasurable
    exact Integrable.mono' (κ.w_integrable.abs.const_mul (Real.exp (|y|))) hae
      (Filter.Eventually.of_forall hbound)
  have hsinh0 : (∫ x, κ.w x * Real.sinh (x * y)) = 0 := by
    have h := MeasureTheory.integral_neg_eq_self
      (fun x : ℝ => κ.w x * Real.sinh (x * y)) MeasureTheory.volume
    have heq : (fun x : ℝ => κ.w (-x) * Real.sinh ((-x) * y)) =
        fun x => -(κ.w x * Real.sinh (x * y)) := by
      funext x
      rw [κ.w_even x, show (-x) * y = -(x * y) by ring, Real.sinh_neg]
      ring
    simp only at h
    rw [heq, MeasureTheory.integral_neg] at h
    linarith
  have hcosh_ge : (1 : ℝ) ≤ ∫ x, κ.w x * Real.cosh (x * y) := by
    have hmono : (∫ x, κ.w x * (1 : ℝ)) ≤ ∫ x, κ.w x * Real.cosh (x * y) := by
      apply MeasureTheory.integral_mono (κ.w_integrable.mul_const 1) hIntCosh
      intro x
      exact mul_le_mul_of_nonneg_left (Real.one_le_cosh _) (κ.w_nonneg x)
    simpa [κ.w_mass] using hmono
  have hsplit : (∫ x, κ.w x * Real.exp (-(x * y)))
      = (∫ x, κ.w x * Real.cosh (x * y)) - ∫ x, κ.w x * Real.sinh (x * y) := by
    rw [← MeasureTheory.integral_sub hIntCosh hIntSinh]
    congr 1
    funext x
    rw [Real.cosh_eq, Real.sinh_eq]
    ring
  rw [hsplit, hsinh0]
  linarith

/-!
**Where the attempt at `KeyProposition` stops.** The prompt's route (i)/(ii): split `Z` into its
real part and its non-real (conjugate-pair) part. `K_pureImag_ge_one` above closes route (ii)'s
per-pair bound (`K(z − z̄)² ≥ 1` for every non-real `z`, unconditionally on the kernel class —
stronger than the prompt's `δ ≠ 0` case, since at `δ = 0` the pair is a repeated real point
already counted by `montgomery_finite`). What does **not** close: route (ii) needs the *cross*
terms — `Σ_{z,s∈Z, z≠s pair-partners} K(z−s)²` mixing a real element against a non-real one, or
one conjugate pair against another — to be `≥ 0` (equivalently, via `pairSum_eq`, that
`∫ (w⋆w)(u)‖S_Z(u)‖²du` minus the diagonal-plus-conjugate-pair contribution stays `≥ 0`). The
Plancherel form `pairSum_eq` makes the FULL pair sum's real part manifestly `≥ 0` only when
`w⋆w ≥ 0` pointwise — which is NOT implied by `w ≥ 0` (a nonnegative function's self-convolution
is nonnegative only under extra structure, e.g. `w` itself a self-convolution or an even
positive-definite kernel; the bare `PCKernel` class doesn't assume this). Without `w⋆w ≥ 0`,
splitting `‖S_Z(u)‖²` into "diagonal + conjugate-pair part" plus "cross part" and signing the
cross part requires control on `w⋆w`'s sign that `PCKernel` does not provide — exactly the
obstruction the task brief itself flags ("investigate whether that is ≥ 0"). This is where the
attempt stops: `KeyProposition` is carried as the named hypothesis below, not proved. -/

/-- **The key proposition** — carried as a hypothesis (see the docstring above for exactly where
the attempt stops), never as an axiom. -/
theorem simpleReal_ge_of_keyProp {κ : PCKernel} (h : KeyProposition κ) (Z : Multiset ℂ)
    (hZ : IsConjInvariant Z) :
    (simpleReal Z : ℝ) ≥ 2 * (Multiset.card Z : ℝ) - (pairSum κ Z).re :=
  h Z hZ

/-! ## §5 — Consequences -/

/-- `w(x)cos(tx)` is integrable (cosine is globally bounded, no support hypothesis needed). -/
private theorem integrable_w_mul_cos (κ : PCKernel) (t : ℝ) :
    Integrable (fun x : ℝ => κ.w x * Real.cos (t * x)) := by
  have hbound : ∀ x : ℝ, ‖κ.w x * Real.cos (t * x)‖ ≤ ‖κ.w x‖ := by
    intro x
    rw [norm_mul]
    calc ‖κ.w x‖ * ‖Real.cos (t * x)‖ ≤ ‖κ.w x‖ * 1 := by
          apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
          rw [Real.norm_eq_abs]
          exact Real.abs_cos_le_one _
      _ = ‖κ.w x‖ := mul_one _
  exact Integrable.mono' κ.w_integrable.norm
    (κ.w_integrable.aestronglyMeasurable.mul
      (Real.continuous_cos.comp (continuous_const.mul continuous_id)).aestronglyMeasurable)
    (Filter.Eventually.of_forall hbound)

/-- **`|K(t)| ≤ 1` for real `t`.** `|∫ w cos(tx)dx| ≤ ∫ w|cos(tx)|dx ≤ ∫ w dx = 1`. -/
theorem K_norm_le_one (κ : PCKernel) (t : ℝ) : ‖K κ (t : ℂ)‖ ≤ 1 := by
  rw [K_eq_cosTransform, Complex.norm_real]
  have hInt := integrable_w_mul_cos κ t
  have h1 : ‖∫ x, κ.w x * Real.cos (t * x)‖ ≤ ∫ x, ‖κ.w x * Real.cos (t * x)‖ :=
    MeasureTheory.norm_integral_le_integral_norm _
  refine h1.trans ?_
  calc ∫ x, ‖κ.w x * Real.cos (t * x)‖ ≤ ∫ x, κ.w x := by
        apply MeasureTheory.integral_mono hInt.norm κ.w_integrable
        intro x
        show ‖κ.w x * Real.cos (t * x)‖ ≤ κ.w x
        rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (κ.w_nonneg x)]
        calc κ.w x * |Real.cos (t * x)| ≤ κ.w x * 1 :=
              mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (κ.w_nonneg x)
          _ = κ.w x := mul_one _
    _ = 1 := κ.w_mass

/-- Each real-argument squared term is `≤ 1` (no evenness of `im` needed: dropping `−im²`
only helps). -/
private theorem K_sq_re_le_one_of_real (κ : PCKernel) (t : ℝ) : (K κ (t : ℂ) ^ 2).re ≤ 1 := by
  have hb : ‖K κ (t : ℂ)‖ ≤ 1 := K_norm_le_one κ t
  have hnormsq : ‖K κ (t : ℂ)‖ ^ 2
      = (K κ (t : ℂ)).re * (K κ (t : ℂ)).re + (K κ (t : ℂ)).im * (K κ (t : ℂ)).im :=
    RCLike.norm_sq_eq_def
  have hb2 : ‖K κ (t : ℂ)‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (K κ (t : ℂ))]
  rw [sq, Complex.mul_re]
  nlinarith [mul_self_nonneg (K κ (t : ℂ)).im]

/-- **The pair sum of an all-real multiset is bounded by `|Z|²`.** Every term lies in `[0,1]`
in real part (via `K_sq_re_le_one_of_real`); there are `(Multiset.card Z)²` ordered pairs. -/
theorem pairSum_le_card_sq_of_real (κ : PCKernel) (Z : Multiset ℂ)
    (hZreal : ∀ z ∈ Z, z.im = 0) :
    (pairSum κ Z).re ≤ (Multiset.card Z : ℝ) ^ 2 := by
  have hre : (pairSum κ Z).re
      = ∑ p ∈ Z.toEnumFinset, ∑ q ∈ Z.toEnumFinset, (K κ (p.1 - q.1) ^ 2).re := by
    unfold pairSum
    rw [Complex.re_sum]
    exact Finset.sum_congr rfl (fun p _ => Complex.re_sum _ _)
  rw [hre]
  have hcard : (Z.toEnumFinset.card : ℝ) = (Multiset.card Z : ℝ) := by
    exact_mod_cast Z.card_toEnumFinset
  have hterm : ∀ p ∈ Z.toEnumFinset, ∀ q ∈ Z.toEnumFinset, (K κ (p.1 - q.1) ^ 2).re ≤ 1 := by
    intro p hp q hq
    have hpre : p.1.im = 0 := hZreal p.1 (Multiset.mem_of_mem_toEnumFinset hp)
    have hqre : q.1.im = 0 := hZreal q.1 (Multiset.mem_of_mem_toEnumFinset hq)
    have hdiff : (p.1 - q.1).im = 0 := by simp [Complex.sub_im, hpre, hqre]
    have hEq : p.1 - q.1 = (((p.1 - q.1).re : ℝ) : ℂ) := by
      apply Complex.ext
      · simp
      · simp [hdiff]
    rw [hEq]
    exact K_sq_re_le_one_of_real κ (p.1 - q.1).re
  calc ∑ p ∈ Z.toEnumFinset, ∑ q ∈ Z.toEnumFinset, (K κ (p.1 - q.1) ^ 2).re
      ≤ ∑ p ∈ Z.toEnumFinset, ∑ q ∈ Z.toEnumFinset, (1 : ℝ) :=
        Finset.sum_le_sum (fun p hp => Finset.sum_le_sum (fun q hq => hterm p hp q hq))
    _ = (Z.toEnumFinset.card : ℝ) * (Z.toEnumFinset.card : ℝ) := by
        simp [Finset.sum_const, mul_comm]
    _ = (Multiset.card Z : ℝ) ^ 2 := by rw [hcard]; ring

/-!
## The bridge to `Xi_line` — SKIPPED, absence confirmed

`grep -rn "zerosBelow\|zeroFinset\|Nzeros\b\|ZeroCount" RiemannHypothesis ClassicalRH
PrimeNumberTheoremAnd SpherePacking` returns **no hits** anywhere in the tree (checked at session
start, before any code was written here). `RiemannHypothesis/Hadamard.lean` carries `XiZeros`
(`{u : ℂ // xi u = 0}`, an infinite-type object with `xiDivisor` for multiplicity) but no
height-truncated FINITE zero-count object (`zerosBelow T`, a `Finset`/`Multiset` of the zeros up
to height `T`) exists to reuse — building one from scratch is a nontrivial project (it needs the
Riemann–von Mangoldt zero-counting bound already partially present in `Hadamard.lean`'s
`xi_zeroCount*` lemmas, cited but not consumed here) and is out of scope for this file per the
task's own instruction to skip when no such object can be named. `xiZerosMultiset` is therefore
not declared.
-/

end RiemannHypothesis.PairCorrelationFinite
