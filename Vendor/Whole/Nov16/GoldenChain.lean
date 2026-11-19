-- VENDORED from intake/raw/plans_2026-11-16/modular_bootstrap/GoldenChain.lean@1493f853f (whole file, sealed as it is; source sha256 e21233408b0140f8d68125b05160b7fc4fbc6ab85e0a4c7772050cd30ff75f62): only the import lines are mapped to the
-- build's modules.
-- Generator: scripts/seal_whole.py. Do not edit; regenerate.
/-
`RH.Bootstrap.GoldenChain`: the level chain of the Weil form of the golden field ℚ(√5). Its Dedekind zeta function is
ζ · L(·, χ₅), so its form `weilFormG` is the Weil form of ζ plus that of L(·, χ₅), and `PFLevelG x` is the positivity
of that form on windows of zero pole moment at level x. The primes 2 and 3 are inert, so below level 4 the form has no
prime term and is twice the archimedean form of ζ with its kernel raised by log √5; the levels up to 2 follow. The
real non-vanishing `L(t, χ₅) ≠ 0` for t > 0 supplies the golden one-sided doors, and with the far pairing of the
golden form it gives the field's Weil criterion `weilCriterionG`; then `PFLevelG n` at every integer n ≥ 3 gives
Mathlib's `RiemannHypothesis`. A dual certificate at level 4 gives `PFLevelG 4`. All of it is on the ℚ(√5) route.
-/
import Mathlib
import Theorems.Thm_RH_Thesis_Transfer_weilForm_eq_of_le
import Theorems.Thm_RH_Hammer_WeilCohnElkies_autocorr_eq_zero_of_far
import Theorems.Thm_RH_Thesis_CC_integrable_cosTransform_sq
import Theorems.Thm_RH_Bet_integrableOn_sq_arch
import Theorems.Thm_RH_Stitch_B2_photonFree_le_two
import Theorems.Thm_RH_Stitch_B2_primeComb_eq_zero_of_le_two
import Theorems.Thm_RH_Thesis_Base_plancherel_window
import Theorems.Thm_RH_Stitch_B2_autocorr_endpoint_zero
import Theorems.Thm_RH_Hammer_WeilCohnElkies_photon_reads_pole
import Theorems.Thm_RH_Hammer_WeilCohnElkies_spectral_cossum_far
import Theorems.Thm_RH_Hammer_WeilCohnElkies_integrableOn_sq_cossum
import Theorems.Thm_RH_Thesis_CC_exists_Qpre
import Theorems.Thm_RH_Thesis_CC_cosTransform_Q
import Theorems.Thm_RH_Thesis_CC_window_hasCompactSupport
import Vendor.Whole.Nov16.ChiGen
import Vendor.Whole.Nov16.GenDoor
import Vendor.Whole.Nov15.GoldenDoor
import Vendor.Whole.Nov16.ECriterion
import Definitions.Def_RH_Golden_Chi5
import Theorems.Thm_RH_Golden_chi5_ne_one
import Theorems.Thm_RH_Thesis_Xi_xi_zero_iff
import Theorems.Thm_RH_Thesis_xiZero_im_ne_zero
import Theorems.Thm_RH_Connections_thesisRH_iff_rh

namespace RH.Bootstrap.GoldenChain

open RH.Thesis MeasureTheory
open scoped ArithmeticFunction

/-! ## The golden form, its levels, and the level chain's doors

The form of ℚ(√5) is the Weil form of ζ plus that of L(·, χ₅). Its levels are monotone; below level 4 its prime terms
cancel, and up to level 2 it is nonnegative on windows of zero pole moment. The doors take the field's Weil criterion
and the levels. On the ℚ(√5) route (the golden level chain's door).
-/

/-- The quadratic character modulo 5 as a real sequence: `chi5v n` is 1 when n ≡ ±1 (mod 5), 0 when 5 divides n,
and −1 when n ≡ ±2 (mod 5). The Dedekind zeta function of ℚ(√5) is ζ · L(·, χ₅), and this sequence carries its
second factor. On the ℚ(√5) route (the golden level chain's door). -/
def chi5v (n : ℕ) : ℝ := if n % 5 = 1 ∨ n % 5 = 4 then 1 else if n % 5 = 0 then 0 else -1

/-- The archimedean kernel of L(·, χ₅) in the Weil explicit formula: the archimedean kernel `archKernel` of ζ plus
the constant log 5. The character is even, so its gamma factor is that of ζ, and the conductor 5 adds log 5. On the
ℚ(√5) route (the golden level chain's door). -/
noncomputable def archKernelChi5 (τ : ℝ) : ℝ := archKernel τ + Real.log 5

/-- The twisted prime sum at level x: the sum over 1 ≤ n ≤ x of Λ(n) χ₅(n) n^(−1/2) times the autocorrelation of g
at log n. On the ℚ(√5) route (the golden level chain's door). -/
noncomputable def primeCombChi5 (x : ℝ) (g : ℝ → ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, Λ n * chi5v n / Real.sqrt (n : ℝ) * autocorr g (Real.log (n : ℝ))

/-- The Weil form of L(·, χ₅) at level x: (1/π) times the integral over τ > 0 of the squared cosine transform of g
against `archKernelChi5`, minus twice the twisted prime sum. L(·, χ₅) has no pole, so the form has no pole term. On
the ℚ(√5) route (the golden level chain's door). -/
noncomputable def weilFormChi5 (x : ℝ) (g : ℝ → ℝ) : ℝ :=
  (1 / Real.pi) * (∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ ^ 2 * archKernelChi5 τ) - 2 * primeCombChi5 x g

/-- The Weil form of the Dedekind zeta function of ℚ(√5), which is ζ · L(·, χ₅): the Weil form `weilForm` of ζ plus
`weilFormChi5`, at the same level x and window g. On the ℚ(√5) route (the golden level chain's door). -/
noncomputable def weilFormG (x : ℝ) (g : ℝ → ℝ) : ℝ := weilForm x g + weilFormChi5 x g

/-- Positivity of the golden form at level x: `weilFormG x g ≥ 0` for every window g at level x whose pole moment
is zero. Taken at every level, it is the input of the ℚ(√5) route (the golden level chain's door). -/
def PFLevelG (x : ℝ) : Prop :=
  ∀ g : ℝ → ℝ, IsWindow x g → poleMoment g = 0 → 0 ≤ weilFormG x g

/-- The Weil criterion of the golden field: for every zero ρ of ξ with Re ρ ≠ ½ and Im ρ ≠ 0 there are a level
x > 1 and a window G at level x with zero pole moment on which `weilFormG x G < 0`. On the ℚ(√5) route (the golden
level chain's door). -/
def WeilCriterionG : Prop :=
  ∀ ρ : ℂ, RH.Thesis.Xi.xi ρ = 0 → ρ.re ≠ 1 / 2 → ρ.im ≠ 0 →
    ∃ x : ℝ, 1 < x ∧ ∃ G : ℝ → ℝ, IsWindow x G ∧ poleMoment G = 0 ∧ weilFormG x G < 0

/-- The first values of the character: χ₅ is 1 at 1, 4, 9 and 11, −1 at 2, 3 and 7, and 0 at 5. So 2, 3 and 7 are
inert in ℚ(√5), 5 is ramified and 11 is the first split prime; this fixes which prime terms the golden form has. On
the ℚ(√5) route (the golden level chain's door). -/
theorem chi5v_small :
    chi5v 1 = 1 ∧ chi5v 2 = -1 ∧ chi5v 3 = -1 ∧ chi5v 4 = 1 ∧ chi5v 5 = 0 ∧ chi5v 7 = -1 ∧ chi5v 9 = 1 ∧
      chi5v 11 = 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num [chi5v]

/-- For 1 < y ≤ x and a window g at level y, the twisted prime sum at level x equals the one at level y: the terms
with y < n ≤ x vanish, since the autocorrelation of g is zero beyond log y. Part of the monotonicity of the levels,
on the ℚ(√5) route (the golden level chain's door). -/
theorem primeCombChi5_eq_of_le {x y : ℝ} (hy : 1 < y) (hyx : y ≤ x) {g : ℝ → ℝ} (hg : IsWindow y g) :
    primeCombChi5 x g = primeCombChi5 y g := by
  unfold primeCombChi5
  symm
  apply Finset.sum_subset
  · intro n hn
    simp only [Finset.mem_Icc] at hn ⊢
    exact ⟨hn.1, hn.2.trans (Nat.floor_mono hyx)⟩
  · intro n hnx hny
    simp only [Finset.mem_Icc, not_and, not_le] at hnx hny
    have hlt : ⌊y⌋₊ < n := hny hnx.1
    have hyn : y < (n : ℝ) := by
      have h1 := Nat.lt_floor_add_one y
      have h2 : ((⌊y⌋₊ : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast hlt
      linarith
    have hlog : Real.log y < Real.log (n : ℝ) := Real.log_lt_log (by linarith) hyn
    rw [RH.Hammer.WeilCohnElkies.autocorr_eq_zero_of_far hg hlog, mul_zero]

/-- For 1 < y ≤ x and a window g at level y, `weilFormG x g = weilFormG y g`: raising the level does not change the
golden form of a window. Part of the monotonicity of the levels, on the ℚ(√5) route (the golden level chain's
door). -/
theorem weilFormG_eq_of_le {x y : ℝ} (hy : 1 < y) (hyx : y ≤ x) {g : ℝ → ℝ} (hg : IsWindow y g) :
    weilFormG x g = weilFormG y g := by
  unfold weilFormG weilFormChi5
  rw [RH.Thesis.Transfer.weilForm_eq_of_le hy hyx hg, primeCombChi5_eq_of_le hy hyx hg]

/-- Positivity at a level passes to every lower level above 1: `PFLevelG x` gives `PFLevelG y` for 1 < y ≤ x. With
it the door needs the integer levels only. On the ℚ(√5) route (the golden level chain's door). -/
theorem pfLevelG_mono {x y : ℝ} (hy : 1 < y) (hyx : y ≤ x) (h : PFLevelG x) : PFLevelG y := by
  intro g hg hM
  have hgx : IsWindow x g := ⟨hg.smooth, hg.even, fun w hw => hg.support w (by
    have := Real.log_le_log (by linarith) hyx; linarith)⟩
  rw [← weilFormG_eq_of_le hy hyx hg]
  exact h g hgx hM

/-- The prime sum of ζ plus the twisted one is a single sum: the sum over 1 ≤ n ≤ x of Λ(n)(1 + χ₅(n)) n^(−1/2)
times the autocorrelation of g at log n. A prime power with χ₅ = −1 drops out. On the ℚ(√5) route (the golden level
chain's door). -/
theorem comb_add (x : ℝ) (g : ℝ → ℝ) :
    primeComb x g + primeCombChi5 x g
      = ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, Λ n * (1 + chi5v n) / Real.sqrt (n : ℝ) * autocorr g (Real.log (n : ℝ)) := by
  unfold primeComb primeCombChi5
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ => ?_
  ring

/-- Below level 4 the two prime sums cancel: for 0 ≤ x < 4, `primeComb x g + primeCombChi5 x g = 0`. There
Λ(1) = 0, and the terms at 2 and 3 have χ₅ = −1, both primes being inert. On the ℚ(√5) route (the golden level
chain's door). -/
theorem comb_lt_four {x : ℝ} (h0 : 0 ≤ x) (h4 : x < 4) (g : ℝ → ℝ) :
    primeComb x g + primeCombChi5 x g = 0 := by
  rw [comb_add]
  apply Finset.sum_eq_zero
  intro n hn
  simp only [Finset.mem_Icc] at hn
  have hfl : ⌊x⌋₊ < 4 := (Nat.floor_lt h0).mpr (by exact_mod_cast h4)
  have hn4 : n < 4 := lt_of_le_of_lt hn.2 hfl
  have hn1 := hn.1
  interval_cases n
  · simp
  · norm_num [chi5v]
  · norm_num [chi5v]

/-- Below level 4, for 0 ≤ x < 4, the golden form is the pole term 2·M₀(g)², with M₀ the pole moment, plus the two
archimedean terms (1/π)∫ĝ² k and (1/π)∫ĝ² (k + log 5), where ĝ is the cosine transform of g, k is `archKernel` and
the integrals run over τ > 0; there is no prime term. On the ℚ(√5) route (the golden level chain's door). -/
theorem weilFormG_lt_four {x : ℝ} (h0 : 0 ≤ x) (h4 : x < 4) (g : ℝ → ℝ) :
    weilFormG x g = 2 * poleMoment g ^ 2
      + (1 / Real.pi) * (∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ ^ 2 * archKernel τ)
      + (1 / Real.pi) * (∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ ^ 2 * archKernelChi5 τ) := by
  have h := comb_lt_four h0 h4 g
  unfold weilFormG weilForm weilFormChi5
  linarith

/-- For a window g, the twisted archimedean integral splits off its conductor term: ∫ĝ² (k + log 5) = ∫ĝ² k + log
5 · ∫ĝ², with the integrals over τ > 0. On the ℚ(√5) route (the golden level chain's door). -/
theorem arch_chi5_split {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) :
    ∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ ^ 2 * archKernelChi5 τ
      = (∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ ^ 2 * archKernel τ)
        + Real.log 5 * ∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ ^ 2 := by
  have h1 : IntegrableOn (fun τ : ℝ => cosTransform g τ ^ 2 * archKernel τ) (Set.Ioi 0) :=
    RH.Bet.integrableOn_sq_arch hg
  have h2 : IntegrableOn (fun τ : ℝ => Real.log 5 * cosTransform g τ ^ 2) (Set.Ioi 0) :=
    ((RH.Thesis.CC.integrable_cosTransform_sq hg).integrableOn).const_mul _
  have hfun : (fun τ => cosTransform g τ ^ 2 * archKernelChi5 τ)
      = fun τ => cosTransform g τ ^ 2 * archKernel τ + Real.log 5 * cosTransform g τ ^ 2 := by
    funext τ; unfold archKernelChi5; ring
  rw [hfun, integral_add h1 h2, integral_const_mul]

/-- Below level 4, on a window g of zero pole moment, the golden form is (2/π)(∫ĝ² k + (log 5/2) ∫ĝ²): twice the
archimedean form of ζ, with the kernel raised by ½ log 5 = log √5. Once the inert primes have cancelled, the
conductor √5 is all that the golden form adds to the archimedean term of ζ. On the ℚ(√5) route (the golden level
chain's door). -/
theorem weilFormG_lt_four_pf {x : ℝ} (h0 : 0 ≤ x) (h4 : x < 4) {g : ℝ → ℝ} (hg : IsWindow x g)
    (hM : poleMoment g = 0) :
    weilFormG x g = (2 / Real.pi) * ((∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ ^ 2 * archKernel τ)
      + Real.log 5 / 2 * ∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ ^ 2) := by
  rw [weilFormG_lt_four h0 h4 g, arch_chi5_split hg, hM]
  ring

/-- Positivity of the golden form at every level 1 < x ≤ 2. There the form of ζ has no prime term and is
nonnegative on windows of zero pole moment, so the golden form, twice its archimedean part plus (log 5/π)∫ĝ², is
nonnegative. It supplies the levels up to 2 on the ℚ(√5) route (the golden level chain's door). -/
theorem pfLevelG_of_le_two {x : ℝ} (hx : 1 < x) (hx2 : x ≤ 2) : PFLevelG x := by
  intro g hg hM
  rw [weilFormG_lt_four_pf (by linarith) (by linarith) hg hM]
  have hζ := RH.Stitch.B2.photonFree_le_two x hx hx2 g hg hM
  have hcomb := RH.Stitch.B2.primeComb_eq_zero_of_le_two hx hx2 g hg
  unfold weilForm at hζ
  rw [hM, hcomb] at hζ
  have hI : 0 ≤ ∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ ^ 2 * archKernel τ := by
    have hpi : 0 < 1 / Real.pi := by positivity
    have : 0 ≤ 1 / Real.pi * ∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ ^ 2 * archKernel τ := by linarith
    exact nonneg_of_mul_nonneg_right this hpi
  have hJ : 0 ≤ ∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ ^ 2 :=
    setIntegral_nonneg measurableSet_Ioi fun τ _ => sq_nonneg _
  have hlog : 0 ≤ Real.log 5 / 2 := by
    have := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 5); linarith
  have h2pi : 0 ≤ 2 / Real.pi := by positivity
  exact mul_nonneg h2pi (add_nonneg hI (mul_nonneg hlog hJ))

/-- Below level 4, on a window g of zero pole moment, the golden form is (2/π)∫ĝ² k + log 5 · ∫ g², the second
integral over the whole line. By Plancherel the conductor term is log 5 times the square norm of the window. On the
ℚ(√5) route (the golden level chain's door). -/
theorem weilFormG_lt_four_plancherel {x : ℝ} (h0 : 0 ≤ x) (h4 : x < 4) {g : ℝ → ℝ} (hg : IsWindow x g)
    (hM : poleMoment g = 0) :
    weilFormG x g = (2 / Real.pi) * (∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ ^ 2 * archKernel τ)
      + Real.log 5 * ∫ w, g w ^ 2 := by
  rw [weilFormG_lt_four_pf h0 h4 hg hM, RH.Thesis.Base.plancherel_window hg]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp

/-- Below level 4, positivity at a level is one inequality for the archimedean form, with no prime in it: for
0 ≤ x < 4, `PFLevelG x` holds exactly when (2/π)∫ĝ² k ≥ −log 5 · ∫ g² for every window g at level x of zero pole
moment. It is the form of the levels between 2 and 4 on the ℚ(√5) route (the golden level chain's door). -/
theorem pfLevelG_lt_four_iff {x : ℝ} (h0 : 0 ≤ x) (h4 : x < 4) :
    PFLevelG x ↔ ∀ g : ℝ → ℝ, IsWindow x g → poleMoment g = 0 →
      -(Real.log 5) * ∫ w, g w ^ 2 ≤ (2 / Real.pi) * ∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ ^ 2 * archKernel τ := by
  constructor
  · intro h g hg hM
    have := h g hg hM
    rw [weilFormG_lt_four_plancherel h0 h4 hg hM] at this
    linarith
  · intro h g hg hM
    rw [weilFormG_lt_four_plancherel h0 h4 hg hM]
    have := h g hg hM
    linarith

/-- The golden Weil criterion and positivity of the golden form at every level x > 1 give the Riemann hypothesis in
the form `RH.Thesis.RiemannHypothesis`: every nontrivial zero of ζ has real part ½. On the ℚ(√5) route (the golden
level chain's door). -/
theorem thesisRH_of_pfLevelG (hW : WeilCriterionG) (hPF : ∀ x : ℝ, 1 < x → PFLevelG x) :
    RH.Thesis.RiemannHypothesis := by
  intro s hs
  by_contra hne
  have hxi : RH.Thesis.Xi.xi s = 0 := (RH.Thesis.Xi.xi_zero_iff s).mpr hs
  obtain ⟨x, hx, G, hG, hG0, hneg⟩ := hW s hxi hne (RH.Thesis.xiZero_im_ne_zero hxi)
  have := hPF x hx G hG hG0
  linarith

/-- The golden level chain's door: the golden Weil criterion and positivity of the golden form at every level x > 1
give Mathlib's `RiemannHypothesis`. On the ℚ(√5) route; its inputs are the criterion and the levels. -/
theorem riemannHypothesis_of_pfLevelG (hW : WeilCriterionG) (hPF : ∀ x : ℝ, 1 < x → PFLevelG x) :
    _root_.RiemannHypothesis :=
  RH.Connections.thesisRH_iff_rh.mp (thesisRH_of_pfLevelG hW hPF)

/-- The golden door from level 3: the golden Weil criterion and `PFLevelG n` at every integer n ≥ 3 give Mathlib's
`RiemannHypothesis`. The levels up to 2 come from `pfLevelG_of_le_two`, and each level in between from the integer
level above it by monotonicity. On the ℚ(√5) route (the golden level chain's door). -/
theorem riemannHypothesis_of_pfLevelG_ge_three (hW : WeilCriterionG) (hPF : ∀ n : ℕ, 3 ≤ n → PFLevelG n) :
    _root_.RiemannHypothesis := by
  refine riemannHypothesis_of_pfLevelG hW fun x hx => ?_
  rcases le_or_gt x 2 with h2 | h2
  · exact pfLevelG_of_le_two hx h2
  · have hn : 3 ≤ ⌈x⌉₊ := by
      have : 2 < ⌈x⌉₊ := Nat.lt_ceil.mpr (by exact_mod_cast h2)
      omega
    exact pfLevelG_mono hx (Nat.le_ceil x) (hPF _ hn)

/-! ## The character at real points: `L(t, χ₅) ≠ 0` for real `t > 0`

The partial sums of χ₅ are bounded and change sign, so the argument by nonnegative partial sums does not apply as it
stands. They are a block minus the same block two units later, and this makes their integral against x^(−t−1) over
x > 1 positive, so that L(t, χ₅) ≠ 0 at every real t > 0. On the ℚ(√5) route (the golden one-sided doors).
-/

section RealPoints

open Set Filter Topology RH.ChiGen

/-- `chi5v n`, read as a complex number, is Mathlib's quadratic character modulo 5, `RH.Golden.chi5`, at n. It ties
the real sequence of the form to L(·, χ₅). Part of `L(t, χ₅) ≠ 0` at real points, on the ℚ(√5) route (the golden
one-sided doors). -/
lemma chi5v_ofReal (n : ℕ) : ((chi5v n : ℝ) : ℂ) = RH.Golden.chi5 (n : ZMod 5) := by
  have hmod : (n : ZMod 5) = ((n % 5 : ℕ) : ZMod 5) := (ZMod.natCast_mod n 5).symm
  have h0 : quadraticChar (ZMod 5) 0 = 0 := by decide
  have h1 : quadraticChar (ZMod 5) 1 = 1 := by decide
  have h2 : quadraticChar (ZMod 5) 2 = -1 := by decide
  have h3 : quadraticChar (ZMod 5) 3 = -1 := by decide
  have h4 : quadraticChar (ZMod 5) 4 = 1 := by decide
  simp only [RH.Golden.chi5, MulChar.ringHomComp_apply]
  rw [hmod]
  have h5 : n % 5 = 0 ∨ n % 5 = 1 ∨ n % 5 = 2 ∨ n % 5 = 3 ∨ n % 5 = 4 := by omega
  rcases h5 with h | h | h | h | h
  · rw [h]; simp [chi5v, h, h0]
  · rw [h]; simp [chi5v, h, h1]
  · rw [h]; simp [chi5v, h, h2]
  · rw [h]; simp [chi5v, h, h3]
  · rw [h]; simp [chi5v, h, h4]

/-- Every value of the character is at most 1 in absolute value: |χ₅(n)| ≤ 1. It is a hypothesis of the one-sided
door for ζ · L(·, χ). Part of `L(t, χ₅) ≠ 0` at real points, on the ℚ(√5) route (the golden one-sided doors). -/
lemma abs_chi5v_le (n : ℕ) : |chi5v n| ≤ 1 := by
  unfold chi5v
  split_ifs <;> norm_num

/-- The partial sums of χ₅: the sum of `chi5v k` over 1 ≤ k ≤ n is 1 when n ≡ 1, −1 when n ≡ 3, and 0 otherwise
(mod 5). They change sign, so the argument for characters with nonnegative partial sums does not apply as it
stands. Part of `L(t, χ₅) ≠ 0` at real points, on the ℚ(√5) route (the golden one-sided doors). -/
lemma sum_chi5v_eq (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, chi5v k = if n % 5 = 1 then 1 else if n % 5 = 3 then -1 else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih]
    unfold chi5v
    have h5 : n % 5 = 0 ∨ n % 5 = 1 ∨ n % 5 = 2 ∨ n % 5 = 3 ∨ n % 5 = 4 := by omega
    rcases h5 with h | h | h | h | h
    · have h1 : (n + 1) % 5 = 1 := by omega
      simp [h, h1]
    · have h1 : (n + 1) % 5 = 2 := by omega
      simp [h, h1]
    · have h1 : (n + 1) % 5 = 3 := by omega
      simp [h, h1]
    · have h1 : (n + 1) % 5 = 4 := by omega
      simp [h, h1]
    · have h1 : (n + 1) % 5 = 0 := by omega
      simp [h, h1]

/-- The partial sums of χ₅ are at most 1 in absolute value. Part of `L(t, χ₅) ≠ 0` at real points, on the ℚ(√5)
route (the golden one-sided doors). -/
lemma abs_sum_chi5v_le (n : ℕ) : |∑ k ∈ Finset.Icc 1 n, chi5v k| ≤ 1 := by
  rw [sum_chi5v_eq]
  split_ifs <;> norm_num

variable {N : ℕ} [NeZero N]

/-- If every partial sum of c is at most B in absolute value, the step function `genF c` (the partial sum up to x
for x > 1, and 0 otherwise) is at most B in norm everywhere. Part of `L(t, χ₅) ≠ 0` at real points, on the ℚ(√5)
route (the golden one-sided doors). -/
lemma norm_genF_le' (c : ℕ → ℝ) {B : ℝ} (hB : ∀ n : ℕ, |∑ k ∈ Finset.Icc 1 n, c k| ≤ B) (x : ℝ) :
    ‖genF c x‖ ≤ B := by
  unfold genF
  by_cases hx : x ∈ Ioi (1 : ℝ)
  · rw [Set.indicator_of_mem hx, Complex.norm_real, Real.norm_eq_abs]
    unfold partS
    exact hB _
  · rw [Set.indicator_of_notMem hx, norm_zero]
    exact le_trans (abs_nonneg _) (hB 0)

/-- If the partial sums of c are bounded in absolute value, then s ↦ s · `mellin (genF c) (-s)`, which is s times
the integral over x > 1 of S(x) x^(−s−1) with S the partial sums, is holomorphic on Re s > 0. Part of
`L(t, χ₅) ≠ 0` at real points, on the ℚ(√5) route (the golden one-sided doors). -/
lemma differentiableOn_genMellin' (c : ℕ → ℝ) {B : ℝ} (hB : ∀ n : ℕ, |∑ k ∈ Finset.Icc 1 n, c k| ≤ B) :
    DifferentiableOn ℂ (fun s : ℂ => s * mellin (genF c) (-s)) {s : ℂ | 0 < s.re} := by
  intro s hs
  have hs' : 0 < s.re := hs
  refine (differentiableAt_id.mul ?_).differentiableWithinAt
  have hloc : LocallyIntegrableOn (genF c) (Ioi 0) volume := by
    intro x _
    refine ⟨Ioo (x - 1) (x + 1), nhdsWithin_le_nhds (Ioo_mem_nhds (by linarith) (by linarith)), ?_⟩
    exact Measure.integrableOn_of_bounded (M := B) (by simp [Real.volume_Ioo])
      (measurable_genF c).aestronglyMeasurable (ae_of_all _ (norm_genF_le' c hB))
  have hO : genF c =O[atTop] fun x : ℝ => x ^ (-(0 : ℝ)) := by
    refine Asymptotics.IsBigO.of_bound B (Eventually.of_forall fun x => ?_)
    simp only [neg_zero, Real.rpow_zero, norm_one, mul_one]
    exact norm_genF_le' c hB x
  have hO0 : genF c =O[𝓝[>] (0 : ℝ)] fun x : ℝ => x ^ (-(-s.re - 1)) := by
    refine Asymptotics.IsBigO.of_bound 0 ?_
    have : Ioo (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT one_pos
    filter_upwards [this] with x hx
    have hnot : x ∉ Ioi (1 : ℝ) := fun h => by simp at h; linarith [hx.2]
    simp [genF, Set.indicator_of_notMem hnot]
  have hd := mellin_differentiableAt_of_isBigO_rpow (a := 0) (b := -s.re - 1) (s := -s) hloc hO
    (by simp; linarith) hO0 (by simp)
  exact hd.comp s differentiableAt_id.neg

/-- Summation by parts: for a Dirichlet character χ modulo N whose value at n is the real number c n, with partial
sums of c bounded in absolute value, L(s, χ) = s · `mellin (genF c) (-s)` on Re s > 1. Part of `L(t, χ₅) ≠ 0` at
real points, on the ℚ(√5) route (the golden one-sided doors). -/
lemma LFunction_eq_of_one_lt' (χ : DirichletCharacter ℂ N) (c : ℕ → ℝ)
    (hc : ∀ n : ℕ, ((c n : ℝ) : ℂ) = χ (n : ZMod N)) {B : ℝ}
    (hB : ∀ n : ℕ, |∑ k ∈ Finset.Icc 1 n, c k| ≤ B) {s : ℂ} (hs : 1 < s.re) :
    DirichletCharacter.LFunction χ s = s * mellin (genF c) (-s) := by
  rw [DirichletCharacter.LFunction_eq_LSeries χ hs]
  have hO : (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, χ (k : ZMod N)) =O[atTop] fun n : ℕ => (n : ℝ) ^ (0 : ℝ) := by
    refine Asymptotics.IsBigO.of_bound B (Eventually.of_forall fun n => ?_)
    rw [sum_ofReal_eq χ c hc, Complex.norm_real, Real.norm_eq_abs, Real.rpow_zero, norm_one, mul_one]
    exact hB n
  rw [LSeries_eq_mul_integral (fun n : ℕ => χ (n : ZMod N)) le_rfl (by linarith)
    (DirichletCharacter.LSeriesSummable_of_one_lt_re χ hs) hO, mellin_genF]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi (fun x _ => ?_)
  rw [sum_ofReal_eq χ c hc]
  rfl

/-- For a nontrivial Dirichlet character χ modulo N whose value at n is the real number c n, with partial sums of c
bounded in absolute value, L(s, χ) = s · `mellin (genF c) (-s)` on Re s > 0: both sides are holomorphic there and
agree right of 1. It is the form used at real points for χ₅, whose partial sums change sign. Part of `L(t, χ₅) ≠ 0`
at real points, on the ℚ(√5) route (the golden one-sided doors). -/
theorem LFunction_eq' (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) (c : ℕ → ℝ)
    (hc : ∀ n : ℕ, ((c n : ℝ) : ℂ) = χ (n : ZMod N)) {B : ℝ}
    (hB : ∀ n : ℕ, |∑ k ∈ Finset.Icc 1 n, c k| ≤ B) {s : ℂ} (hs : 0 < s.re) :
    DirichletCharacter.LFunction χ s = s * mellin (genF c) (-s) := by
  set U : Set ℂ := {z : ℂ | 0 < z.re} with hU
  have hUo : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hUc : IsPreconnected U := (convex_halfSpace_re_gt 0).isPreconnected
  have h1 : AnalyticOnNhd ℂ (DirichletCharacter.LFunction χ) U :=
    (DirichletCharacter.differentiable_LFunction hχ).differentiableOn.analyticOnNhd hUo
  have h2 : AnalyticOnNhd ℂ (fun z : ℂ => z * mellin (genF c) (-z)) U :=
    (differentiableOn_genMellin' c hB).analyticOnNhd hUo
  have h2U : ((2 : ℝ) : ℂ) ∈ U := by show (0 : ℝ) < ((2 : ℝ) : ℂ).re; simp
  have hW : {z : ℂ | 1 < z.re} ∈ 𝓝 ((2 : ℝ) : ℂ) :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by show (1 : ℝ) < ((2 : ℝ) : ℂ).re; simp)
  have hev : DirichletCharacter.LFunction χ =ᶠ[𝓝 ((2 : ℝ) : ℂ)] fun z : ℂ => z * mellin (genF c) (-z) := by
    filter_upwards [hW] with z hz using LFunction_eq_of_one_lt' χ c hc hB hz
  exact h1.eqOn_of_preconnected_of_eventuallyEq h2 hUc h2U hev hs

/-- The indicator of the real numbers whose integer part is 1 modulo 5: `blk x` is 1 when ⌊x⌋₊ ≡ 1 (mod 5) and 0
otherwise. Part of `L(t, χ₅) ≠ 0` at real points, on the ℚ(√5) route (the golden one-sided doors). -/
noncomputable def blk (x : ℝ) : ℝ := if ⌊x⌋₊ % 5 = 1 then 1 else 0

/-- `blk` is measurable. Part of `L(t, χ₅) ≠ 0` at real points, on the ℚ(√5) route (the golden one-sided doors). -/
lemma measurable_blk : Measurable blk :=
  (measurable_from_nat (f := fun n : ℕ => if n % 5 = 1 then (1 : ℝ) else 0)).comp Nat.measurable_floor

/-- `blk x` is nonnegative. Part of `L(t, χ₅) ≠ 0` at real points, on the ℚ(√5) route (the golden one-sided doors). -/
lemma blk_nonneg (x : ℝ) : 0 ≤ blk x := by unfold blk; split_ifs <;> norm_num

/-- `blk x` is at most 1. Part of `L(t, χ₅) ≠ 0` at real points, on the ℚ(√5) route (the golden one-sided doors). -/
lemma blk_le_one (x : ℝ) : blk x ≤ 1 := by unfold blk; split_ifs <;> norm_num

/-- `blk x = 0` for x < 1. Part of `L(t, χ₅) ≠ 0` at real points, on the ℚ(√5) route (the golden one-sided doors). -/
lemma blk_eq_zero_of_lt_one {x : ℝ} (hx : x < 1) : blk x = 0 := by
  unfold blk
  rw [Nat.floor_eq_zero.mpr hx]
  norm_num

/-- `blk x = 1` for 1 ≤ x < 2. Part of `L(t, χ₅) ≠ 0` at real points, on the ℚ(√5) route (the golden one-sided
doors). -/
lemma blk_eq_one {x : ℝ} (h1 : 1 ≤ x) (h2 : x < 2) : blk x = 1 := by
  unfold blk
  have hf : ⌊x⌋₊ = 1 := (Nat.floor_eq_iff (by linarith)).mpr ⟨by simpa using h1, by norm_num; linarith⟩
  rw [hf]
  norm_num

/-- The partial sums of χ₅ on the reals are `blk x - blk (x - 2)`: a block, and the same block two units later with
the opposite sign. This is what makes their integral against a decreasing weight positive. Part of `L(t, χ₅) ≠ 0`
at real points, on the ℚ(√5) route (the golden one-sided doors). -/
lemma partS_chi5v (x : ℝ) : partS chi5v x = blk x - blk (x - 2) := by
  unfold partS
  rw [sum_chi5v_eq]
  by_cases h3 : 3 ≤ x
  · have hx0 : (0 : ℝ) ≤ x := by linarith
    have hx2 : (0 : ℝ) ≤ x - 2 := by linarith
    have hn3 : 3 ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast h3)
    have hfl2 : ⌊x - 2⌋₊ = ⌊x⌋₊ - 2 := by
      rw [Nat.floor_eq_iff hx2]
      have hc : ((⌊x⌋₊ - 2 : ℕ) : ℝ) = (⌊x⌋₊ : ℝ) - 2 := by
        rw [Nat.cast_sub (by omega : 2 ≤ ⌊x⌋₊)]; norm_num
      rw [hc]
      exact ⟨by linarith [Nat.floor_le hx0], by linarith [Nat.lt_floor_add_one x]⟩
    unfold blk
    rw [hfl2]
    generalize ⌊x⌋₊ = n at hn3 ⊢
    have key : ((n - 2) % 5 = 1) ↔ (n % 5 = 3) := by omega
    simp only [key]
    split_ifs <;> first | (exfalso; omega) | norm_num
  · rw [not_le] at h3
    rw [blk_eq_zero_of_lt_one (show x - 2 < 1 by linarith), sub_zero]
    have hfl : ⌊x⌋₊ < 3 := (Nat.floor_lt' (by norm_num)).mpr (by exact_mod_cast h3)
    unfold blk
    have hne : ¬ (⌊x⌋₊ % 5 = 3) := by omega
    by_cases h1 : ⌊x⌋₊ % 5 = 1
    · simp [h1]
    · simp [h1, hne]

/-- For a weight r that is measurable, integrable on (1, ∞), and positive and strictly decreasing on (0, ∞), the
integral over x > 1 of S(x) r(x), with S the partial sums of χ₅, is positive: it equals the integral over y > 1 of
blk(y)(r(y) − r(y + 2)). This positivity takes the place of the one that nonnegative partial sums supply for other
characters. Part of `L(t, χ₅) ≠ 0` at real points, on the ℚ(√5) route (the golden one-sided doors). -/
theorem integral_partS_chi5v_pos (r : ℝ → ℝ) (hrm : Measurable r) (hri : IntegrableOn r (Ioi 1))
    (hrpos : ∀ x : ℝ, 0 < x → 0 < r x) (hranti : ∀ x y : ℝ, 0 < x → x < y → r y < r x) :
    0 < ∫ x in Ioi (1 : ℝ), partS chi5v x * r x := by
  have hbnd : ∀ (P : ℝ → ℝ) (q : ℝ → ℝ), Measurable P → Measurable q → (∀ x, 0 ≤ P x) → (∀ x, P x ≤ 1) →
      (∀ x, 1 < x → 0 ≤ q x ∧ q x ≤ r x) → IntegrableOn (fun x => P x * q x) (Ioi 1) := by
    intro P q hP hq hP0 hP1 hqr
    refine Integrable.mono' hri (hP.mul hq).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    obtain ⟨hq0, hq1⟩ := hqr x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hP0 x) hq0)]
    calc P x * q x ≤ 1 * q x := mul_le_mul_of_nonneg_right (hP1 x) hq0
      _ = q x := one_mul _
      _ ≤ r x := hq1
  have i1 : IntegrableOn (fun x => blk x * r x) (Ioi 1) :=
    hbnd blk r measurable_blk hrm blk_nonneg blk_le_one
      (fun x hx => ⟨(hrpos x (by linarith)).le, le_rfl⟩)
  have i2 : IntegrableOn (fun x => blk (x - 2) * r x) (Ioi 1) :=
    hbnd (fun x => blk (x - 2)) r (measurable_blk.comp (measurable_id.sub_const 2)) hrm
      (fun x => blk_nonneg _) (fun x => blk_le_one _) (fun x hx => ⟨(hrpos x (by linarith)).le, le_rfl⟩)
  have i3 : IntegrableOn (fun y => blk y * r (y + 2)) (Ioi 1) :=
    hbnd blk (fun y => r (y + 2)) measurable_blk (hrm.comp (measurable_id.add_const 2)) blk_nonneg blk_le_one
      (fun x hx => ⟨(hrpos _ (by linarith)).le, (hranti x (x + 2) (by linarith) (by linarith)).le⟩)
  have e1 : ∫ x in Ioi (1 : ℝ), partS chi5v x * r x
      = (∫ x in Ioi (1 : ℝ), blk x * r x) - ∫ x in Ioi (1 : ℝ), blk (x - 2) * r x := by
    rw [← integral_sub i1 i2]
    refine setIntegral_congr_fun measurableSet_Ioi (fun x _ => ?_)
    simp only [partS_chi5v x]
    ring
  have e2 : ∫ x in Ioi (1 : ℝ), blk (x - 2) * r x = ∫ y in Ioi (1 : ℝ), blk y * r (y + 2) := by
    have hL : ∫ x in Ioi (1 : ℝ), blk (x - 2) * r x
        = ∫ x, (Ioi (1 : ℝ)).indicator (fun x => blk (x - 2) * r x) x :=
      (integral_indicator measurableSet_Ioi).symm
    have hR : ∫ y in Ioi (1 : ℝ), blk y * r (y + 2)
        = ∫ y, (Ici (1 : ℝ)).indicator (fun y => blk y * r (y + 2)) y := by
      rw [integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi]
    rw [hL, hR, ← integral_sub_right_eq_self (fun y => (Ici (1 : ℝ)).indicator (fun y => blk y * r (y + 2)) y) (2 : ℝ)]
    congr 1
    funext x
    by_cases h3 : 3 ≤ x
    · rw [Set.indicator_of_mem (show x ∈ Ioi (1 : ℝ) by simp only [mem_Ioi]; linarith),
        Set.indicator_of_mem (show x - 2 ∈ Ici (1 : ℝ) by simp only [mem_Ici]; linarith), sub_add_cancel]
    · rw [not_le] at h3
      have hP0 : blk (x - 2) = 0 := blk_eq_zero_of_lt_one (by linarith)
      rw [Set.indicator_of_notMem (show x - 2 ∉ Ici (1 : ℝ) by simp only [mem_Ici, not_le]; linarith)]
      by_cases h1 : x ∈ Ioi (1 : ℝ)
      · rw [Set.indicator_of_mem h1, hP0, zero_mul]
      · rw [Set.indicator_of_notMem h1]
  have e3 : ∫ x in Ioi (1 : ℝ), partS chi5v x * r x = ∫ y in Ioi (1 : ℝ), blk y * (r y - r (y + 2)) := by
    rw [e1, e2, ← integral_sub i1 i3]
    refine setIntegral_congr_fun measurableSet_Ioi (fun y _ => ?_)
    ring
  rw [e3]
  have hint : IntegrableOn (fun y => blk y * (r y - r (y + 2))) (Ioi 1) := by
    refine (i1.sub i3).congr (ae_of_all _ fun y => ?_)
    simp only [Pi.sub_apply]
    ring
  have hnn : 0 ≤ᵐ[volume.restrict (Ioi (1 : ℝ))] fun y => blk y * (r y - r (y + 2)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    have hy0 : (0 : ℝ) < y := lt_trans one_pos hy
    have := hranti y (y + 2) hy0 (by linarith)
    exact mul_nonneg (blk_nonneg y) (by linarith)
  rw [setIntegral_pos_iff_support_of_nonneg_ae hnn hint]
  have hsub : Ioo (1 : ℝ) 2 ⊆ Function.support (fun y => blk y * (r y - r (y + 2))) ∩ Ioi 1 := by
    intro y hy
    refine ⟨?_, hy.1⟩
    have hy0 : (0 : ℝ) < y := lt_trans one_pos hy.1
    have := hranti y (y + 2) hy0 (by linarith)
    simp only [Function.mem_support, blk_eq_one hy.1.le hy.2, one_mul]
    exact (sub_pos.mpr this).ne'
  have h12 : 0 < volume (Ioo (1 : ℝ) 2) := by rw [Real.volume_Ioo]; norm_num
  exact lt_of_lt_of_le h12 (measure_mono hsub)

/-- L(t, χ₅) ≠ 0 at every real t > 0. It is the hypothesis on real points of the one-sided doors for ζ · L(·, χ₅).
On the ℚ(√5) route (the golden one-sided doors, and through them the field's Weil criterion). -/
theorem LFunction_chi5_ne_zero_of_real {t : ℝ} (ht : 0 < t) :
    DirichletCharacter.LFunction RH.Golden.chi5 (t : ℂ) ≠ 0 := by
  rw [LFunction_eq' RH.Golden.chi5 RH.Golden.chi5_ne_one chi5v chi5v_ofReal abs_sum_chi5v_le (by simpa using ht),
    mellin_genF]
  have hc' : ∫ x in Ioi (1 : ℝ), ((partS chi5v x : ℝ) : ℂ) * (x : ℂ) ^ (-((t : ℂ) + 1))
      = ((∫ x in Ioi (1 : ℝ), partS chi5v x * x ^ (-(t + 1)) : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    refine setIntegral_congr_fun measurableSet_Ioi (fun x hx => ?_)
    have hx0 : (0 : ℝ) ≤ x := le_of_lt (lt_trans one_pos hx)
    rw [Complex.ofReal_mul, Complex.ofReal_cpow hx0]
    push_cast
    ring_nf
  rw [hc']
  have hpos := integral_partS_chi5v_pos (fun x : ℝ => x ^ (-(t + 1))) (measurable_id.pow_const _)
    (integrableOn_Ioi_rpow_of_lt (by linarith) one_pos) (fun x hx => Real.rpow_pos_of_pos hx _)
    (fun x y hx hxy => Real.rpow_lt_rpow_of_neg hx hxy (by linarith))
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr ht.ne') (Complex.ofReal_ne_zero.mpr hpos.ne')

end RealPoints

/-! ## The real non-vanishing applied: the two one-sided doors of the golden field

Each door is a one-sided door for the golden field with its hypothesis on real points supplied by
`LFunction_chi5_ne_zero_of_real`; what remains of its input is a bound on one side. On the ℚ(√5) route.
-/

section OneSided

open Set RH.ChiGen RH.OneSided RH.GoldenResidue DesertTargetAudit.V305

/-- The one-sided door for ζ · L(·, χ) at χ₅. Let k be continuous, 1 < w < 2, σ = ±1 and e > 0. If σ times the sum
of the dilation averages, with kernel k and ratio w, of ψ(x) − x and of ψ(x, χ₅) is at most C · x^(½ + e) for all
large x, then ζ(s) L(s, χ₅) ≠ 0 at every s with Re s > ½ + e where the multiplier `dilMult k w s` is not zero. Its
hypothesis on real points is supplied by `LFunction_chi5_ne_zero_of_real`. On the ℚ(√5) route (the golden one-sided
doors; the field's Weil criterion applies it). -/
theorem zeta_mul_L_chi5_ne_zero_of_oneSided (k : ℝ → ℝ) (hk : Continuous k) (w : ℝ) (hw1 : 1 < w) (hw2 : w < 2)
    (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) (e : ℝ) (he : 0 < e)
    (hbound : ∃ C X0 : ℝ, ∀ x : ℝ, X0 ≤ x → σ * (dilAvgP k w x + dilAvgGen chi5v k w x) ≤ C * x ^ (1 / 2 + e))
    (s : ℂ) (hs : 1 / 2 + e < s.re) (hK : dilMult k w s ≠ 0) :
    riemannZeta s * DirichletCharacter.LFunction RH.Golden.chi5 s ≠ 0 :=
  ne_zero_of_oneSided_dilAvgPGenZ RH.Golden.chi5 RH.Golden.chi5_ne_one chi5v chi5v_ofReal abs_chi5v_le
    (fun t ht => LFunction_chi5_ne_zero_of_real (by linarith)) k hk w hw1 hw2 σ hσ e he hbound s hs hK

/-- If for every ε > 0 some reader of the golden function is bounded on one side by C · x^ε, then Mathlib's
`RiemannHypothesis` holds. A reader is a function r on (1, ∞), with the integrability of the statement, and entire
functions D, N, E such that D · goldenReg · `tailMellin r` = −N · goldenReg′ + E · goldenReg right of some
abscissa; here goldenReg(s) is (s − 1) ζ(s) L(s, χ₅), `tailMellin r s` is the integral over x > 1 of x^(−s−½) r(x),
D is nonzero at real t > ½ and N is nonzero on Re s > ½ + ε. The bound is σ · r(x) ≤ C · x^ε for x > 1, with
σ = ±1. It is the golden one-sided door with its hypothesis on real points supplied by
`LFunction_chi5_ne_zero_of_real`, on the ℚ(√5) route. -/
theorem riemannHypothesis_of_oneSided_golden_reader
    (H : ∀ ε : ℝ, 0 < ε → ∃ (r : ℝ → ℝ) (D N E : ℂ → ℂ) (r1 σ C : ℝ),
      Differentiable ℂ D ∧ Differentiable ℂ N ∧ Differentiable ℂ E ∧
      (∀ t : ℝ, 1 / 2 < t → D (t : ℂ) ≠ 0) ∧
      LocallyIntegrableOn r (Ioi 1) ∧ IntegrableOn (tailFun r (r1 : ℂ)) (Ioi 1) ∧
      (∀ s : ℂ, r1 < s.re →
        D s * goldenReg s * tailMellin r s = -(N s * deriv goldenReg s) + E s * goldenReg s) ∧
      (σ = 1 ∨ σ = -1) ∧ (∀ x : ℝ, 1 < x → σ * r x ≤ C * x ^ ε) ∧
      ∀ s : ℂ, 1 / 2 + ε < s.re → N s ≠ 0) :
    _root_.RiemannHypothesis :=
  riemannHypothesis_of_oneSided_golden (fun t ht _ => LFunction_chi5_ne_zero_of_real (by linarith)) H

end OneSided

/-! ## The far pairing of the golden form, and the field's Weil criterion

Positivity of the golden form at every level bounds one side of the reader ψ(x) − x + ψ(x, χ₅); the one-sided door
then gives ζ(s) L(s, χ₅) ≠ 0 for Re s > ½, and the field's Weil criterion follows by contraposition. With it the
golden level chain's door takes the levels alone. On the ℚ(√5) route (the golden level chain's door).
-/

section Criterion

open Set Filter Topology RH.CrossPairing RH.LevinsonStep RH.OneSided RH.ChiGen

/-- On a window g of zero pole moment, the golden form is 2 · `weilForm x g` + 2 · (`primeComb x g` −
`primeCombChi5 x g`) + log 5 · ∫ g². The character is even, so the two archimedean kernels differ by the constant
log 5 and the relation is an equality; positivity of the golden form then bounds the form of ζ and the two prime
sums from one side. On the ℚ(√5) route (the golden level chain's door, through the field's Weil criterion). -/
theorem weilFormG_eq_of_poleFree {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) (hM : poleMoment g = 0) :
    weilFormG x g = 2 * weilForm x g + 2 * (primeComb x g - primeCombChi5 x g)
      + Real.log 5 * ∫ w, g w ^ 2 := by
  have hW : weilForm x g
      = (1 / Real.pi) * (∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ ^ 2 * archKernel τ) - 2 * primeComb x g := by
    unfold weilForm
    rw [hM]
    ring
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have e : (1 / Real.pi) * ((∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ ^ 2 * archKernel τ)
        + Real.log 5 * (Real.pi * ∫ w, g w ^ 2))
      = (1 / Real.pi) * (∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ ^ 2 * archKernel τ)
        + Real.log 5 * ∫ w, g w ^ 2 := by
    field_simp
  unfold weilFormG weilFormChi5
  rw [arch_chi5_split hg, RH.Thesis.Base.plancherel_window hg, e]
  linarith [hW]

/-- The same relation as an inequality: on a window g of zero pole moment the golden form is at most 2 ·
`weilForm x g` + 2 · (`primeComb x g` − `primeCombChi5 x g`) + log 5 · ∫ g², the form the far pairing uses. On the
ℚ(√5) route (the golden level chain's door, through the field's Weil criterion). -/
theorem weilFormG_le_of_poleFree {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) (hM : poleMoment g = 0) :
    weilFormG x g ≤ 2 * weilForm x g + 2 * (primeComb x g - primeCombChi5 x g)
      + Real.log 5 * ∫ w, g w ^ 2 :=
  le_of_eq (weilFormG_eq_of_poleFree hg hM)

/-- The far pairing of the golden form, one side. Suppose the golden form is nonnegative at every level x > 1. Take
a smooth bump φ supported in [0, a], with a, δ > 0 and 2a + 2δ < log 2; its pole-free piece p = φ″ − φ/4; the
weight `kap` built from the cross-correlations of p(a − ·) with p and with p′, at a + δ; and the ratio
w = e^(2a + 2δ). Then there is a constant C such that −x^(−½) times the sum of the dilation averages, with that
weight and ratio, of ψ(x) − x and of ψ(x, χ₅) is at most C for every x ≥ 1. This is the one-sided bound that the
door for ζ · L(·, χ₅) asks for. On the ℚ(√5) route (the golden level chain's door, through the field's Weil
criterion). -/
theorem pfG_far_bound (hpos : ∀ x : ℝ, 1 < x → PFLevelG x) {a δ : ℝ} {φ : ℝ → ℝ} (hφ : IsBump 0 a φ)
    (ha : 0 < a) (hδ : 0 < δ) (hlen : a + a + 2 * δ < Real.log 2) :
    ∃ C : ℝ, ∀ x : ℝ, 1 ≤ x →
      -(x ^ (-(1 / 2 : ℝ)) *
          (dilAvgP (kap (crossCorr (fun w => polePiece φ (a - w)) (polePiece φ))
              (crossCorr (fun w => polePiece φ (a - w)) (deriv (polePiece φ))) (a + δ))
              (Real.exp (a + a + 2 * δ)) x
            + dilAvgGen chi5v (kap (crossCorr (fun w => polePiece φ (a - w)) (polePiece φ))
              (crossCorr (fun w => polePiece φ (a - w)) (deriv (polePiece φ))) (a + δ))
              (Real.exp (a + a + 2 * δ)) x)) ≤ C := by
  have hp := isBump_polePiece hφ
  have hr := isBump_reflect hp
  set X : ℝ → ℝ := crossCorr (fun w => polePiece φ (a - w)) (polePiece φ) with hXdef
  set X' : ℝ → ℝ := crossCorr (fun w => polePiece φ (a - w)) (deriv (polePiece φ)) with hX'def
  have hv1 : ContDiff ℝ 1 (polePiece φ) := hp.smooth.of_le (by exact_mod_cast le_top)
  have hdv := isBump_deriv hp
  have hXd : ∀ r : ℝ, HasDerivAt X (X' r) r := fun r =>
    hasDerivAt_crossCorr hr.continuous hr.hasCompactSupport hv1 hp.hasCompactSupport r
  have hXc : Continuous X := continuous_crossCorr hr.continuous hr.hasCompactSupport hv1 hp.hasCompactSupport
  have hX'c : Continuous X' :=
    continuous_crossCorr_deriv hr.continuous hr.hasCompactSupport (contDiff_one_deriv_of_smooth hp.smooth)
      hp.hasCompactSupport
  have hXl : ∀ r : ℝ, r < -a → X r = 0 := fun r hr' => crossCorr_zero_left hr hp hr'
  have hXr : ∀ r : ℝ, a < r → X r = 0 := fun r hr' => crossCorr_zero_right hr hp hr'
  have hX'l : ∀ r : ℝ, r < -a → X' r = 0 := fun r hr' => crossCorr_zero_left hr hdv hr'
  have hz : ∀ r : ℝ, r ≤ -(a + δ) → X r = 0 ∧ X' r = 0 := fun r hr' =>
    ⟨hXl r (by linarith), hX'l r (by linarith)⟩
  have hcs : HasCompactSupport X :=
    HasCompactSupport.intro (isCompact_Icc (a := -a) (b := a)) (fun r hr' => by
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at hr'
      rcases hr' with h | h
      · exact hXl r h
      · exact hXr r h)
  obtain ⟨Mx, hMx⟩ := hXc.bounded_above_of_compact_support hcs
  have hM : ∀ r : ℝ, |X r| ≤ Mx := fun r => by simpa using hMx r
  refine ⟨(weilS (fun w => polePiece φ (a - w)) + weilS (polePiece φ))
      + 2 * (Mx / (1 - Real.exp (-δ)) * (a + a + 3 * δ / 2))
      + Real.log 5 / 2 * (autocorr (fun w => polePiece φ (a - w)) 0 + autocorr (polePiece φ) 0),
    fun x hx => ?_⟩
  have hx0 : (0 : ℝ) < x := by linarith
  have hlx : 0 ≤ Real.log x := Real.log_nonneg hx
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = Real.log x + (a + δ) := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w : ℝ, w = Real.exp (a + a + 2 * δ) := ⟨_, rfl⟩
  rw [← hw]
  have hSa : a < S := by rw [hS]; linarith
  have hw1 : 1 < w := by rw [hw, ← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by linarith)
  have hw0 : 0 < w := by linarith
  have hD0 : 0 < w * x := mul_pos hw0 hx0
  have h1D : 1 ≤ w * x := by nlinarith
  have hlogD : Real.log (w * x) = S + a + δ := by
    rw [Real.log_mul hw0.ne' hx0.ne', hw, Real.log_exp, hS]
    ring
  have hexpB : Real.exp (S + a + δ) = w * x := by rw [← hlogD, Real.exp_log hD0]
  have hlvlD : Real.exp (S + a) ≤ w * x := by
    rw [← hexpB]
    exact Real.exp_le_exp.mpr (by linarith)
  have hlvl1 : 1 < Real.exp (S + a) := by
    rw [← Real.exp_zero]
    exact Real.exp_lt_exp.mpr (by linarith)
  have ha2 : a < Real.log 2 := by linarith
  -- positivity at the mirror window, and the bound against the form of `ℚ`
  have hwin := isWindow_mirrorWin hp ha hSa
  have hpm := poleMoment_mirrorWin hφ ha hSa
  have h0 : 0 ≤ weilFormG (Real.exp (S + a)) (mirrorWin a S (polePiece φ)) := hpos _ hlvl1 _ hwin hpm
  have hU := weilFormG_le_of_poleFree hwin hpm
  rw [integral_sq_eq_autocorr, autocorr_mirrorWin_zero hp ha hSa] at hU
  -- the form of `ℚ` on the mirror window
  have hsh : weilS (mirrorWin a S (polePiece φ))
      = weilS (fun w => polePiece φ (a - w) + shift S (polePiece φ) w) :=
    weilS_shift (isBump_twoPiece hp ha hSa) _
  have hsp := weilS_shift hp S
  have hSB : weilSB (fun w => polePiece φ (a - w)) (shift S (polePiece φ))
      = (weilS (fun w => polePiece φ (a - w) + shift S (polePiece φ) w)
          - weilS (fun w => polePiece φ (a - w)) - weilS (shift S (polePiece φ))) / 2 := rfl
  have hWF := weilS_eq_weilForm (Real.exp_pos (S + a)) hwin
  have hfar := weilSB_far_eq hr hp ha ha hδ hx
  rw [← hS, ← hw] at hfar
  have hτ := abs_le.mp (abs_tau_le (a := a) (b := a) (X := X) hδ (by linarith) hM hx S)
  -- the two prime combs
  have hc1 := comb_mirrorWin (fun _ => (1 : ℝ)) hp ha ha2 hSa hlvlD
  simp only [mul_one] at hc1
  have hpc : primeComb (Real.exp (S + a)) (mirrorWin a S (polePiece φ))
      = ∑ k ∈ Finset.Icc 1 ⌊w * x⌋₊, Fk X S k * Λ k := hc1
  have hpcχ : primeCombChi5 (Real.exp (S + a)) (mirrorWin a S (polePiece φ))
      = ∑ k ∈ Finset.Icc 1 ⌊w * x⌋₊, Fk X S k * (Λ k * chi5v k) :=
    comb_mirrorWin chi5v hp ha ha2 hSa hlvlD
  -- Abel summation and the change of variable
  have hFkD : Fk X S (w * x) = 0 := by
    unfold Fk
    rw [hlogD, hXr _ (by linarith), mul_zero]
  have hFk1 : Fk X S 1 = 0 := by
    unfold Fk
    rw [Real.log_one, zero_sub, hXl _ (by linarith), mul_zero]
  have hdF : ∀ t ∈ Icc (1 : ℝ) (w * x), HasDerivAt (Fk X S) (Fk' X X' S t) t :=
    fun t ht => hasDerivAt_Fk hXd S (lt_of_lt_of_le one_pos ht.1)
  have hcF : ContinuousOn (Fk' X X' S) (Icc (1 : ℝ) (w * x)) :=
    (continuousOn_Fk' hXc hX'c S).mono (fun t ht => lt_of_lt_of_le one_pos ht.1)
  have hbridge := sum_vonMangoldt_sub_integral_of_hasDerivAt (Fk X S) (Fk' X X' S) h1D hdF hcF
    (measurable_Fk' hXc hX'c S) hFk1 hFkD
  have hbridgeχ : ∑ k ∈ Finset.Icc 1 ⌊w * x⌋₊, Fk X S k * (Λ k * chi5v k)
      = -∫ t in (1 : ℝ)..(w * x), psiGen chi5v t * Fk' X X' S t :=
    sum_weight_eq_neg_integral (fun k => Λ k * chi5v k) (by simp) (Fk X S) (Fk' X X' S) h1D hdF hcF hFkD
  have hcv := integral_errP_Fk'_eq hXc hX'c (c := a + δ) (w := w) hx hw1 hz
  have hcvχ := integral_gen_Fk'_eq (psiGen chi5v) (measurable_psiGen chi5v)
    (fun t ht => (abs_psiGen_le chi5v abs_chi5v_le ht).trans (le_add_of_nonneg_right zero_le_one)) hXc hX'c
    (c := a + δ) (w := w) hx hw1 hz
  rw [← hS] at hcv hcvχ
  have hdχ : dilAvgGen chi5v (kap X X' (a + δ)) w x = ∫ U in (1 : ℝ)..w, psiGen chi5v (x * U) * kap X X' (a + δ) U := rfl
  rw [← hdχ] at hcvχ
  have hpole := integral_pole_eq hXc S (S + a + δ)
  rw [hexpB, integral_pole_mirror_eq_zero hφ hSa (by linarith)] at hpole
  linarith [hτ.1, hτ.2]

/-- Positivity of the golden form at every level x > 1 gives ζ(s) L(s, χ₅) ≠ 0 for Re s > ½. The far pairing on the
mirror window of a short pole-free piece bounds one side of the reader, the one-sided door gives non-vanishing
wherever the pair's multiplier is not zero, and the multiplier is not zero for s ≠ 0, 1; at s = 1 both factors are
nonzero. On the ℚ(√5) route (the golden level chain's door, through the field's Weil criterion). -/
theorem golden_ne_zero_of_pfLevelG (hpos : ∀ x : ℝ, 1 < x → PFLevelG x) (s : ℂ) (hs : 1 / 2 < s.re) :
    riemannZeta s * DirichletCharacter.LFunction RH.Golden.chi5 s ≠ 0 := by
  by_cases hs1 : s = 1
  · rw [hs1]
    exact mul_ne_zero riemannZeta_one_ne_zero (DirichletCharacter.LFunction_apply_one_ne_zero RH.Golden.chi5_ne_one)
  have hden : 0 < |s.im| + 1 := by positivity
  have ha : 0 < min (1 / 8 : ℝ) (1 / (|s.im| + 1)) := lt_min (by norm_num) (by positivity)
  obtain ⟨a, haeq⟩ : ∃ a : ℝ, a = min (1 / 8 : ℝ) (1 / (|s.im| + 1)) := ⟨_, rfl⟩
  rw [← haeq] at ha
  have ha8 : a ≤ 1 / 8 := haeq ▸ min_le_left _ _
  have ha1 : a ≤ 1 / (|s.im| + 1) := haeq ▸ min_le_right _ _
  have haim : a * |s.im| ≤ 1 := by
    have h1 : a * |s.im| ≤ 1 / (|s.im| + 1) * |s.im| := mul_le_mul_of_nonneg_right ha1 (abs_nonneg _)
    have h2 : 1 / (|s.im| + 1) * |s.im| ≤ 1 := by
      rw [div_mul_eq_mul_div, one_mul, div_le_one hden]
      linarith
    linarith
  obtain ⟨φ, hφ, hnn, hmid⟩ := exists_nonneg_bump ha
  have hp := isBump_polePiece hφ
  have hr := isBump_reflect hp
  have hlen : a + a + 2 * (1 / 8 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  have he : 0 < (s.re - 1 / 2) / 2 := by linarith
  have hs0 : s ≠ 0 := by
    intro h
    rw [h, Complex.zero_re] at hs
    linarith
  have hv1 : ContDiff ℝ 1 (polePiece φ) := hp.smooth.of_le (by exact_mod_cast le_top)
  have hXc : Continuous (crossCorr (fun w => polePiece φ (a - w)) (polePiece φ)) :=
    continuous_crossCorr hr.continuous hr.hasCompactSupport hv1 hp.hasCompactSupport
  have hX'c : Continuous (crossCorr (fun w => polePiece φ (a - w)) (deriv (polePiece φ))) :=
    continuous_crossCorr_deriv hr.continuous hr.hasCompactSupport (contDiff_one_deriv_of_smooth hp.smooth)
      hp.hasCompactSupport
  have hL0 : 0 < a + a + 2 * (1 / 8 : ℝ) := by linarith
  have hw1 : 1 < Real.exp (a + a + 2 * (1 / 8 : ℝ)) := Real.one_lt_exp_iff.mpr hL0
  have hw2 : Real.exp (a + a + 2 * (1 / 8 : ℝ)) < 2 := by
    calc Real.exp (a + a + 2 * (1 / 8 : ℝ)) < Real.exp (Real.log 2) := Real.exp_lt_exp.mpr hlen
      _ = 2 := Real.exp_log (by norm_num)
  obtain ⟨C, hC⟩ := pfG_far_bound hpos hφ ha (by norm_num : (0 : ℝ) < 1 / 8) hlen
  refine zeta_mul_L_chi5_ne_zero_of_oneSided
    (kap (crossCorr (fun w => polePiece φ (a - w)) (polePiece φ))
      (crossCorr (fun w => polePiece φ (a - w)) (deriv (polePiece φ))) (a + 1 / 8))
    (continuous_kap hXc hX'c _) (Real.exp (a + a + 2 * (1 / 8 : ℝ))) hw1 hw2 (-1) (Or.inr rfl)
    ((s.re - 1 / 2) / 2) he ⟨max C 0, 1, fun x hx => ?_⟩ s (by linarith) ?_
  · -- one side of the reader, from `pfG_far_bound`
    set P := dilAvgP (kap (crossCorr (fun w => polePiece φ (a - w)) (polePiece φ))
      (crossCorr (fun w => polePiece φ (a - w)) (deriv (polePiece φ))) (a + 1 / 8))
      (Real.exp (a + a + 2 * (1 / 8 : ℝ))) x with hP
    set Q := dilAvgGen chi5v (kap (crossCorr (fun w => polePiece φ (a - w)) (polePiece φ))
      (crossCorr (fun w => polePiece φ (a - w)) (deriv (polePiece φ))) (a + 1 / 8))
      (Real.exp (a + a + 2 * (1 / 8 : ℝ))) x with hQ
    have h := hC x hx
    have hx0 : (0 : ℝ) < x := by linarith
    have hxp : 0 < x ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hx0 _
    have hprod : x ^ (1 / 2 : ℝ) * x ^ (-(1 / 2 : ℝ)) = 1 := by
      rw [← Real.rpow_add hx0]
      norm_num
    have key : -1 * (P + Q) = x ^ (1 / 2 : ℝ) * (-(x ^ (-(1 / 2 : ℝ)) * (P + Q))) := by
      linear_combination (P + Q) * hprod
    calc -1 * (P + Q) = x ^ (1 / 2 : ℝ) * (-(x ^ (-(1 / 2 : ℝ)) * (P + Q))) := key
      _ ≤ x ^ (1 / 2 : ℝ) * max C 0 := mul_le_mul_of_nonneg_left (h.trans (le_max_left _ _)) hxp.le
      _ ≤ x ^ (1 / 2 + (s.re - 1 / 2) / 2) * max C 0 :=
          mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hx (by linarith)) (le_max_right _ _)
      _ = max C 0 * x ^ (1 / 2 + (s.re - 1 / 2) / 2) := mul_comm _ _
  · -- the multiplier of a pole-free piece and its mirror image
    have hX : ∀ r, HasDerivAt (crossCorr (fun w => polePiece φ (a - w)) (polePiece φ))
        (crossCorr (fun w => polePiece φ (a - w)) (deriv (polePiece φ)) r) r :=
      hasDerivAt_crossCorr hr.continuous hr.hasCompactSupport hv1 hp.hasCompactSupport
    rw [dilMult_kap_eq hXc hX'c hX (a + 1 / 8) (by linarith) (crossCorr_zero_left hr hp (by linarith))
        (crossCorr_zero_right hr hp (by linarith)) s,
      integral_cexp_shift_eq_lap (X := crossCorr (fun w => polePiece φ (a - w)) (polePiece φ)) (c := a + 1 / 8)
        (L := a + a + 2 * (1 / 8)) (fun r hr' => crossCorr_zero_left hr hp (by linarith))
        (fun r hr' => crossCorr_zero_right hr hp (by linarith)) (s - 1 / 2),
      lap_crossCorr hr hp, lap_reflect, neg_neg, lap_polePiece hφ]
    have hq : (s - 1 / 2) ^ 2 - 1 / 4 ≠ 0 := by
      have e : (s - 1 / 2) ^ 2 - 1 / 4 = s * (s - 1) := by ring
      rw [e]
      exact mul_ne_zero hs0 (sub_ne_zero.mpr hs1)
    have hmid0 : φ (a / 2) ≠ 0 := by
      rw [hmid]
      exact one_ne_zero
    have him : (s - 1 / 2).im = s.im := by simp
    have hlap : lap φ (s - 1 / 2) ≠ 0 := lap_ne_zero hφ hnn hmid0 (s - 1 / 2) (by rw [him]; exact haim)
    exact mul_ne_zero (neg_ne_zero.mpr hs0) (mul_ne_zero (Complex.exp_ne_zero _)
      (mul_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) (mul_ne_zero hq hlap)) (mul_ne_zero hq hlap)))

/-- The golden field's Weil criterion `WeilCriterionG`: for every zero ρ of ξ with Re ρ ≠ ½ and Im ρ ≠ 0 there are
a level x > 1 and a window G at level x with zero pole moment and `weilFormG x G < 0`. It follows by contraposition
from `golden_ne_zero_of_pfLevelG`. With it the golden level chain's door on the ℚ(√5) route takes the levels as its
only input. -/
theorem weilCriterionG : WeilCriterionG := by
  intro ρ hξ hσ _
  by_contra hne
  have hpos : ∀ x : ℝ, 1 < x → PFLevelG x := by
    intro x hx g hg hp
    by_contra hlt
    exact hne ⟨x, hx, g, hg, hp, not_le.mp hlt⟩
  have hleaf : RH.Hub.Leaf := fun s hs => left_ne_zero_of_mul (golden_ne_zero_of_pfLevelG hpos s hs)
  exact hσ (RH.Hub.leaf_iff_thesisRH.mp hleaf ρ ((RH.Thesis.Xi.xi_zero_iff ρ).mp hξ))

/-- Positivity of the golden form at every level x > 1 gives `RH.Golden.GoldenRH`: ζ(s) L(s, χ₅) ≠ 0 whenever Re
s > ½, so neither ζ nor L(·, χ₅) has a zero right of ½. On the ℚ(√5) route (the golden level chain's door). -/
theorem goldenRH_of_pfLevelG (hPF : ∀ x : ℝ, 1 < x → PFLevelG x) : RH.Golden.GoldenRH :=
  fun s hs => golden_ne_zero_of_pfLevelG hPF s hs

/-- The golden level chain's door with its criterion supplied by `weilCriterionG`: positivity of the golden form at
every level x > 1 gives Mathlib's `RiemannHypothesis`. On the ℚ(√5) route. -/
theorem riemannHypothesis_of_pfLevelG_levels (hPF : ∀ x : ℝ, 1 < x → PFLevelG x) : _root_.RiemannHypothesis :=
  riemannHypothesis_of_pfLevelG weilCriterionG hPF

/-- The golden door from level 3 with its criterion supplied by `weilCriterionG`: `PFLevelG n` at every integer
n ≥ 3 gives Mathlib's `RiemannHypothesis`, with no other hypothesis. On the ℚ(√5) route (the golden level chain's
door); its input is the levels from 3 on. -/
theorem riemannHypothesis_of_pfLevelG_ge_three_levels (hPF : ∀ n : ℕ, 3 ≤ n → PFLevelG n) :
    _root_.RiemannHypothesis :=
  riemannHypothesis_of_pfLevelG_ge_three weilCriterionG hPF

end Criterion


/-! ## Level 4 from a dual certificate

At level 4 the golden form has no prime term, and on windows of zero pole moment it is the integral of ĝ² against the
kernel 2k + log 5. A weighted dual certificate, one pointwise inequality in one real variable, makes it nonnegative,
and with it the golden door starts at level 5. On the ℚ(√5) route (the golden door from a level-4 certificate).
-/

section LevelFour

/-- The golden kernel at level 4: K_G(τ) = 2k(τ) + log 5, twice the archimedean kernel `archKernel` of ζ plus the
conductor term. On the ℚ(√5) route (the golden door from a level-4 certificate). -/
noncomputable def KG (τ : ℝ) : ℝ := 2 * archKernel τ + Real.log 5

/-- At level 4 the two prime sums cancel for a window g at level 4: the terms at 2 and 3 have weight 1 + χ₅ = 0,
and the term at 4 reads the autocorrelation of g at log 4, the edge of its support, where it is 0. So the golden
form at level 4 has no prime term. On the ℚ(√5) route (the golden door from a level-4 certificate). -/
theorem comb_four {g : ℝ → ℝ} (hg : IsWindow 4 g) : primeComb 4 g + primeCombChi5 4 g = 0 := by
  rw [comb_add]
  have h4 : ⌊(4 : ℝ)⌋₊ = 4 := by norm_num
  rw [h4]
  have hedge : autocorr g (Real.log ((4 : ℕ) : ℝ)) = 0 := by
    have := RH.Stitch.B2.autocorr_endpoint_zero (y := 4) (by norm_num) hg
    simpa using this
  apply Finset.sum_eq_zero
  intro n hn
  simp only [Finset.mem_Icc] at hn
  obtain ⟨h1, h2⟩ := hn
  interval_cases n
  · simp
  · norm_num [chi5v]
  · norm_num [chi5v]
  · rw [hedge, mul_zero]

/-- For a window g, ĝ² K_G is integrable on τ > 0, with ĝ the cosine transform of g. On the ℚ(√5) route (the golden
door from a level-4 certificate). -/
theorem integrableOn_sq_KG {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) :
    IntegrableOn (fun τ => cosTransform g τ ^ 2 * KG τ) (Set.Ioi 0) := by
  have h1 : IntegrableOn (fun τ : ℝ => cosTransform g τ ^ 2 * archKernel τ) (Set.Ioi 0) :=
    RH.Bet.integrableOn_sq_arch hg
  have h0 : Integrable (fun τ => cosTransform g τ ^ 2) := RH.Thesis.CC.integrable_cosTransform_sq hg
  have : IntegrableOn (fun τ => 2 * (cosTransform g τ ^ 2 * archKernel τ) + Real.log 5 * cosTransform g τ ^ 2)
      (Set.Ioi 0) := (h1.const_mul 2).add (h0.integrableOn.const_mul _)
  refine this.congr_fun (fun τ _ => ?_) measurableSet_Ioi
  unfold KG; ring

/-- On a window g at level 4 with zero pole moment, `weilFormG 4 g` is (1/π) times the integral of ĝ² K_G over
τ > 0: the spectral form that a level-4 certificate reads. On the ℚ(√5) route (the golden door from a level-4
certificate). -/
theorem weilFormG_four {g : ℝ → ℝ} (hg : IsWindow 4 g) (hM : poleMoment g = 0) :
    weilFormG 4 g = (1 / Real.pi) * ∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ ^ 2 * KG τ := by
  have h := comb_four hg
  have h1 : IntegrableOn (fun τ : ℝ => cosTransform g τ ^ 2 * archKernel τ) (Set.Ioi 0) :=
    RH.Bet.integrableOn_sq_arch hg
  have h0 : Integrable (fun τ => cosTransform g τ ^ 2) := RH.Thesis.CC.integrable_cosTransform_sq hg
  have hsplit : ∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ ^ 2 * KG τ
      = 2 * (∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ ^ 2 * archKernel τ)
        + Real.log 5 * ∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ ^ 2 := by
    have hpt : (fun τ => cosTransform g τ ^ 2 * KG τ)
        = fun τ => 2 * (cosTransform g τ ^ 2 * archKernel τ) + Real.log 5 * cosTransform g τ ^ 2 := by
      funext τ; unfold KG; ring
    rw [hpt, integral_add (h1.const_mul 2) (h0.integrableOn.const_mul _), integral_const_mul, integral_const_mul]
  unfold weilFormG weilForm weilFormChi5
  rw [arch_chi5_split hg, hM, hsplit]
  linear_combination (-2 : ℝ) * h

/-- A weighted dual certificate for the golden form at level 4: finitely many frequencies s_j > log 4 with
coefficients d_j, and a real number c, such that (τ² + ¼)² (K_G(τ) + c · `photonK (log 4) τ`) + Σ_j d_j cos(τ
s_j) ≥ 0 for every τ > 0, where `photonK (log 4)` is the cosine transform of cosh(t/2) on [−log 4, log 4]. On the
ℚ(√5) route (the golden door from a level-4 certificate). -/
structure MagicGW where
  M : ℕ
  d : Fin M → ℝ
  s : Fin M → ℝ
  far : ∀ j, Real.log 4 < s j
  c : ℝ
  lift : ∀ τ, 0 < τ →
    0 ≤ (τ ^ 2 + 1 / 4) ^ 2 * (KG τ + c * RH.Hammer.WeilCohnElkies.photonK (Real.log 4) τ)
      + ∑ j, d j * Real.cos (τ * s j)

/-- A certificate makes the integral of ĝ² K_G over τ > 0 nonnegative for every window g at level 4 with zero pole
moment. Such a window is h/4 − h″ for a window h, so ĝ = (τ² + ¼) ĥ; the `photonK` term reads the pole moment,
which is 0, and the far cosines read 0 against ĥ², leaving the integral of ĥ² against the certificate's nonnegative
function. On the ℚ(√5) route (the golden door from a level-4 certificate). -/
theorem spectral_nonneg_of_magicW (C : MagicGW) {g : ℝ → ℝ} (hg : IsWindow 4 g) (hM : poleMoment g = 0) :
    0 ≤ ∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ ^ 2 * KG τ := by
  obtain ⟨h, hh, hgh⟩ := RH.Thesis.CC.exists_Qpre (by norm_num) hg hM
  have hc : HasCompactSupport h := RH.Thesis.CC.window_hasCompactSupport hh
  have hghat : ∀ τ, cosTransform g τ = (τ ^ 2 + 1 / 4) * cosTransform h τ := by
    intro τ
    have : g = fun w => h w / 4 - deriv (deriv h) w := funext hgh
    rw [this]; exact RH.Thesis.CC.cosTransform_Q hh.smooth hc τ
  obtain ⟨hphI, hph⟩ := RH.Hammer.WeilCohnElkies.photon_reads_pole hg (le_refl (Real.log 4))
  have hintK := integrableOn_sq_KG hg
  have hfar := RH.Hammer.WeilCohnElkies.spectral_cossum_far hh C.d C.s C.far
  have hintS := RH.Hammer.WeilCohnElkies.integrableOn_sq_cossum hh C.d C.s
  set P : ℝ → ℝ := fun τ => RH.Hammer.WeilCohnElkies.photonK (Real.log 4) τ with hPdef
  set S : ℝ → ℝ := fun τ => ∑ j, C.d j * Real.cos (τ * C.s j) with hSdef
  have hKP : IntegrableOn (fun τ => cosTransform g τ ^ 2 * (KG τ + C.c * P τ)) (Set.Ioi 0) := by
    have : IntegrableOn (fun τ => cosTransform g τ ^ 2 * KG τ + C.c * (cosTransform g τ ^ 2 * P τ)) (Set.Ioi 0) :=
      hintK.add (hphI.const_mul _)
    refine this.congr_fun (fun τ _ => ?_) measurableSet_Ioi
    ring
  have h1 : ∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ ^ 2 * (KG τ + C.c * P τ)
      = ∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ ^ 2 * KG τ := by
    have hpt : (fun τ => cosTransform g τ ^ 2 * (KG τ + C.c * P τ))
        = fun τ => cosTransform g τ ^ 2 * KG τ + C.c * (cosTransform g τ ^ 2 * P τ) := by
      funext τ; ring
    have hP' : IntegrableOn (fun τ => C.c * (cosTransform g τ ^ 2 * P τ)) (Set.Ioi 0) := hphI.const_mul _
    rw [hpt, integral_add hintK hP', integral_const_mul, hph, hM]
    ring
  have hLint : IntegrableOn (fun τ => cosTransform h τ ^ 2 *
      ((τ ^ 2 + 1 / 4) ^ 2 * (KG τ + C.c * P τ) + S τ)) (Set.Ioi 0) := by
    have : IntegrableOn (fun τ => cosTransform g τ ^ 2 * (KG τ + C.c * P τ) + cosTransform h τ ^ 2 * S τ)
        (Set.Ioi 0) := hKP.add hintS
    refine this.congr_fun (fun τ _ => ?_) measurableSet_Ioi
    simp only [hghat τ]; ring
  have h2 : ∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ ^ 2 * (KG τ + C.c * P τ)
      = ∫ τ in Set.Ioi (0 : ℝ), cosTransform h τ ^ 2 * ((τ ^ 2 + 1 / 4) ^ 2 * (KG τ + C.c * P τ) + S τ) := by
    have hpt : (fun τ => cosTransform g τ ^ 2 * (KG τ + C.c * P τ))
        = fun τ => cosTransform h τ ^ 2 * ((τ ^ 2 + 1 / 4) ^ 2 * (KG τ + C.c * P τ) + S τ)
          - cosTransform h τ ^ 2 * S τ := by
      funext τ; rw [hghat τ]; ring
    rw [hpt, integral_sub hLint hintS]
    have : ∫ τ in Set.Ioi (0 : ℝ), cosTransform h τ ^ 2 * S τ = 0 := hfar
    rw [this, sub_zero]
  have hnn : 0 ≤ ∫ τ in Set.Ioi (0 : ℝ), cosTransform h τ ^ 2 *
      ((τ ^ 2 + 1 / 4) ^ 2 * (KG τ + C.c * P τ) + S τ) :=
    setIntegral_nonneg measurableSet_Ioi fun τ hτ => mul_nonneg (sq_nonneg _) (C.lift τ hτ)
  rw [← h1, h2]
  exact hnn

/-- A certificate gives `PFLevelG 4`: level 4 of the golden chain from one pointwise inequality in one real
variable. On the ℚ(√5) route (the golden door from a level-4 certificate). -/
theorem pfLevelG_four_of_magicW (C : MagicGW) : PFLevelG 4 := by
  intro g hg hM
  rw [weilFormG_four hg hM]
  exact mul_nonneg (by positivity) (spectral_nonneg_of_magicW C hg hM)

/-- With a certificate, `PFLevelG x` holds at every level 1 < x ≤ 4. On the ℚ(√5) route (the golden door from a
level-4 certificate). -/
theorem pfLevelG_le_four_of_magicW (C : MagicGW) {x : ℝ} (hx : 1 < x) (hx4 : x ≤ 4) : PFLevelG x :=
  pfLevelG_mono hx hx4 (pfLevelG_four_of_magicW C)

/-- The golden door from level 5: a level-4 certificate and `PFLevelG n` at every integer n ≥ 5 give Mathlib's
`RiemannHypothesis`. The certificate is one inequality in one real variable; with it the levels start at 5, the
first integer level past the prime-power term at 4. On the ℚ(√5) route (the golden door from a level-4
certificate). -/
theorem riemannHypothesis_of_magicW_ge_five (C : MagicGW) (hPF : ∀ n : ℕ, 5 ≤ n → PFLevelG n) :
    _root_.RiemannHypothesis := by
  refine riemannHypothesis_of_pfLevelG_ge_three_levels fun n hn => ?_
  rcases Nat.lt_or_ge n 5 with h | h
  · have h1 : (1 : ℝ) < (n : ℝ) := by
      have : 1 < n := by omega
      exact_mod_cast this
    have h4 : (n : ℝ) ≤ 4 := by
      have : n ≤ 4 := by omega
      exact_mod_cast this
    exact pfLevelG_le_four_of_magicW C h1 h4
  · exact hPF n h

end LevelFour

end RH.Bootstrap.GoldenChain
#print axioms RH.Bootstrap.GoldenChain.chi5v_small
#print axioms RH.Bootstrap.GoldenChain.primeCombChi5_eq_of_le
#print axioms RH.Bootstrap.GoldenChain.weilFormG_eq_of_le
#print axioms RH.Bootstrap.GoldenChain.pfLevelG_mono
#print axioms RH.Bootstrap.GoldenChain.comb_add
#print axioms RH.Bootstrap.GoldenChain.comb_lt_four
#print axioms RH.Bootstrap.GoldenChain.weilFormG_lt_four
#print axioms RH.Bootstrap.GoldenChain.arch_chi5_split
#print axioms RH.Bootstrap.GoldenChain.weilFormG_lt_four_pf
#print axioms RH.Bootstrap.GoldenChain.pfLevelG_of_le_two
#print axioms RH.Bootstrap.GoldenChain.weilFormG_lt_four_plancherel
#print axioms RH.Bootstrap.GoldenChain.pfLevelG_lt_four_iff
#print axioms RH.Bootstrap.GoldenChain.thesisRH_of_pfLevelG
#print axioms RH.Bootstrap.GoldenChain.riemannHypothesis_of_pfLevelG
#print axioms RH.Bootstrap.GoldenChain.riemannHypothesis_of_pfLevelG_ge_three
#print axioms RH.Bootstrap.GoldenChain.chi5v_ofReal
#print axioms RH.Bootstrap.GoldenChain.abs_chi5v_le
#print axioms RH.Bootstrap.GoldenChain.sum_chi5v_eq
#print axioms RH.Bootstrap.GoldenChain.abs_sum_chi5v_le
#print axioms RH.Bootstrap.GoldenChain.norm_genF_le'
#print axioms RH.Bootstrap.GoldenChain.differentiableOn_genMellin'
#print axioms RH.Bootstrap.GoldenChain.LFunction_eq_of_one_lt'
#print axioms RH.Bootstrap.GoldenChain.LFunction_eq'
#print axioms RH.Bootstrap.GoldenChain.measurable_blk
#print axioms RH.Bootstrap.GoldenChain.blk_nonneg
#print axioms RH.Bootstrap.GoldenChain.blk_le_one
#print axioms RH.Bootstrap.GoldenChain.blk_eq_zero_of_lt_one
#print axioms RH.Bootstrap.GoldenChain.blk_eq_one
#print axioms RH.Bootstrap.GoldenChain.partS_chi5v
#print axioms RH.Bootstrap.GoldenChain.integral_partS_chi5v_pos
#print axioms RH.Bootstrap.GoldenChain.LFunction_chi5_ne_zero_of_real
#print axioms RH.Bootstrap.GoldenChain.zeta_mul_L_chi5_ne_zero_of_oneSided
#print axioms RH.Bootstrap.GoldenChain.riemannHypothesis_of_oneSided_golden_reader
#print axioms RH.Bootstrap.GoldenChain.weilFormG_eq_of_poleFree
#print axioms RH.Bootstrap.GoldenChain.weilFormG_le_of_poleFree
#print axioms RH.Bootstrap.GoldenChain.pfG_far_bound
#print axioms RH.Bootstrap.GoldenChain.golden_ne_zero_of_pfLevelG
#print axioms RH.Bootstrap.GoldenChain.weilCriterionG
#print axioms RH.Bootstrap.GoldenChain.goldenRH_of_pfLevelG
#print axioms RH.Bootstrap.GoldenChain.riemannHypothesis_of_pfLevelG_levels
#print axioms RH.Bootstrap.GoldenChain.riemannHypothesis_of_pfLevelG_ge_three_levels
#print axioms RH.Bootstrap.GoldenChain.comb_four
#print axioms RH.Bootstrap.GoldenChain.integrableOn_sq_KG
#print axioms RH.Bootstrap.GoldenChain.weilFormG_four
#print axioms RH.Bootstrap.GoldenChain.spectral_nonneg_of_magicW
#print axioms RH.Bootstrap.GoldenChain.pfLevelG_four_of_magicW
#print axioms RH.Bootstrap.GoldenChain.pfLevelG_le_four_of_magicW
#print axioms RH.Bootstrap.GoldenChain.riemannHypothesis_of_magicW_ge_five
