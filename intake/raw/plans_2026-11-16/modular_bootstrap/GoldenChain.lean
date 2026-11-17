/-
`RH.Bootstrap.GoldenChain` — the level chain of the form of `ℚ(√5)`: the form `weilFormG = weilForm + weilFormChi5` of
`ζ · L(·, χ₅)`, its photon-free levels `PFLevelG`, the primes that enter it, the form below level 4 (no primes; the
archimedean kernel raised by `log √5`), the levels up to 2, and the door from the levels to Mathlib's `RiemannHypothesis`
given the field's Weil criterion.
-/
import Mathlib
import Theorems.Thm_RH_Thesis_Transfer_weilForm_eq_of_le
import Theorems.Thm_RH_Hammer_WeilCohnElkies_autocorr_eq_zero_of_far
import Theorems.Thm_RH_Thesis_CC_integrable_cosTransform_sq
import Theorems.Thm_RH_Bet_integrableOn_sq_arch
import Theorems.Thm_RH_Stitch_B2_photonFree_le_two
import Theorems.Thm_RH_Stitch_B2_primeComb_eq_zero_of_le_two
import Theorems.Thm_RH_Thesis_Base_plancherel_window
import Theorems.Thm_RH_Thesis_Xi_xi_zero_iff
import Theorems.Thm_RH_Thesis_xiZero_im_ne_zero
import Theorems.Thm_RH_Connections_thesisRH_iff_rh

namespace RH.Bootstrap.GoldenChain

open RH.Thesis MeasureTheory
open scoped ArithmeticFunction

/-- The values of the quadratic character mod 5 as real numbers: `1` at `±1`, `−1` at `±2`, `0` at multiples of 5. -/
def chi5v (n : ℕ) : ℝ := if n % 5 = 1 ∨ n % 5 = 4 then 1 else if n % 5 = 0 then 0 else -1

/-- The archimedean kernel of `L(·, χ₅)`: the character is even, so it is `ζ`'s kernel plus the conductor term `log 5`. -/
noncomputable def archKernelChi5 (τ : ℝ) : ℝ := archKernel τ + Real.log 5

/-- The twisted prime comb `Σ_{n ≤ x} Λ(n) χ₅(n) n^{−1/2} A_g(log n)`. -/
noncomputable def primeCombChi5 (x : ℝ) (g : ℝ → ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, Λ n * chi5v n / Real.sqrt (n : ℝ) * autocorr g (Real.log (n : ℝ))

/-- The Weil form of `L(·, χ₅)` at level `x` (no pole term). -/
noncomputable def weilFormChi5 (x : ℝ) (g : ℝ → ℝ) : ℝ :=
  (1 / Real.pi) * (∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ ^ 2 * archKernelChi5 τ) - 2 * primeCombChi5 x g

/-- The Weil form of `ζ_{ℚ(√5)} = ζ · L(·, χ₅)` at level `x`. -/
noncomputable def weilFormG (x : ℝ) (g : ℝ → ℝ) : ℝ := weilForm x g + weilFormChi5 x g

/-- Photon-free positivity of the golden form at one level. -/
def PFLevelG (x : ℝ) : Prop :=
  ∀ g : ℝ → ℝ, IsWindow x g → poleMoment g = 0 → 0 ≤ weilFormG x g

/-- The Weil criterion of the golden field: an off-line zero of `ξ` gives an even window of zero pole moment, at some
level, on which the golden form is negative. -/
def WeilCriterionG : Prop :=
  ∀ ρ : ℂ, RH.Thesis.Xi.xi ρ = 0 → ρ.re ≠ 1 / 2 → ρ.im ≠ 0 →
    ∃ x : ℝ, 1 < x ∧ ∃ G : ℝ → ℝ, IsWindow x G ∧ poleMoment G = 0 ∧ weilFormG x G < 0

/-- The character at the first integers: `χ₅(2) = χ₅(3) = −1`, `χ₅(4) = 1`, `χ₅(5) = 0`, `χ₅(11) = 1`. The primes 2 and
3 are inert in the golden field, 5 is ramified, 11 is the first split prime; this fixes which terms the form has. -/
theorem chi5v_small :
    chi5v 1 = 1 ∧ chi5v 2 = -1 ∧ chi5v 3 = -1 ∧ chi5v 4 = 1 ∧ chi5v 5 = 0 ∧ chi5v 7 = -1 ∧ chi5v 9 = 1 ∧
      chi5v 11 = 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num [chi5v]

/-- For a window at level `y ≤ x`, the twisted comb at level `x` is the twisted comb at level `y`. Needed for the
monotonicity of the levels. -/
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

/-- For a window at level `y ≤ x`, `weilFormG x g = weilFormG y g`. Needed for the monotonicity of the levels. -/
theorem weilFormG_eq_of_le {x y : ℝ} (hy : 1 < y) (hyx : y ≤ x) {g : ℝ → ℝ} (hg : IsWindow y g) :
    weilFormG x g = weilFormG y g := by
  unfold weilFormG weilFormChi5
  rw [RH.Thesis.Transfer.weilForm_eq_of_le hy hyx hg, primeCombChi5_eq_of_le hy hyx hg]

/-- `PFLevelG x` gives `PFLevelG y` for `1 < y ≤ x`. The door then needs the integer levels only. -/
theorem pfLevelG_mono {x y : ℝ} (hy : 1 < y) (hyx : y ≤ x) (h : PFLevelG x) : PFLevelG y := by
  intro g hg hM
  have hgx : IsWindow x g := ⟨hg.smooth, hg.even, fun w hw => hg.support w (by
    have := Real.log_le_log (by linarith) hyx; linarith)⟩
  rw [← weilFormG_eq_of_le hy hyx hg]
  exact h g hgx hM

/-- The two combs together: `Σ_{n ≤ x} Λ(n)(1 + χ₅(n)) n^{−1/2} A_g(log n)`. A prime power with `χ₅ = −1` drops out:
this is the pairing of a term with its twisted copy, at the level of the form. -/
theorem comb_add (x : ℝ) (g : ℝ → ℝ) :
    primeComb x g + primeCombChi5 x g
      = ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, Λ n * (1 + chi5v n) / Real.sqrt (n : ℝ) * autocorr g (Real.log (n : ℝ)) := by
  unfold primeComb primeCombChi5
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ => ?_
  ring

/-- Below level 4 the two combs cancel: `primeComb x g + primeCombChi5 x g = 0` for `0 ≤ x < 4`. The primes 2 and 3 are
inert, so the golden form has no prime term before the norm `4`. -/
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

/-- Below level 4, `weilFormG x g = 2M₀(g)² + (1/π)∫ĝ² k + (1/π)∫ĝ² (k + log 5)`: the pole term and the two archimedean
terms, with no prime term. -/
theorem weilFormG_lt_four {x : ℝ} (h0 : 0 ≤ x) (h4 : x < 4) (g : ℝ → ℝ) :
    weilFormG x g = 2 * poleMoment g ^ 2
      + (1 / Real.pi) * (∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ ^ 2 * archKernel τ)
      + (1 / Real.pi) * (∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ ^ 2 * archKernelChi5 τ) := by
  have h := comb_lt_four h0 h4 g
  unfold weilFormG weilForm weilFormChi5
  linarith

/-- For a window, `∫ĝ² (k + log 5) = ∫ĝ² k + log 5 · ∫ĝ²` on `(0, ∞)`. Splits the conductor term off the twisted
archimedean integral. -/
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

/-- Below level 4, on a window of zero pole moment, `weilFormG x g = (2/π) ∫ĝ² (k + ½ log 5)`: twice the form of the
archimedean kernel raised by `log √5`. Once the inert primes have cancelled, the conductor `√5` is what the golden form
adds to `ζ`'s archimedean term. -/
theorem weilFormG_lt_four_pf {x : ℝ} (h0 : 0 ≤ x) (h4 : x < 4) {g : ℝ → ℝ} (hg : IsWindow x g)
    (hM : poleMoment g = 0) :
    weilFormG x g = (2 / Real.pi) * ((∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ ^ 2 * archKernel τ)
      + Real.log 5 / 2 * ∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ ^ 2) := by
  rw [weilFormG_lt_four h0 h4 g, arch_chi5_split hg, hM]
  ring

/-- Up to level 2 the golden form is positive on windows of zero pole moment: `PFLevelG x` for `1 < x ≤ 2`. There the
form is twice `ζ`'s (no primes at either) plus `(log 5/π)∫ĝ²`. These are the proved levels of the chain. -/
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

/-- Below level 4, on a window of zero pole moment, `weilFormG x g = (2/π)∫ĝ² k + log 5 · ∫g²`. By Plancherel the
conductor term is `log 5` times the window's square norm: the golden form is twice the archimedean form plus that. -/
theorem weilFormG_lt_four_plancherel {x : ℝ} (h0 : 0 ≤ x) (h4 : x < 4) {g : ℝ → ℝ} (hg : IsWindow x g)
    (hM : poleMoment g = 0) :
    weilFormG x g = (2 / Real.pi) * (∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ ^ 2 * archKernel τ)
      + Real.log 5 * ∫ w, g w ^ 2 := by
  rw [weilFormG_lt_four_pf h0 h4 hg hM, RH.Thesis.Base.plancherel_window hg]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp

/-- Below level 4, `PFLevelG x` holds iff `(2/π)∫ĝ² k ≥ −log 5 · ∫g²` on every window of zero pole moment. The open
levels between 2 and 4 are this one inequality for the archimedean form, with no prime in it. -/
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

/-- The criterion and `PFLevelG` at every level give the thesis's Riemann hypothesis. -/
theorem thesisRH_of_pfLevelG (hW : WeilCriterionG) (hPF : ∀ x : ℝ, 1 < x → PFLevelG x) :
    RH.Thesis.RiemannHypothesis := by
  intro s hs
  by_contra hne
  have hxi : RH.Thesis.Xi.xi s = 0 := (RH.Thesis.Xi.xi_zero_iff s).mpr hs
  obtain ⟨x, hx, G, hG, hG0, hneg⟩ := hW s hxi hne (RH.Thesis.xiZero_im_ne_zero hxi)
  have := hPF x hx G hG hG0
  linarith

/-- The golden door: the criterion and `PFLevelG` at every level give Mathlib's `RiemannHypothesis`. Its inputs are the
field's criterion and the levels. -/
theorem riemannHypothesis_of_pfLevelG (hW : WeilCriterionG) (hPF : ∀ x : ℝ, 1 < x → PFLevelG x) :
    _root_.RiemannHypothesis :=
  RH.Connections.thesisRH_iff_rh.mp (thesisRH_of_pfLevelG hW hPF)

/-- The golden door from level 3: the levels up to 2 hold, so the criterion and `PFLevelG n` at every integer `n ≥ 3`
give Mathlib's `RiemannHypothesis`. -/
theorem riemannHypothesis_of_pfLevelG_ge_three (hW : WeilCriterionG) (hPF : ∀ n : ℕ, 3 ≤ n → PFLevelG n) :
    _root_.RiemannHypothesis := by
  refine riemannHypothesis_of_pfLevelG hW fun x hx => ?_
  rcases le_or_gt x 2 with h2 | h2
  · exact pfLevelG_of_le_two hx h2
  · have hn : 3 ≤ ⌈x⌉₊ := by
      have : 2 < ⌈x⌉₊ := Nat.lt_ceil.mpr (by exact_mod_cast h2)
      omega
    exact pfLevelG_mono hx (Nat.le_ceil x) (hPF _ hn)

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
