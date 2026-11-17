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
import Vendor.Whole.Nov16.ChiGen
import Vendor.Whole.Nov16.GenDoor
import Vendor.Whole.Nov15.GoldenDoor
import Definitions.Def_RH_Golden_Chi5
import Theorems.Thm_RH_Golden_chi5_ne_one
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

/-! ## The character at real points: `L(t, χ₅) ≠ 0` for real `t > 0` -/

section RealPoints

open Set Filter Topology RH.ChiGen

/-- `chi5v` is the quadratic character mod 5: `chi5v n`, as a complex number, is `χ₅(n)`. Ties the real sequence of
the form to Mathlib's `L(·, χ₅)`. -/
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

/-- `|χ₅(n)| ≤ 1`. A hypothesis of the one-sided door for `ζ · L(·, χ)`. -/
lemma abs_chi5v_le (n : ℕ) : |chi5v n| ≤ 1 := by
  unfold chi5v
  split_ifs <;> norm_num

/-- The partial sums of `χ₅`: `1` when `n ≡ 1`, `−1` when `n ≡ 3`, `0` otherwise (mod 5). They change sign, so the
argument for characters with nonnegative partial sums does not apply as it stands. -/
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

/-- The partial sums of `χ₅` are bounded by `1` in absolute value. -/
lemma abs_sum_chi5v_le (n : ℕ) : |∑ k ∈ Finset.Icc 1 n, chi5v k| ≤ 1 := by
  rw [sum_chi5v_eq]
  split_ifs <;> norm_num

variable {N : ℕ} [NeZero N]

/-- The step function of the partial sums is bounded when the partial sums are bounded in absolute value. -/
lemma norm_genF_le' (c : ℕ → ℝ) {B : ℝ} (hB : ∀ n : ℕ, |∑ k ∈ Finset.Icc 1 n, c k| ≤ B) (x : ℝ) :
    ‖genF c x‖ ≤ B := by
  unfold genF
  by_cases hx : x ∈ Ioi (1 : ℝ)
  · rw [Set.indicator_of_mem hx, Complex.norm_real, Real.norm_eq_abs]
    unfold partS
    exact hB _
  · rw [Set.indicator_of_notMem hx, norm_zero]
    exact le_trans (abs_nonneg _) (hB 0)

/-- `s ↦ s ∫₁^∞ S(x) x^(−s−1) dx` is holomorphic on `Re s > 0` when the partial sums `S` are bounded in absolute
value. -/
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

/-- Summation by parts: `L(s, χ) = s ∫₁^∞ S(x) x^(−s−1) dx` on `Re s > 1`, for partial sums bounded in absolute
value. -/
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

/-- `L(s, χ) = s ∫₁^∞ S(x) x^(−s−1) dx` on `Re s > 0` for a nontrivial character whose partial sums are bounded in
absolute value: both sides are holomorphic there and agree right of `1`. The form used at real points for `χ₅`, whose
partial sums change sign. -/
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

/-- The indicator of the real numbers whose integer part is `1` mod 5. -/
noncomputable def blk (x : ℝ) : ℝ := if ⌊x⌋₊ % 5 = 1 then 1 else 0

/-- `blk` is measurable. -/
lemma measurable_blk : Measurable blk :=
  (measurable_from_nat (f := fun n : ℕ => if n % 5 = 1 then (1 : ℝ) else 0)).comp Nat.measurable_floor

/-- `0 ≤ blk`. -/
lemma blk_nonneg (x : ℝ) : 0 ≤ blk x := by unfold blk; split_ifs <;> norm_num

/-- `blk ≤ 1`. -/
lemma blk_le_one (x : ℝ) : blk x ≤ 1 := by unfold blk; split_ifs <;> norm_num

/-- `blk x = 0` for `x < 1`. -/
lemma blk_eq_zero_of_lt_one {x : ℝ} (hx : x < 1) : blk x = 0 := by
  unfold blk
  rw [Nat.floor_eq_zero.mpr hx]
  norm_num

/-- `blk x = 1` for `1 ≤ x < 2`. -/
lemma blk_eq_one {x : ℝ} (h1 : 1 ≤ x) (h2 : x < 2) : blk x = 1 := by
  unfold blk
  have hf : ⌊x⌋₊ = 1 := (Nat.floor_eq_iff (by linarith)).mpr ⟨by simpa using h1, by norm_num; linarith⟩
  rw [hf]
  norm_num

/-- The partial sums of `χ₅` on the reals are `blk x − blk (x − 2)`: a block and the same block two units later with
the opposite sign. This is what makes the integral against a decreasing weight positive. -/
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

/-- For a measurable, positive, strictly decreasing weight `r` integrable on `(1, ∞)`,
`∫₁^∞ S(x) r(x) dx > 0` with `S` the partial sums of `χ₅`: the integral equals `∫₁^∞ blk(y)(r(y) − r(y + 2)) dy`.
The positivity that the nonnegative-partial-sums argument supplies for other characters. -/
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

/-- `L(t, χ₅) ≠ 0` at every real `t > 0`. The real non-vanishing of `ζ · L(·, χ₅)` right of `½` that the one-sided
door for the golden field's reader needs; it is one of the two inputs of the field's Weil criterion. -/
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

/-! ## The real non-vanishing applied: the two one-sided doors of the golden field -/

section OneSided

open Set RH.ChiGen RH.OneSided RH.GoldenResidue DesertTargetAudit.V305

/-- The one-sided door for the reader `ψ(x) − x + ψ(x, χ₅)`: if one sign of its dilation average is bounded by
`C · x^(½ + e)`, then `ζ(s) · L(s, χ₅) ≠ 0` wherever `Re s > ½ + e` and the multiplier of the average is not zero. The
door for `ζ · L(·, χ)` at `χ₅`, with its hypothesis on real points supplied by `LFunction_chi5_ne_zero_of_real`; what the
field's Weil criterion still needs is the bound on one side, from the far pairing of the golden form. -/
theorem zeta_mul_L_chi5_ne_zero_of_oneSided (k : ℝ → ℝ) (hk : Continuous k) (w : ℝ) (hw1 : 1 < w) (hw2 : w < 2)
    (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) (e : ℝ) (he : 0 < e)
    (hbound : ∃ C X0 : ℝ, ∀ x : ℝ, X0 ≤ x → σ * (dilAvgP k w x + dilAvgGen chi5v k w x) ≤ C * x ^ (1 / 2 + e))
    (s : ℂ) (hs : 1 / 2 + e < s.re) (hK : dilMult k w s ≠ 0) :
    riemannZeta s * DirichletCharacter.LFunction RH.Golden.chi5 s ≠ 0 :=
  ne_zero_of_oneSided_dilAvgPGenZ RH.Golden.chi5 RH.Golden.chi5_ne_one chi5v chi5v_ofReal abs_chi5v_le
    (fun t ht => LFunction_chi5_ne_zero_of_real (by linarith)) k hk w hw1 hw2 σ hσ e he hbound s hs hK

/-- If, for every `ε > 0`, some reader of the golden function (a relation
`D · goldenReg · ∫₁^∞ x^(−s−½) r(x) dx = −N · goldenReg′ + E · goldenReg` with `N` nonzero on `Re s > ½ + ε`) is bounded
on one side by `C · x^ε`, the Riemann hypothesis holds. The golden field's one-sided door with its hypothesis on real
points supplied by `LFunction_chi5_ne_zero_of_real`: its remaining input is the one-sided bound alone. -/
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
