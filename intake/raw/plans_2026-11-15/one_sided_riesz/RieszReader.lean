-- rh-lean's own (2026-11-15; Tom: "can you try it here", "Yes, Riesz door"). The readers of the one-sided door: the sharp
-- error `err0 x = Σ_{n ≤ x} (Λ(n) − 1)` and its iterated integrals `errK k` (the Riesz means of order `k`; a sharp ball in
-- `2k` further dimensions gives this smoothing), their bounds and measurability, the Mellin relation at order 0 from the
-- sealed `RH.Collab.Mellin.LSeries_eq_mellinCont` and `deriv_zetaReg`, and the door: a one-sided bound for one sign gives RH
-- (`riemannHypothesis_of_oneSided_of_rel`, for any order whose Mellin relation is known; order 0 here).
-- Intake only: not built, not in the DAG.
import OneSidedDoor
import Theorems.Thm_RH_Collab_Mellin_LSeries_eq_mellinCont
import Theorems.Thm_RH_Collab_Mellin_deriv_zetaReg
import Theorems.Thm_RH_Collab_Mellin_LSeriesSummable_vonM
import Theorems.«Thm_RH_Collab_Mellin_LSeriesSummable_one'»
import Theorems.Thm_RH_Collab_Mellin_measurable_psum
import Theorems.Thm_RH_Collab_Mellin_locallyIntegrable_psum
import Theorems.Thm_RH_riemann_hypothesis_of_zeta_ne_zero

set_option autoImplicit false
noncomputable section

namespace RH.OneSided

open MeasureTheory Set Filter Topology
open RH.Collab.Mellin DesertTargetAudit.V305
open scoped ArithmeticFunction

/-! ### The readers -/

/-- The sharp error `Σ_{n ≤ x} (Λ(n) − 1) = ψ(x) − ⌊x⌋`. -/
def err0 (x : ℝ) : ℝ := ∑ k ∈ Finset.Icc 1 ⌊x⌋₊, (Λ k - 1)

/-- The sharp error integrated `k` times from `1`: the Riesz mean of order `k` of the error. -/
def errK : ℕ → ℝ → ℝ
  | 0 => err0
  | k + 1 => fun x => ∫ t in (1 : ℝ)..x, errK k t

/-- The order-`k` reader in the Mellin normalisation: `errK k x / x^(k + ½)`. -/
def reader (k : ℕ) (x : ℝ) : ℝ := errK k x * x ^ (-((k : ℝ) + 1 / 2))

/-- The denominator `s (s + 1) ⋯ (s + k)` of the order-`k` multiplier. -/
def Dk : ℕ → ℂ → ℂ
  | 0 => fun s => s
  | k + 1 => fun s => Dk k s * (s + ((k + 1 : ℕ) : ℂ))

lemma errK_succ (k : ℕ) (x : ℝ) : errK (k + 1) x = ∫ t in (1 : ℝ)..x, errK k t := rfl

/-! ### Bounds, measurability -/

lemma abs_term_le (k : ℕ) (hk : 1 ≤ k) : |Λ k - 1| ≤ (k : ℝ) := by
  have h0 : 0 ≤ Λ k := ArithmeticFunction.vonMangoldt_nonneg
  have h1 : Λ k ≤ Real.log k := ArithmeticFunction.vonMangoldt_le_log
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h2 : Real.log k ≤ k - 1 := Real.log_le_sub_one_of_pos (by linarith)
  rw [abs_le]
  constructor <;> linarith

lemma abs_err0_le {x : ℝ} (hx : 0 ≤ x) : |err0 x| ≤ x ^ 2 := by
  unfold err0
  have hn : ((⌊x⌋₊ : ℕ) : ℝ) ≤ x := Nat.floor_le hx
  calc |∑ k ∈ Finset.Icc 1 ⌊x⌋₊, (Λ k - 1)|
      ≤ ∑ k ∈ Finset.Icc 1 ⌊x⌋₊, |Λ k - 1| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k ∈ Finset.Icc 1 ⌊x⌋₊, ((⌊x⌋₊ : ℕ) : ℝ) := Finset.sum_le_sum (fun k hk => by
        have hk1 := Finset.mem_Icc.mp hk
        exact (abs_term_le k hk1.1).trans (by exact_mod_cast hk1.2))
    _ = (⌊x⌋₊ : ℝ) * (⌊x⌋₊ : ℝ) := by simp
    _ ≤ x * x := mul_le_mul hn hn (Nat.cast_nonneg _) hx
    _ = x ^ 2 := by ring

lemma err0_cast (x : ℝ) : ((err0 x : ℝ) : ℂ) = psum (vonM - 1) x := by
  simp [err0, psum, vonM]

lemma err0_eq_re : err0 = fun x => (psum (vonM - 1) x).re := by
  funext x
  rw [← err0_cast]
  simp

lemma measurable_err0 : Measurable err0 := by
  rw [err0_eq_re]
  exact Complex.measurable_re.comp (measurable_psum _)

lemma locallyIntegrable_err0 : LocallyIntegrable err0 := by
  rw [err0_eq_re]
  intro x
  obtain ⟨s, hs, hi⟩ := locallyIntegrable_psum (vonM - 1) x
  exact ⟨s, hs, hi.re⟩

lemma intervalIntegrable_of_loc {f : ℝ → ℝ} (hf : LocallyIntegrable f) (a b : ℝ) :
    IntervalIntegrable f volume a b :=
  (hf.integrableOn_isCompact isCompact_uIcc).intervalIntegrable

lemma locallyIntegrable_errK (k : ℕ) : LocallyIntegrable (errK k) := by
  induction k with
  | zero => exact locallyIntegrable_err0
  | succ k ih =>
    have hc : Continuous (fun x => ∫ t in (1 : ℝ)..x, errK k t) :=
      intervalIntegral.continuous_primitive (fun a b => intervalIntegrable_of_loc ih a b) 1
    exact hc.locallyIntegrable

lemma measurable_errK (k : ℕ) : Measurable (errK k) := by
  cases k with
  | zero => exact measurable_err0
  | succ k =>
    have hc : Continuous (fun x => ∫ t in (1 : ℝ)..x, errK k t) :=
      intervalIntegral.continuous_primitive (fun a b => intervalIntegrable_of_loc (locallyIntegrable_errK k) a b) 1
    exact hc.measurable

/-- `|errK k x| ≤ x^(k+2)` for `x ≥ 1` (a crude bound; it only fixes where the Mellin integrals converge). -/
lemma abs_errK_le (k : ℕ) : ∀ x : ℝ, 1 ≤ x → |errK k x| ≤ x ^ (k + 2) := by
  induction k with
  | zero =>
    intro x hx
    have h := abs_err0_le (by linarith : (0 : ℝ) ≤ x)
    simpa [errK] using h
  | succ k ih =>
    intro x hx
    have hint : IntervalIntegrable (errK k) volume 1 x := intervalIntegrable_of_loc (locallyIntegrable_errK k) 1 x
    have hpow : IntervalIntegrable (fun t : ℝ => t ^ (k + 2)) volume 1 x :=
      (continuous_pow (k + 2)).intervalIntegrable _ _
    have hx1 : (1 : ℝ) ≤ x ^ (k + 3) := one_le_pow₀ hx
    rw [errK_succ]
    calc |∫ t in (1 : ℝ)..x, errK k t|
        ≤ ∫ t in (1 : ℝ)..x, |errK k t| := intervalIntegral.abs_integral_le_integral_abs hx
      _ ≤ ∫ t in (1 : ℝ)..x, t ^ (k + 2) :=
          intervalIntegral.integral_mono_on hx hint.abs hpow (fun t ht => ih t ht.1)
      _ = (x ^ (k + 3) - 1) / ((k : ℝ) + 3) := by
          rw [_root_.integral_pow]
          simp only [one_pow]
          push_cast
          ring_nf
      _ ≤ x ^ (k + 3) - 1 := div_le_self (by linarith) (by
          have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
          linarith)
      _ ≤ x ^ (k + 1 + 2) := by
          have : k + 1 + 2 = k + 3 := by ring
          rw [this]
          linarith

/-- `|reader k x| ≤ x^(3/2)` for `x ≥ 1`. -/
lemma abs_reader_le (k : ℕ) {x : ℝ} (hx : 1 ≤ x) : |reader k x| ≤ x ^ (3 / 2 : ℝ) := by
  have hx0 : 0 < x := by linarith
  unfold reader
  rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hx0 _)]
  calc |errK k x| * x ^ (-((k : ℝ) + 1 / 2))
      ≤ x ^ (k + 2) * x ^ (-((k : ℝ) + 1 / 2)) :=
        mul_le_mul_of_nonneg_right (abs_errK_le k x hx) (Real.rpow_pos_of_pos hx0 _).le
    _ = x ^ (3 / 2 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_add hx0]
        congr 1
        push_cast
        ring

lemma locallyIntegrableOn_reader (k : ℕ) : LocallyIntegrableOn (reader k) (Ioi 1) := by
  have h1 : LocallyIntegrableOn (errK k) (Ioi 1) := (locallyIntegrable_errK k).locallyIntegrableOn _
  have h2 : ContinuousOn (fun x : ℝ => x ^ (-((k : ℝ) + 1 / 2))) (Ioi 1) := fun x hx =>
    (Real.continuousAt_rpow_const x _ (Or.inl (by
      have : (1 : ℝ) < x := hx
      linarith))).continuousWithinAt
  exact h1.mul_continuousOn h2 isOpen_Ioi.isLocallyClosed

/-- The Mellin integrand of the reader, in terms of `errK`. -/
lemma tailFun_reader (k : ℕ) (s : ℂ) {x : ℝ} (hx : 0 < x) :
    tailFun (reader k) s x = (x : ℂ) ^ (-(s + (k : ℂ) + 1)) * ((errK k x : ℝ) : ℂ) := by
  have hx' : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  simp only [tailFun, reader]
  rw [Complex.ofReal_mul, Complex.ofReal_cpow hx.le, mul_comm ((errK k x : ℝ) : ℂ), ← mul_assoc,
    ← Complex.cpow_add _ _ hx']
  congr 2
  push_cast
  ring

/-- The reader's Mellin integral converges at `s = 3`. -/
lemma integrableOn_tailFun_reader (k : ℕ) : IntegrableOn (tailFun (reader k) ((3 : ℝ) : ℂ)) (Ioi 1) := by
  have hmeas : AEStronglyMeasurable (reader k) (volume.restrict (Ioi (1 : ℝ))) :=
    (locallyIntegrableOn_reader k).aestronglyMeasurable
  refine Integrable.mono' (integrableOn_Ioi_rpow_of_lt (a := -2) (by norm_num) one_pos)
    (aesm_tailFun _ hmeas _) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hx1 : (1 : ℝ) < x := hx
  have hx0 : (0 : ℝ) < x := by linarith
  rw [norm_tailFun _ _ hx0, Complex.ofReal_re]
  calc x ^ (-(3 : ℝ) - 1 / 2) * |reader k x|
      ≤ x ^ (-(3 : ℝ) - 1 / 2) * x ^ (3 / 2 : ℝ) :=
        mul_le_mul_of_nonneg_left (abs_reader_le k hx1.le) (Real.rpow_pos_of_pos hx0 _).le
    _ = x ^ (-2 : ℝ) := by
        rw [← Real.rpow_add hx0]
        norm_num

/-! ### The multiplier's denominator -/

lemma differentiable_Dk (k : ℕ) : Differentiable ℂ (Dk k) := by
  induction k with
  | zero => exact differentiable_id
  | succ k ih => exact ih.mul (differentiable_id.add_const _)

lemma Dk_real_ne_zero (k : ℕ) {t : ℝ} (ht : 0 < t) : Dk k (t : ℂ) ≠ 0 := by
  induction k with
  | zero => exact Complex.ofReal_ne_zero.mpr ht.ne'
  | succ k ih =>
    refine mul_ne_zero ih ?_
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_add]
    exact Complex.ofReal_ne_zero.mpr (by positivity)

/-! ### The Mellin relation at order 0 -/

/-- `s · zetaReg(s) · ∫₁^∞ x^(−s−1) err0(x) dx = −zetaReg′(s) − zetaSing(s) zetaReg(s)` for `Re s > 2`: the sealed
Abel-summation identity and the sealed derivative of `zetaReg`. -/
theorem reader_rel_zero {s : ℂ} (hs : 2 < s.re) :
    Dk 0 s * zetaReg s * tailMellin (reader 0) s = -deriv zetaReg s - zetaSing s * zetaReg s := by
  have h1 : 1 < s.re := by linarith
  have hO : psum (vonM - 1) =O[atTop] fun x : ℝ => x ^ (2 : ℝ) := by
    refine Asymptotics.IsBigO.of_bound 1 ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    rw [← err0_cast, Complex.norm_real, Real.norm_eq_abs, one_mul, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg hx _), Real.rpow_two]
    exact abs_err0_le hx
  have hS : LSeriesSummable (vonM - 1) s := (LSeriesSummable_vonM h1).sub (LSeriesSummable_one' h1)
  have hL := LSeries_eq_mellinCont (vonM - 1) (by norm_num : (0 : ℝ) ≤ 2) hO hs hS
  have hsub : LSeries (vonM - 1) s = LSeries vonM s - LSeries 1 s :=
    LSeries_sub (LSeriesSummable_vonM h1) (LSeriesSummable_one' h1)
  have hT : tailMellin (reader 0) s = ∫ x in Ioi (1 : ℝ), psum (vonM - 1) x * (x : ℂ) ^ (-(s + 1)) := by
    unfold tailMellin
    refine setIntegral_congr_fun measurableSet_Ioi (fun x hx => ?_)
    have hx0 : (0 : ℝ) < x := lt_trans one_pos hx
    have := tailFun_reader 0 s hx0
    simp only [tailFun] at this
    rw [this, ← err0_cast]
    simp only [errK, Nat.cast_zero, add_zero]
    ring
  have hd := deriv_zetaReg h1
  have hm : s * tailMellin (reader 0) s = LSeries vonM s - LSeries 1 s := by
    rw [hT, ← hsub, hL]
    rfl
  show s * zetaReg s * tailMellin (reader 0) s = _
  rw [hd]
  linear_combination zetaReg s * hm

/-! ### The door, for any order whose Mellin relation is known -/

/-- **A one-sided bound for one sign gives RH**, for a reader of order `k` whose Mellin relation holds: if for one sign
`σ` and every `ε > 0` there are `C, X0` with `σ · errK k x ≤ C · x^(k + ½ + ε)` for all `x ≥ X0`, then RH.
Proof path: the Riesz-smoothed form of Seth Schultz's V305 premise (one fixed sign suffices). -/
theorem riemannHypothesis_of_oneSided_of_rel (k : ℕ)
    (hrel : ∀ s : ℂ, (3 : ℝ) < s.re →
      Dk k s * zetaReg s * tailMellin (reader k) s = -deriv zetaReg s - zetaSing s * zetaReg s)
    (σ : ℝ) (hσ : σ = 1 ∨ σ = -1)
    (hbound : ∀ ε : ℝ, 0 < ε → ∃ C X0 : ℝ, ∀ x : ℝ, X0 ≤ x →
      σ * errK k x ≤ C * x ^ ((k : ℝ) + 1 / 2 + ε)) : RiemannHypothesis := by
  refine RH.riemann_hypothesis_of_zeta_ne_zero (fun s hs => ?_)
  rcases le_or_gt 1 s.re with h1 | h1
  · exact riemannZeta_ne_zero_of_one_le_re h1
  have hs1 : s ≠ 1 := by
    intro h
    rw [h] at h1
    simp at h1
  set ε : ℝ := (s.re - 1 / 2) / 2 with hεdef
  have hε : 0 < ε := by rw [hεdef]; linarith
  obtain ⟨C, X0, hC⟩ := hbound ε hε
  have habsσ : |σ| = 1 := by rcases hσ with h | h <;> simp [h]
  -- the bound for every `x > 1`, with a larger constant
  set X1 : ℝ := max X0 1 with hX1
  set K : ℝ := X1 ^ (3 / 2 : ℝ) with hK
  have hK0 : 0 ≤ K := Real.rpow_nonneg (le_trans zero_le_one (le_max_right _ _)) _
  have hone : ∀ x : ℝ, 1 < x → σ * reader k x ≤ max C K * x ^ ε := by
    intro x hx
    have hx0 : 0 < x := by linarith
    have hxε : 1 ≤ x ^ ε := Real.one_le_rpow hx.le hε.le
    rcases le_or_gt X0 x with hX | hX
    · have h1' := hC x hX
      have hp : 0 < x ^ (-((k : ℝ) + 1 / 2)) := Real.rpow_pos_of_pos hx0 _
      calc σ * reader k x = (σ * errK k x) * x ^ (-((k : ℝ) + 1 / 2)) := by unfold reader; ring
        _ ≤ (C * x ^ ((k : ℝ) + 1 / 2 + ε)) * x ^ (-((k : ℝ) + 1 / 2)) :=
            mul_le_mul_of_nonneg_right h1' hp.le
        _ = C * x ^ ε := by
            rw [mul_assoc, ← Real.rpow_add hx0]
            congr 2
            ring
        _ ≤ max C K * x ^ ε := mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)
    · have hxX1 : x ≤ X1 := le_trans hX.le (le_max_left _ _)
      calc σ * reader k x ≤ |σ * reader k x| := le_abs_self _
        _ = |reader k x| := by rw [abs_mul, habsσ, one_mul]
        _ ≤ x ^ (3 / 2 : ℝ) := abs_reader_le k hx.le
        _ ≤ K := Real.rpow_le_rpow hx0.le hxX1 (by norm_num)
        _ ≤ K * x ^ ε := le_mul_of_one_le_right hK0 hxε
        _ ≤ max C K * x ^ ε := mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith)
  have hz := zetaReg_ne_zero_of_oneSided (reader k) (Dk k) (differentiable_Dk k)
    (fun t ht => Dk_real_ne_zero k (by linarith)) (locallyIntegrableOn_reader k) 3
    (integrableOn_tailFun_reader k) hrel σ hσ ε (max C K) hε hone s (by rw [hεdef]; linarith)
  rw [zetaReg_of_ne hs1] at hz
  exact right_ne_zero_of_mul hz

/-- **The sharp case (order 0): a one-sided bound on `Σ_{n ≤ x} (Λ(n) − 1)` gives RH.** If for one sign `σ` and every
`ε > 0`, `σ · (ψ(x) − ⌊x⌋) ≤ C · x^(½ + ε)` for all large `x`, then RH. Proof path: Landau's one-sided theorem for the
prime sum, the sharp-cutoff case of the Riesz door. -/
theorem riemannHypothesis_of_oneSided_sharp (σ : ℝ) (hσ : σ = 1 ∨ σ = -1)
    (hbound : ∀ ε : ℝ, 0 < ε → ∃ C X0 : ℝ, ∀ x : ℝ, X0 ≤ x → σ * err0 x ≤ C * x ^ (1 / 2 + ε)) :
    RiemannHypothesis := by
  refine riemannHypothesis_of_oneSided_of_rel 0 (fun s hs => reader_rel_zero (by linarith)) σ hσ ?_
  intro ε hε
  obtain ⟨C, X0, h⟩ := hbound ε hε
  refine ⟨C, X0, fun x hx => ?_⟩
  simpa [errK] using h x hx

end RH.OneSided

#print axioms RH.OneSided.reader_rel_zero
#print axioms RH.OneSided.riemannHypothesis_of_oneSided_of_rel
#print axioms RH.OneSided.riemannHypothesis_of_oneSided_sharp
