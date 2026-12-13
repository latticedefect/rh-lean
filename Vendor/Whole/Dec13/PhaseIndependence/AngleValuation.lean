import Mathlib
import Vendor.Dec13.PhaseIndependence
import Theorems.Thm_RH_PhaseIndependence_heckeAngle_spec
import Theorems.Thm_RH_PhaseIndependence_holonomy_of_logIndependence
import Theorems.Thm_RH_PhaseIndependence_relation_iff_multiplicative

/-!
# AngleValuation: Hecke angles at distinct primes are linearly independent over `π`

Tom, 2026-12-13: "Wire the valuation lemma for Delta's angles".

A Hecke value `t` at `q = pᵐ` with `t² ≤ 4q` has the angle `θ = arccos(t/(2√q))` (`heckeAngle`) and the Satake roots
`α = √q e^{iθ}`, `β = √q e^{−iθ}`: `α + β = t`, `αβ = q` (`satake_add`, `satake_mul`), algebraic (`satake_mem_qbar`), and
`e^{2iθ} = α/β`. Embed the algebraic numbers into `PadicAlgCl p` (Mathlib: the algebraic closure of `ℚ_p` with its ultrametric
norm) and compare norms:

* `norm_eq_one_of_add_mul`: in an ultrametric field, roots of `X² − tX + c` with `‖t‖ ≤ 1`, `‖c‖ = 1` both have norm `1`; so at a
  prime `p'` other than `p` the Satake roots are units and `α/β` has norm `1`.
* `norm_sq_le_of_norm_eq`: if the two roots have the same norm then `‖t‖² ≤ ‖c‖`; at `p` this is `pᵐ ∣ t²`. So if `pᵐ ∤ t²`,
  `α/β` does not have norm `1` at `p`.

Hence (`heckeAngles_mult_indep`): for distinct primes `pⱼ` and `pⱼ^{mⱼ} ∤ tⱼ²`, a relation `(Π e^{iθⱼ nⱼ})² = 1` forces every
`nⱼ = 0`, and with `relation_iff_multiplicative` (`heckeAngles_linearIndependent`) `π, θ₁, …, θ_k` are linearly independent
over `ℚ`: the hypothesis of `holonomy_of_logIndependence`, now proved. `holonomy_heckeAngles_of_logIndependence`: under
`OAILogIndependence` they are algebraically independent. Instance: `golden_matter_linearIndependent` (the five golden-twist
eigenvalues `20, 90, −90, 252, −220` at `2², 3², 5, 11, 19`, weight 6).
-/

set_option autoImplicit false

noncomputable section

namespace RH.PhaseIndependence

open scoped Real
open Complex Polynomial

local notation "ℚ̄" => algebraicClosure ℚ ℂ

/-! ## 1. Two roots in an ultrametric field -/

/-- **Units at the other primes**: in an ultrametric field, if `r + s = t`, `rs = c`, `‖t‖ ≤ 1` and `‖c‖ = 1`, then
`‖r‖ = ‖s‖ = 1`. -/
theorem norm_eq_one_of_add_mul {F : Type*} [NormedField F] [IsUltrametricDist F] {r s t c : F}
    (hsum : r + s = t) (hprod : r * s = c) (ht : ‖t‖ ≤ 1) (hc : ‖c‖ = 1) : ‖r‖ = 1 ∧ ‖s‖ = 1 := by
  have hrs : ‖r‖ * ‖s‖ = 1 := by rw [← norm_mul, hprod, hc]
  have key : ∀ {x y : F}, x + y = t → ‖x‖ * ‖y‖ = 1 → ‖x‖ ≤ 1 := by
    intro x y hxy hm
    by_contra hlt
    push Not at hlt
    have hy : ‖y‖ < 1 := by nlinarith [norm_nonneg y]
    have hne : ‖x‖ ≠ ‖y‖ := by intro e; linarith
    have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hne
    rw [hxy, max_eq_left (by linarith)] at this
    linarith
  have h1 := key hsum hrs
  have h2 := key (by rw [add_comm]; exact hsum) (by rw [mul_comm]; exact hrs)
  constructor <;> nlinarith [norm_nonneg r, norm_nonneg s]

/-- **Equal norms force a small trace**: in an ultrametric field, if `r + s = t`, `rs = c` and `‖r‖ = ‖s‖`, then
`‖t‖² ≤ ‖c‖`. -/
theorem norm_sq_le_of_norm_eq {F : Type*} [NormedField F] [IsUltrametricDist F] {r s t c : F}
    (hsum : r + s = t) (hprod : r * s = c) (h : ‖r‖ = ‖s‖) : ‖t‖ ^ 2 ≤ ‖c‖ := by
  have h1 : ‖t‖ ≤ ‖r‖ := by
    rw [← hsum]; exact (IsUltrametricDist.norm_add_le_max r s).trans (by rw [← h, max_self])
  have h2 : ‖c‖ = ‖r‖ ^ 2 := by rw [← hprod, norm_mul, ← h, sq]
  rw [h2]; exact pow_le_pow_left₀ (norm_nonneg _) h1 2

/-- The norm of an integer in `PadicAlgCl p` is its `p`-adic norm. -/
theorem padicAlgCl_norm_intCast (P : ℕ) [Fact P.Prime] (k : ℤ) : ‖(k : PadicAlgCl P)‖ = ‖(k : ℚ_[P])‖ := by
  rw [← map_intCast (algebraMap ℚ_[P] (PadicAlgCl P)), PadicAlgCl.norm_extends]

/-- The algebraic numbers `ℚ̄ ⊆ ℂ` are algebraic over `ℚ` (for the `ℚ`-algebra structure found by instance search). -/
theorem qbar_isAlgebraic : Algebra.IsAlgebraic ℚ ℚ̄ :=
  ⟨fun x => (isAlgebraic_algHom_iff (((algebraicClosure ℚ ℂ).val : ℚ̄ →+* ℂ).toRatAlgHom)
    Subtype.val_injective).mp (mem_algebraicClosure_iff.mp x.2)⟩

/-- An embedding of the algebraic numbers into `PadicAlgCl p`. -/
def qbarToPadic (P : ℕ) [Fact P.Prime] : ℚ̄ →ₐ[ℚ] PadicAlgCl P :=
  @IsAlgClosed.lift (PadicAlgCl P) _ _ ℚ _ _ ℚ̄ _ _ _ _ _ _ qbar_isAlgebraic

/-! ## 2. The Satake roots of a Hecke angle -/

theorem satake_add {a : ℤ} {q : ℕ} (hq : 0 < q) (hram : (a : ℝ) ^ 2 ≤ 4 * q) :
    (Real.sqrt q : ℂ) * cexp ((heckeAngle a q : ℂ) * I) + (Real.sqrt q : ℂ) * cexp (-((heckeAngle a q : ℂ) * I)) =
      a := by
  have h := (heckeAngle_spec hq hram).1
  have hc : ((2 * Real.cos (heckeAngle a q) : ℝ) : ℂ) =
      cexp ((heckeAngle a q : ℂ) * I) + cexp (-((heckeAngle a q : ℂ) * I)) := by
    rw [Complex.ofReal_mul, Complex.ofReal_cos, Complex.cos]
    push_cast; ring_nf
  have : (a : ℂ) = (Real.sqrt q : ℂ) * ((2 * Real.cos (heckeAngle a q) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul]; exact_mod_cast (by rw [h]; ring)
  rw [this, hc]; ring

theorem satake_mul {a : ℤ} {q : ℕ} :
    (Real.sqrt q : ℂ) * cexp ((heckeAngle a q : ℂ) * I) * ((Real.sqrt q : ℂ) * cexp (-((heckeAngle a q : ℂ) * I))) =
      q := by
  have hs : ((Real.sqrt q : ℝ) : ℂ) * (Real.sqrt q : ℂ) = q := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg q)]; simp
  have he : cexp ((heckeAngle a q : ℂ) * I) * cexp (-((heckeAngle a q : ℂ) * I)) = 1 := by
    rw [← Complex.exp_add]; simp
  calc _ = ((Real.sqrt q : ℂ) * (Real.sqrt q : ℂ)) *
        (cexp ((heckeAngle a q : ℂ) * I) * cexp (-((heckeAngle a q : ℂ) * I))) := by ring
    _ = q := by rw [hs, he, mul_one]

/-- A root of `X² − tX + q` (`t ∈ ℤ`, `q ∈ ℕ`) is algebraic. -/
theorem mem_qbar_of_root {t : ℤ} {q : ℕ} {y : ℂ} (h : y ^ 2 - t * y + q = 0) : y ∈ ℚ̄ := by
  rw [mem_algebraicClosure_iff]
  refine (?_ : IsIntegral ℚ y).isAlgebraic
  refine ⟨X ^ 2 - C (t : ℚ) * X + C (q : ℚ), by monicity!, ?_⟩
  simp only [eval₂_add, eval₂_sub, eval₂_mul, eval₂_X_pow, eval₂_X, eval₂_C]
  simpa using h

/-- The two Satake roots are roots of `X² − tX + q`. -/
theorem satake_root_eq {a : ℤ} {q : ℕ} {r s : ℂ} (hsum : r + s = a) (hprod : r * s = q) :
    r ^ 2 - a * r + q = 0 ∧ s ^ 2 - a * s + q = 0 := by
  constructor
  · rw [← hsum, ← hprod]; ring
  · rw [← hsum, ← hprod]; ring

/-! ## 3. Multiplicative independence at distinct primes -/

/-- **The valuation lemma**: for distinct primes `pⱼ`, exponents `mⱼ` and integers `tⱼ` with `tⱼ² ≤ 4pⱼ^{mⱼ}` and
`pⱼ^{mⱼ} ∤ tⱼ²`, the phases `e^{iθⱼ}` of the angles `θⱼ = heckeAngle tⱼ pⱼ^{mⱼ}` satisfy no relation
`(Π (e^{iθⱼ})^{nⱼ})² = 1` except `n = 0`. On the phase route: the Satake ratio `e^{2iθⱼ} = αⱼ/βⱼ` is a unit at every prime but
`pⱼ`, and not a unit at `pⱼ`. -/
theorem heckeAngles_mult_indep {ι : Type*} [Fintype ι] (p : ι → ℕ) (hp : ∀ j, (p j).Prime)
    (hinj : Function.Injective p) (m : ι → ℕ) (t : ι → ℤ)
    (hram : ∀ j, (t j : ℝ) ^ 2 ≤ 4 * ((p j ^ m j : ℕ) : ℝ))
    (hdiv : ∀ j, ¬ ((p j : ℤ) ^ m j ∣ t j ^ 2)) (n : ι → ℤ)
    (h : (∏ j, cexp ((heckeAngle (t j) (p j ^ m j) : ℂ) * I) ^ n j) ^ 2 = 1) : ∀ j, n j = 0 := by
  classical
  set q : ι → ℕ := fun j => p j ^ m j with hq
  have hqpos : ∀ j, 0 < q j := fun j => pow_pos (hp j).pos _
  set θ : ι → ℝ := fun j => heckeAngle (t j) (q j) with hθ
  set a : ι → ℂ := fun j => (Real.sqrt (q j) : ℂ) * cexp ((θ j : ℂ) * I) with ha
  set b : ι → ℂ := fun j => (Real.sqrt (q j) : ℂ) * cexp (-((θ j : ℂ) * I)) with hb
  have hsum : ∀ j, a j + b j = t j := fun j => satake_add (hqpos j) (hram j)
  have hprod : ∀ j, a j * b j = q j := fun j => satake_mul
  have hamem : ∀ j, a j ∈ ℚ̄ := fun j => mem_qbar_of_root (satake_root_eq (hsum j) (hprod j)).1
  have hbmem : ∀ j, b j ∈ ℚ̄ := fun j => mem_qbar_of_root (satake_root_eq (hsum j) (hprod j)).2
  have hsq0 : ∀ j, (Real.sqrt (q j) : ℂ) ≠ 0 := fun j => by
    exact_mod_cast (Real.sqrt_pos.mpr (by exact_mod_cast hqpos j)).ne'
  -- the relation, as a relation among the Satake ratios
  have hz2 : ∀ j, cexp ((θ j : ℂ) * I) ^ 2 = a j / b j := fun j => by
    simp only [ha, hb]
    rw [mul_div_mul_left _ _ (hsq0 j), sq, ← Complex.exp_add, eq_div_iff (Complex.exp_ne_zero _),
      ← Complex.exp_add]
    ring_nf
  have hrel : ∏ j, (a j / b j) ^ n j = 1 := by
    rw [← h, ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [← hz2 j, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, mul_comm (n j)]
  -- in the algebraic numbers
  let A : ι → ℚ̄ := fun j => ⟨a j, hamem j⟩
  let B : ι → ℚ̄ := fun j => ⟨b j, hbmem j⟩
  have hAB : ∏ j, (A j / B j) ^ n j = 1 := by
    apply Subtype.val_injective
    show (algebraicClosure ℚ ℂ).val (∏ j, (A j / B j) ^ n j) = (algebraicClosure ℚ ℂ).val 1
    rw [map_prod, map_one]
    simp only [map_zpow₀, map_div₀]
    exact hrel
  have hABsum : ∀ j, A j + B j = (t j : ℚ̄) := fun j => Subtype.ext (by simpa [A, B] using hsum j)
  have hABprod : ∀ j, A j * B j = (q j : ℚ̄) := fun j => Subtype.ext (by simpa [A, B] using hprod j)
  intro j₀
  have : Fact (p j₀).Prime := ⟨hp j₀⟩
  set σ := qbarToPadic (p j₀)
  have hsσ : ∀ j, σ (A j) + σ (B j) = (t j : PadicAlgCl (p j₀)) := fun j => by
    rw [← map_add, hABsum j, map_intCast]
  have hpσ : ∀ j, σ (A j) * σ (B j) = (q j : PadicAlgCl (p j₀)) := fun j => by
    rw [← map_mul, hABprod j, map_natCast]
  have ht1 : ∀ j, ‖(t j : PadicAlgCl (p j₀))‖ ≤ 1 := fun j => by
    rw [padicAlgCl_norm_intCast]; exact Padic.norm_int_le_one _
  have hqnorm : ∀ j, j ≠ j₀ → ‖(q j : PadicAlgCl (p j₀))‖ = 1 := fun j hj => by
    have e : ((q j : ℕ) : PadicAlgCl (p j₀)) = ((q j : ℤ) : PadicAlgCl (p j₀)) := by push_cast; rfl
    rw [e, padicAlgCl_norm_intCast]
    refine le_antisymm (Padic.norm_int_le_one _) (not_lt.mp fun hlt => ?_)
    have hdvd := Padic.norm_intCast_lt_one_iff.mp hlt
    have hdvd' : p j₀ ∣ p j ^ m j := by exact_mod_cast hdvd
    have := (Nat.prime_dvd_prime_iff_eq (hp j₀) (hp j)).mp ((hp j₀).dvd_of_dvd_pow hdvd')
    exact hj (hinj this.symm)
  have hσB0 : ∀ j, σ (B j) ≠ 0 := fun j hB => by
    have := hpσ j
    rw [hB, mul_zero] at this
    exact (Nat.cast_ne_zero.mpr (hqpos j).ne') this.symm
  -- the norm of the relation at `p j₀`
  have hnorm : ∏ j, (‖σ (A j)‖ / ‖σ (B j)‖) ^ n j = 1 := by
    have := congrArg (fun x => ‖σ x‖) hAB
    simp only [map_prod, map_zpow₀, map_div₀, norm_prod, norm_zpow, norm_div, map_one, norm_one] at this
    exact this
  have hsingle : ∏ j, (‖σ (A j)‖ / ‖σ (B j)‖) ^ n j = (‖σ (A j₀)‖ / ‖σ (B j₀)‖) ^ n j₀ := by
    refine Finset.prod_eq_single j₀ (fun j _ hj => ?_) (fun h => absurd (Finset.mem_univ _) h)
    obtain ⟨h1, h2⟩ := norm_eq_one_of_add_mul (hsσ j) (hpσ j) (ht1 j) (hqnorm j hj)
    rw [h1, h2, div_one, one_zpow]
  rw [hsingle] at hnorm
  have hne : ‖σ (A j₀)‖ / ‖σ (B j₀)‖ ≠ 1 := by
    intro e
    have heq : ‖σ (A j₀)‖ = ‖σ (B j₀)‖ := by
      rwa [div_eq_one_iff_eq (norm_ne_zero_iff.mpr (hσB0 j₀))] at e
    have hle := norm_sq_le_of_norm_eq (hsσ j₀) (hpσ j₀) heq
    apply hdiv j₀
    rw [← Padic.norm_int_le_pow_iff_dvd]
    have e1 : ‖((t j₀ ^ 2 : ℤ) : ℚ_[p j₀])‖ = ‖(t j₀ : PadicAlgCl (p j₀))‖ ^ 2 := by
      rw [padicAlgCl_norm_intCast, ← norm_pow]; push_cast; rfl
    have e2 : ‖(q j₀ : PadicAlgCl (p j₀))‖ = (p j₀ : ℝ) ^ (-(m j₀ : ℤ)) := by
      have : ((q j₀ : ℕ) : PadicAlgCl (p j₀)) = (((p j₀ : ℤ) ^ m j₀ : ℤ) : PadicAlgCl (p j₀)) := by
        simp [hq]
      rw [this, padicAlgCl_norm_intCast]
      push_cast
      exact Padic.norm_p_pow _
    rw [e1, ← e2]; exact hle
  exact (zpow_eq_one_iff_right₀ (by positivity) hne).mp hnorm

/-! ## 4. Linear independence over `π`, and the door -/

/-- **Hecke angles at distinct primes are linearly independent with `π`**: under the hypotheses of `heckeAngles_mult_indep`,
`π` and the angles `θⱼ` are linearly independent over `ℚ`. On the phase route: this is the hypothesis of
`holonomy_of_logIndependence`, proved. -/
theorem heckeAngles_linearIndependent {ι : Type*} [Fintype ι] (p : ι → ℕ) (hp : ∀ j, (p j).Prime)
    (hinj : Function.Injective p) (m : ι → ℕ) (t : ι → ℤ)
    (hram : ∀ j, (t j : ℝ) ^ 2 ≤ 4 * ((p j ^ m j : ℕ) : ℝ))
    (hdiv : ∀ j, ¬ ((p j : ℤ) ^ m j ∣ t j ^ 2)) :
    LinearIndependent ℚ (fun o : Option ι => Option.elim o π (fun j => heckeAngle (t j) (p j ^ m j))) := by
  rw [← LinearIndependent.iff_fractionRing ℤ ℚ, Fintype.linearIndependent_iff]
  intro g hg
  rw [Fintype.sum_option] at hg
  simp only [Option.elim_none, Option.elim_some, zsmul_eq_mul] at hg
  have hrel : ∑ j, (g (some j) : ℝ) * heckeAngle (t j) (p j ^ m j) = ((-g none : ℤ) : ℝ) * π := by
    push_cast; linarith
  obtain ⟨k, hk⟩ := (relation_iff_multiplicative (fun j => heckeAngle (t j) (p j ^ m j))
    (fun j => g (some j))).mp ⟨-g none, hrel⟩
  have hsq : (∏ j, cexp ((heckeAngle (t j) (p j ^ m j) : ℂ) * I) ^ g (some j)) ^ 2 = 1 := by
    rw [hk, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul]; norm_num
  have hzero := heckeAngles_mult_indep p hp hinj m t hram hdiv (fun j => g (some j)) hsq
  have hnone : g none = 0 := by
    have : (g none : ℝ) * π = 0 := by
      have hs : ∑ j, (g (some j) : ℝ) * heckeAngle (t j) (p j ^ m j) = 0 := by simp [hzero]
      linarith
    exact_mod_cast (mul_eq_zero.mp this).resolve_right Real.pi_ne_zero
  rintro (_ | j)
  · exact hnone
  · exact hzero j

/-- **Hecke angles at distinct primes, algebraically** (door from `OAILogIndependence`): under the hypotheses of
`heckeAngles_mult_indep`, `π` and the angles `θⱼ` are algebraically independent over `ℚ`. -/
theorem holonomy_heckeAngles_of_logIndependence (hL : OAILogIndependence.{0}) {ι : Type} [Fintype ι]
    (p : ι → ℕ) (hp : ∀ j, (p j).Prime) (hinj : Function.Injective p) (m : ι → ℕ) (t : ι → ℤ)
    (hram : ∀ j, (t j : ℝ) ^ 2 ≤ 4 * ((p j ^ m j : ℕ) : ℝ))
    (hdiv : ∀ j, ¬ ((p j : ℤ) ^ m j ∣ t j ^ 2)) :
    AlgebraicIndependent ℚ (fun o : Option ι => Option.elim o π (fun j => heckeAngle (t j) (p j ^ m j))) :=
  holonomy_of_logIndependence hL _ (fun j => (heckeAngle_spec (pow_pos (hp j).pos _) (by exact_mod_cast hram j)).2)
    (heckeAngles_linearIndependent p hp hinj m t hram hdiv)

/-! ## 5. The golden-twist matter -/

/-- **The five golden-matter angles with `π` are linearly independent over `ℚ`**: the eigenvalues `20, 90, −90, 252, −220` at
the norms `2², 3², 5, 11, 19` of weight 6 (`q = N⁵`). On the phase route: the Sage receipt
`2026-12-13_phase_independence_lindep`, now in Lean. -/
theorem golden_matter_linearIndependent :
    LinearIndependent ℚ (fun o : Option (Fin 5) => Option.elim o π
      (fun j => heckeAngle (![20, 90, -90, 252, -220] j) (![2, 3, 5, 11, 19] j ^ ![10, 10, 5, 5, 5] j))) := by
  refine heckeAngles_linearIndependent ![2, 3, 5, 11, 19] ?_ ?_ ![10, 10, 5, 5, 5] ![20, 90, -90, 252, -220] ?_ ?_
  · intro j; fin_cases j <;> norm_num
  · intro i j hij; fin_cases i <;> fin_cases j <;> simp_all
  · intro j; fin_cases j <;> norm_num
  · intro j; fin_cases j <;> decide

end RH.PhaseIndependence
