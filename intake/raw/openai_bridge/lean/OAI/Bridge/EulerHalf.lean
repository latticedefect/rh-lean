import OAI.Bridge.ContractSpine
import OAI.Bridge.MotiveEuler
import OAI.Bridge.CMTower

/-!
# Clause 1 of the photon split at `½`: OpenAI's Euler correction continued to `Re s > ½` (2026-10-23)

Clause 1 of `ContractSpine.PhotonSplitAt (1/2) c` asks for `H` analytic on `Re s > ½` with `‖H − 1‖ ≤ ½` there.

* **Alone it is free** (`euler_clause_unit`): `H ≡ 1`. That is no progress. The same `H` sits in clause 3, and OpenAI's
  principal comparison matches the photon rows with `signal(χ, sourceCorrection)`, not with `signal(χ, 1)`. So the `H`
  that matters is the probe's own correction, `sourceCorrection η S`. The `signal` reads `H` only on `Re s = 2`
  (`signal_congr`), so any `H` that agrees with `sourceCorrection` on `Re s > 2/3` gives OpenAI's own clause 3.

* **OpenAI's correction, factored** (`sourceCorrection_factor`, on `Re s > 2/3`):
  `sourceCorrection η S s = c_S · M_S(s) · G_S(s)`, where `c_S = ∏ (1 − N𝔭⁻²)` (`normConst`),
  `M_S(s) = ∏_{𝔭 ∉ S} (1 − A_𝔭 N𝔭^{3−6s})⁻¹` (`motiveProduct`, the motive's Euler product `L_S(λ̄η⁶, 6s − 3)`,
  `MotiveEuler`), and `G_S` is the residual product (`residualProduct`).
  `G_S` is **analytic and zero-free on `Re s > ½`** (`residualProduct_analytic`, `residualProduct_ne_zero`), `c_S ≠ 0`,
  and `M_S` is zero-free on `Re s > 2/3` (`motiveProduct_ne_zero`). This is the `tprod` analyticity below `2/3` that
  `MotiveEuler` left undone.

* **What clause 1 at `½` requires, exactly.** For an `H` that agrees with the probe's correction above `2/3`, the
  detector's form of the Euler clause (`H` analytic on `Re s > ½` and `H(ρ) ≠ 0` at the zeros of `L(η, ·)`; this is
  `MotiveEuler.PrimitiveContractMotive`) is **equivalent** to (`euler_clause_half_iff`):
  1. `M_S` has an analytic continuation `L` to `Re s > ½` (`MotiveContinuation`; Hecke's continuation of
     `L(λ̄η⁶, w)`, classical; proved later as `MotiveHecke.motiveContinuation`), and
  2. `L(s) ≠ 0` at every zero `s` of `L(η, ·)` with `½ < Re s ≤ 2/3` (**open**: no common zeros of
     `L(η, s)` and `L(λ̄η⁶, 6s − 3)` in that band).
  The strict form of clause 1, `‖H − 1‖ ≤ ½` on all of `Re s > ½`, for such an `H` forces `L` zero-free on all of
  `Re s > ½` (`strict_clause_forces`). One zero of the continuation there rules it out (`strict_clause_fails`).

* **Measured** (Sage/PARI, 2026-10-23). For `η` trivial (the photon target `η₀`, `L(η₀) = ζ·L(χ₋₃)`), OpenAI's
  `A_𝔭 = conj(α/|α|)⁶` gives `R = ᾱ⁶ N𝔭^{−6s}`. The theta series `(1/6)Σ ᾱ⁶ q^{Nα}` is the CM newform `3.7.b.a`
  (coefficients checked to `n = 30`). So `M_S(s) = L_S(3.7.b.a, 6s)`. Its first critical zero
  `L(f, 7/2 + 6.5102i) = 0` puts a zero of OpenAI's continued correction at `s = 7/12 + 1.0850i`, inside the band. So
  the strict clause 1 fails for the probe's own correction, and the band `½ < Re s ≤ 2/3` is where the motive lives
  (its critical line is `Re s = 7/12`). Condition 2 for `η₀` was checked at all 328 critical zeros of `L(f)` with
  `t ≤ 300`: `min |ζ_K(7/12 + iγ/6)| = 0.0419`, so no common zero there.

* **The spine** (`PhotonSplitMotiveHalf`, `rh_of_photonSplitMotive_half`, `riemannHypothesis_of_photonSplitMotive_half`):
  RH for `ζ` from OpenAI's own source data with
  (1′) `MotiveClauseHalf F.S` (conditions 1 and 2 for every primitive `η`), (2) the low bound at `½`, (3) the photon principal rows
  vs OpenAI's own `signal(χ, sourceCorrection η F.S)`, (4) the free rows. Clause 1′ replaces clause 1 of `PhotonSplitAt`.
  It is weaker than clause 1, and it is what the probe's own correction needs.
-/

namespace OAI

noncomputable section
open Filter Asymptotics
open scoped Classical BigOperators Topology

namespace Bridge.EulerHalf
open SevenEighths SevenEighths.ProbeEuler SevenEighths.ProbePhysical SevenEighths.HeckeFamily
open SevenEighths.HeckeZeroSupremum SevenEighths.HeckeSignal Bridge.ForceHalf Bridge.MotiveEuler
open Bridge.ContractSpine Bridge.ContractHigh
local notation "O" => ActualEisensteinCubic.O
local notation "Id" => Ideal O

/-! ## 0. Clause 1 alone, and what `signal` reads of `H` -/

/-- **Clause 1 alone is free:** `H ≡ 1` is analytic with `‖H − 1‖ = 0`. The Euler content is then all in clause 3. -/
theorem euler_clause_unit (θ : ℝ) :
    (∀ _η : Character, AnalyticOnNhd ℂ (fun _ : ℂ => (1 : ℂ)) {s : ℂ | θ < s.re}) ∧
    (∀ _η : Character, ∀ s : ℂ, θ < s.re → ‖(fun _ : ℂ => (1 : ℂ)) s - 1‖ ≤ 1 / 2) :=
  ⟨fun _ => analyticOnNhd_const, fun _ s _ => by simp⟩

/-- **`signal` reads `H` only on the line `Re s = 2`.** -/
theorem signal_congr (χ : Character) {H₁ H₂ : ℂ → ℂ} (h : ∀ s : ℂ, s.re = 2 → H₁ s = H₂ s) (c : ℝ) :
    signal χ H₁ c = signal χ H₂ c := by
  funext x
  unfold signal mellinInv amplitude quotient
  congr 3
  funext y
  have hre : (-(((-2 : ℝ) : ℂ) + (y : ℂ) * Complex.I)).re = 2 := by simp
  dsimp only
  rw [h _ hre]

/-! ## 1. The three local factors -/

/-- `N𝔭` as a real number. -/
abbrev nrm (P : PrimeIdeal) : ℝ := (Ideal.absNorm P.val : ℝ)

/-- OpenAI's sextic phase `A_𝔭 = conj(angular 𝔭)⁶ · η(𝔭)⁶` (`actualAPhase`). -/
def aph (η : Character) (P : PrimeIdeal) : ℂ :=
  actualAPhase η (CompletedGauss.primaryGenerator P.val)

/-- The motive's Euler factor `(1 − R)⁻¹`, `R = A_𝔭 N𝔭^{3−6s}`. -/
def motiveFactor (η : Character) (P : PrimeIdeal) (s : ℂ) : ℂ :=
  (1 - aph η P * (nrm P : ℂ) ^ (3 - 6 * s))⁻¹

/-- The residual factor `1 − N𝔭⁻¹(R − D)/(1 − D)`, `D = η(𝔭) N𝔭^{−s}`. -/
def residualFactor (η : Character) (P : PrimeIdeal) (s : ℂ) : ℂ :=
  1 - (nrm P : ℂ)⁻¹ * (aph η P * (nrm P : ℂ) ^ (3 - 6 * s) - idealCoeff η P.val * (nrm P : ℂ) ^ (-s)) /
    (1 - idealCoeff η P.val * (nrm P : ℂ) ^ (-s))

/-- The constant factor `1 − N𝔭⁻²`. -/
def normFactor (P : PrimeIdeal) : ℂ := 1 - (nrm P : ℂ)⁻¹ ^ 2

lemma aph_norm_le (η : Character) (P : PrimeIdeal) : ‖aph η P‖ ≤ 1 := actualAPhase_norm_le_one η _

lemma R_norm_le (η : Character) (P : PrimeIdeal) (hP : 1 ≤ nrm P) (s : ℂ) :
    ‖aph η P * (nrm P : ℂ) ^ (3 - 6 * s)‖ ≤ nrm P ^ (3 - 6 * s.re) := by
  have hQ0 : 0 < nrm P := by linarith
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hQ0]
  have : (3 - 6 * s).re = 3 - 6 * s.re := by simp
  rw [this]
  exact mul_le_of_le_one_left (Real.rpow_nonneg hQ0.le _) (aph_norm_le η P)

lemma D_norm_le (η : Character) (P : PrimeIdeal) (hP : 1 ≤ nrm P) (s : ℂ) :
    ‖idealCoeff η P.val * (nrm P : ℂ) ^ (-s)‖ ≤ nrm P ^ (-s.re) := by
  have hQ0 : 0 < nrm P := by linarith
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hQ0, Complex.neg_re]
  exact mul_le_of_le_one_left (Real.rpow_nonneg hQ0.le _) (idealCoeff_norm_le_one η P.val)

/-- `Q^a ≤ ½` for `Q ≥ 4`, `a ≤ −½`. -/
lemma rpow_le_half' (Q a : ℝ) (hQ : 4 ≤ Q) (ha : a ≤ -(1 / 2)) : Q ^ a ≤ 1 / 2 := rpow_le_half Q a hQ ha

lemma R_lt_one (η : Character) (P : PrimeIdeal) (hP : 4 ≤ nrm P) {s : ℂ} (hs : 1 / 2 < s.re) :
    ‖aph η P * (nrm P : ℂ) ^ (3 - 6 * s)‖ < 1 := by
  have hQ1 : 1 < nrm P := by linarith
  refine (R_norm_le η P hQ1.le s).trans_lt ?_
  exact Real.rpow_lt_one_of_one_lt_of_neg hQ1 (by linarith)

lemma D_le_half (η : Character) (P : PrimeIdeal) (hP : 4 ≤ nrm P) {s : ℂ} (hs : 1 / 2 ≤ s.re) :
    ‖idealCoeff η P.val * (nrm P : ℂ) ^ (-s)‖ ≤ 1 / 2 :=
  (D_norm_le η P (by linarith) s).trans (rpow_le_half' _ _ hP (by linarith))

lemma one_sub_R_ne_zero (η : Character) (P : PrimeIdeal) (hP : 4 ≤ nrm P) {s : ℂ} (hs : 1 / 2 < s.re) :
    1 - aph η P * (nrm P : ℂ) ^ (3 - 6 * s) ≠ 0 := by
  intro h
  have h1 : aph η P * (nrm P : ℂ) ^ (3 - 6 * s) = 1 := by linear_combination -h
  have := R_lt_one η P hP hs
  rw [h1, norm_one] at this
  exact lt_irrefl _ this

lemma one_sub_D_ne_zero (η : Character) (P : PrimeIdeal) (hP : 4 ≤ nrm P) {s : ℂ} (hs : 1 / 2 ≤ s.re) :
    1 - idealCoeff η P.val * (nrm P : ℂ) ^ (-s) ≠ 0 :=
  ProbeLocal.one_sub_ne_zero_of_norm_le_half _ (D_le_half η P hP hs)

/-- **OpenAI's local correction is the product of the three factors**, on `Re s > ½`. -/
theorem idealClosed_factor (η : Character) (P : PrimeIdeal) (hP : 4 ≤ nrm P) {s : ℂ} (hs : 1 / 2 < s.re) :
    idealClosedCorrection η P s 1 (1 / 6) = normFactor P * motiveFactor η P s * residualFactor η P s := by
  show unramifiedClosed (nrm P) (aph η P) (idealCoeff η P.val) 1 s 1 (1 / 6) = _
  rw [unramifiedClosed_motive (nrm P) (by linarith) _ _ s (one_sub_R_ne_zero η P hP hs)
    (one_sub_D_ne_zero η P hP hs.le)]
  unfold normFactor motiveFactor residualFactor aph
  rw [div_eq_mul_inv]

/-! ## 2. Summability over prime ideals -/

lemma primeNorm_summable {a : ℝ} (ha : 1 < a) :
    Summable (fun P : PrimeIdeal => nrm P ^ (-a)) := by
  have hg : 1 < ((a : ℝ) : ℂ).re := by simpa using ha
  have h := (CubicEisenstein.fullIdealWeight_summable_norm ((a : ℝ) : ℂ) hg).comp_injective
    (Subtype.val_injective : Function.Injective (fun P : PrimeIdeal => P.val))
  apply h.congr
  intro P
  change ‖CubicEisenstein.fullIdealWeight ((a : ℝ) : ℂ) P.val‖ = _
  unfold CubicEisenstein.fullIdealWeight
  simp only [P.property.ne_zero, ite_false]
  rw [Complex.norm_natCast_cpow_of_pos
    (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr P.property.ne_zero))]
  simp

lemma normFactor_defect (P : PrimeIdeal) (hP : 1 ≤ nrm P) : ‖normFactor P - 1‖ = nrm P ^ (-(2 : ℝ)) := by
  have hQ0 : 0 < nrm P := by linarith
  unfold normFactor
  rw [show (1 : ℂ) - (nrm P : ℂ)⁻¹ ^ 2 - 1 = -((nrm P : ℂ)⁻¹ ^ 2) by ring, norm_neg, norm_pow, norm_inv,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos hQ0, Real.rpow_neg hQ0.le, inv_pow]
  norm_cast

lemma motiveFactor_defect (η : Character) (P : PrimeIdeal) (hP : 4 ≤ nrm P) {θ : ℝ} (hθ : 7 / 12 ≤ θ)
    {s : ℂ} (hs : θ ≤ s.re) : ‖motiveFactor η P s - 1‖ ≤ 2 * nrm P ^ (3 - 6 * θ) := by
  have hQ1 : 1 ≤ nrm P := by linarith
  set R := aph η P * (nrm P : ℂ) ^ (3 - 6 * s) with hRdef
  have hRle : ‖R‖ ≤ nrm P ^ (3 - 6 * θ) :=
    (R_norm_le η P hQ1 s).trans (Real.rpow_le_rpow_of_exponent_le hQ1 (by linarith))
  have hRh : ‖R‖ ≤ 1 / 2 := hRle.trans (rpow_le_half' _ _ hP (by linarith))
  have hR1 : 1 - R ≠ 0 := ProbeLocal.one_sub_ne_zero_of_norm_le_half _ hRh
  have heq : motiveFactor η P s - 1 = R / (1 - R) := by
    unfold motiveFactor
    rw [← hRdef]
    field_simp
    ring
  have hden : 1 / 2 ≤ ‖1 - R‖ := by
    have h := norm_sub_norm_le (1 : ℂ) R
    rw [norm_one] at h
    linarith
  rw [heq, norm_div, div_le_iff₀ (by linarith)]
  nlinarith [norm_nonneg R, Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ nrm P) (3 - 6 * θ)]

lemma residualFactor_defect (η : Character) (P : PrimeIdeal) (hP : 4 ≤ nrm P) {θ : ℝ} (hθ : 1 / 2 ≤ θ)
    {s : ℂ} (hs : θ ≤ s.re) : ‖residualFactor η P s - 1‖ ≤ 4 * nrm P ^ (-(gam1 θ)) := by
  have h := residual_bound hθ (nrm P) hP (aph η P) (idealCoeff η P.val) s (aph_norm_le η P)
    (idealCoeff_norm_le_one η P.val) hs
  unfold residualFactor
  rw [show ∀ z : ℂ, 1 - z - 1 = -z from fun z => by ring, norm_neg]
  exact h

/-! ## 3. A product of analytic factors with summable defects below `1` is analytic -/

lemma log_le_of_le {r : ℝ} (hr : r < 1) {z : ℂ} (hz : ‖z‖ ≤ r) :
    ‖Complex.log (1 + z)‖ ≤ (r * (1 - r)⁻¹ / 2 + 1) * ‖z‖ := by
  have hz1 : ‖z‖ < 1 := lt_of_le_of_lt hz hr
  have h := Complex.norm_log_one_add_le hz1
  have hpos : 0 < 1 - r := by linarith
  have hpos' : 0 < 1 - ‖z‖ := by linarith
  have hinv : (1 - ‖z‖)⁻¹ ≤ (1 - r)⁻¹ := inv_anti₀ hpos (by linarith)
  have hm : ‖z‖ * (1 - ‖z‖)⁻¹ ≤ r * (1 - r)⁻¹ :=
    mul_le_mul hz hinv (inv_nonneg.mpr hpos'.le) ((norm_nonneg z).trans hz)
  have hz0 := norm_nonneg z
  calc ‖Complex.log (1 + z)‖ ≤ ‖z‖ ^ 2 * (1 - ‖z‖)⁻¹ / 2 + ‖z‖ := h
    _ = (‖z‖ * (1 - ‖z‖)⁻¹ / 2 + 1) * ‖z‖ := by ring
    _ ≤ (r * (1 - r)⁻¹ / 2 + 1) * ‖z‖ := by gcongr

/-- **Analyticity of `∏' F i`** when each `F i` is analytic on the open `U` with `‖F i − 1‖ ≤ b i ≤ r < 1`, `Σ b`
finite. (`ProbeEuler.normalProduct_analytic` with `½` replaced by any `r < 1`.) -/
theorem tprod_analytic_of_lt_one {ι : Type*} (F : ι → ℂ → ℂ) (b : ι → ℝ) {r : ℝ} (hr : r < 1)
    (U : Set ℂ) (hU : IsOpen U) (hb : Summable b) (hF : ∀ i, AnalyticOnNhd ℂ (F i) U)
    (hbound : ∀ i s, s ∈ U → ‖F i s - 1‖ ≤ b i) (hbr : ∀ i, b i ≤ r) :
    AnalyticOnNhd ℂ (fun s => ∏' i, F i s) U := by
  set K := r * (1 - r)⁻¹ / 2 + 1 with hK
  have hlog : ∀ i s, s ∈ U → ‖Complex.log (F i s)‖ ≤ K * b i := by
    intro i s hs
    have h := log_le_of_le hr ((hbound i s hs).trans (hbr i))
    rw [add_sub_cancel] at h
    have hK0 : 0 ≤ K := by
      have : 0 ≤ r * (1 - r)⁻¹ ∨ r < 0 := by
        rcases le_or_gt 0 r with h0 | h0
        · exact Or.inl (mul_nonneg h0 (inv_nonneg.mpr (by linarith)))
        · exact Or.inr h0
      rcases this with h0 | h0
      · rw [hK]; linarith
      · exfalso
        have := (norm_nonneg _).trans ((hbound i s hs).trans (hbr i))
        linarith
    exact h.trans (mul_le_mul_of_nonneg_left (hbound i s hs) hK0)
  have hne : ∀ i s, s ∈ U → F i s ≠ 0 := by
    intro i s hs h0
    have := (hbound i s hs).trans (hbr i)
    rw [h0, zero_sub, norm_neg, norm_one] at this
    linarith
  have hlogs : ∀ i, DifferentiableOn ℂ (fun s => Complex.log (F i s)) U := by
    intro i
    apply (hF i).differentiableOn.clog
    intro s hs
    have hsmall : ‖F i s - 1‖ < 1 := lt_of_le_of_lt ((hbound i s hs).trans (hbr i)) hr
    simpa only [add_sub_cancel] using Complex.mem_slitPlane_of_norm_lt_one hsmall
  have hd := Complex.differentiableOn_tsum_of_summable_norm (hb.mul_left K) hlogs hU hlog
  apply DifferentiableOn.analyticOnNhd _ hU
  apply hd.cexp.congr
  intro s hs
  apply HasProd.tprod_eq
  have hsum : Summable (fun i => Complex.log (F i s)) :=
    Summable.of_norm ((hb.mul_left K).of_nonneg_of_le (fun _ => norm_nonneg _) (fun i => hlog i s hs))
  convert hsum.hasSum.cexp using 1
  funext i
  exact (Complex.exp_log (hne i s hs)).symm

/-! ## 4. The three products -/

variable (S : Finset Id)

/-- `c_S = ∏_{𝔭 ∉ S} (1 − N𝔭⁻²)`. -/
def normConst : ℂ := ∏' P : {P : PrimeIdeal // P.val ∉ S}, normFactor P.val

/-- **The motive's Euler product** `M_S(s) = ∏_{𝔭 ∉ S} (1 − A_𝔭 N𝔭^{3−6s})⁻¹ = L_S(λ̄η⁶, 6s − 3)`. -/
def motiveProduct (η : Character) (s : ℂ) : ℂ :=
  ∏' P : {P : PrimeIdeal // P.val ∉ S}, motiveFactor η P.val s

/-- The residual product `G_S(s)`. -/
def residualProduct (η : Character) (s : ℂ) : ℂ :=
  ∏' P : {P : PrimeIdeal // P.val ∉ S}, residualFactor η P.val s

/-- All primes outside `S` have norm at least `4` (OpenAI's `CorrectionTail.norm_four`). -/
def NormFour : Prop := ∀ P : PrimeIdeal, P.val ∉ S → 4 ≤ Ideal.absNorm P.val

variable {S}

lemma NormFour.real (hS : NormFour S) (P : {P : PrimeIdeal // P.val ∉ S}) : 4 ≤ nrm P.val := by
  exact_mod_cast hS P.val P.property

lemma normFactor_summable (hS : NormFour S) :
    Summable (fun P : {P : PrimeIdeal // P.val ∉ S} => ‖normFactor P.val - 1‖) := by
  have h := (primeNorm_summable (a := 2) (by norm_num)).subtype (fun P : PrimeIdeal => P.val ∉ S)
  refine h.congr (fun P => ?_)
  rw [normFactor_defect P.val (by linarith [hS.real P])]
  rfl

lemma motiveFactor_summable (hS : NormFour S) (η : Character) {θ : ℝ} (hθ : 2 / 3 < θ) {s : ℂ}
    (hs : θ ≤ s.re) : Summable (fun P : {P : PrimeIdeal // P.val ∉ S} => ‖motiveFactor η P.val s - 1‖) := by
  have h := ((primeNorm_summable (a := 6 * θ - 3) (by linarith)).subtype
    (fun P : PrimeIdeal => P.val ∉ S)).mul_left 2
  refine h.of_nonneg_of_le (fun _ => norm_nonneg _) (fun P => ?_)
  have := motiveFactor_defect η P.val (hS.real P) (by linarith) hs
  simpa [neg_sub] using this

lemma residualFactor_summable (hS : NormFour S) (η : Character) {θ : ℝ} (hθ : 1 / 2 < θ) {s : ℂ}
    (hs : θ ≤ s.re) : Summable (fun P : {P : PrimeIdeal // P.val ∉ S} => ‖residualFactor η P.val s - 1‖) := by
  have h := (residual_summable hθ).subtype (fun P : PrimeIdeal => P.val ∉ S)
  refine h.of_nonneg_of_le (fun _ => norm_nonneg _) (fun P => ?_)
  exact residualFactor_defect η P.val (hS.real P) hθ.le hs

lemma multipliable_of_defect {ι : Type*} {F : ι → ℂ} (h : Summable (fun i => ‖F i - 1‖)) :
    Multipliable F := by
  have := multipliable_one_add_of_summable (f := fun i => F i - 1) h
  simpa only [add_sub_cancel] using this

lemma tprod_ne_zero_of_defect {ι : Type*} {F : ι → ℂ} (hF : ∀ i, F i ≠ 0)
    (h : Summable (fun i => ‖F i - 1‖)) : ∏' i, F i ≠ 0 := by
  have := tprod_one_add_ne_zero_of_summable (f := fun i => F i - 1)
    (fun i => by simpa only [add_sub_cancel] using hF i) h
  simpa only [add_sub_cancel] using this

/-- **OpenAI's correction, factored on `Re s > 2/3`:** `sourceCorrection = c_S · M_S · G_S`. -/
theorem sourceCorrection_factor (hS : NormFour S) (η : Character) {s : ℂ} (hs : 2 / 3 < s.re) :
    PrincipalSignalComparison.sourceCorrection η S s =
      normConst S * motiveProduct S η s * residualProduct S η s := by
  have hn := multipliable_of_defect (normFactor_summable hS)
  have hm := multipliable_of_defect (motiveFactor_summable hS η hs le_rfl)
  have hr := multipliable_of_defect (residualFactor_summable hS η (by linarith : (1 : ℝ) / 2 < s.re) le_rfl)
  have hloc : ∀ P : {P : PrimeIdeal // P.val ∉ S}, idealClosedCorrection η P.val s 1 (1 / 6) =
      normFactor P.val * motiveFactor η P.val s * residualFactor η P.val s :=
    fun P => idealClosed_factor η P.val (hS.real P) (by linarith : (1 : ℝ) / 2 < s.re)
  show (∏' P : {P : PrimeIdeal // P.val ∉ S}, idealClosedCorrection η P.val s 1 (1 / 6)) =
    (∏' P : {P : PrimeIdeal // P.val ∉ S}, normFactor P.val) *
      (∏' P : {P : PrimeIdeal // P.val ∉ S}, motiveFactor η P.val s) *
      (∏' P : {P : PrimeIdeal // P.val ∉ S}, residualFactor η P.val s)
  rw [tprod_congr hloc, (hn.mul hm).tprod_mul hr, hn.tprod_mul hm]

/-- `c_S ≠ 0`. -/
theorem normConst_ne_zero (hS : NormFour S) : normConst S ≠ 0 := by
  apply tprod_ne_zero_of_defect _ (normFactor_summable hS)
  intro P h
  have := normFactor_defect P.val (by linarith [hS.real P])
  rw [h, zero_sub, norm_neg, norm_one] at this
  have h4 := hS.real P
  have : nrm P.val ^ (-(2 : ℝ)) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by linarith) (by norm_num)
  linarith

/-- `M_S` has no zero on `Re s > 2/3` (absolutely convergent Euler product). -/
theorem motiveProduct_ne_zero (hS : NormFour S) (η : Character) {s : ℂ} (hs : 2 / 3 < s.re) :
    motiveProduct S η s ≠ 0 :=
  tprod_ne_zero_of_defect (fun P => inv_ne_zero (one_sub_R_ne_zero η P.val (hS.real P) (by linarith)))
    (motiveFactor_summable hS η hs le_rfl)

lemma residualFactor_ne_zero (η : Character) (P : PrimeIdeal) (hP : 4 ≤ nrm P) {s : ℂ} (hs : 1 / 2 < s.re) :
    residualFactor η P s ≠ 0 := by
  intro h
  have hd := residualFactor_defect η P hP (θ := s.re) hs.le le_rfl
  rw [h, zero_sub, norm_neg, norm_one] at hd
  have hg := gam1_gt_one hs
  have hQ1 : 1 < nrm P := by linarith
  have : nrm P ^ (-(gam1 s.re)) < nrm P ^ (-(1 : ℝ)) :=
    Real.rpow_lt_rpow_of_exponent_lt hQ1 (by linarith)
  have h4 : nrm P ^ (-(1 : ℝ)) ≤ 1 / 4 := by
    rw [Real.rpow_neg_one]
    rw [inv_le_comm₀ (by linarith) (by norm_num)]
    linarith
  linarith

/-- **`G_S` has no zero on `Re s > ½`.** -/
theorem residualProduct_ne_zero (hS : NormFour S) (η : Character) {s : ℂ} (hs : 1 / 2 < s.re) :
    residualProduct S η s ≠ 0 :=
  tprod_ne_zero_of_defect (fun P => residualFactor_ne_zero η P.val (hS.real P) hs)
    (residualFactor_summable hS η hs le_rfl)

lemma residualFactor_analytic (η : Character) (P : PrimeIdeal) (hP : 4 ≤ nrm P) :
    AnalyticOnNhd ℂ (residualFactor η P) {s : ℂ | 1 / 2 < s.re} := by
  apply DifferentiableOn.analyticOnNhd _ (Complex.isOpen_re_gt _)
  intro s hs
  have hQ : (nrm P : ℂ) ≠ 0 := by exact_mod_cast (by linarith : nrm P ≠ 0)
  have hD := one_sub_D_ne_zero η P hP (le_of_lt hs)
  apply DifferentiableAt.differentiableWithinAt
  unfold residualFactor
  fun_prop (disch := first | assumption | exact Or.inl hQ)

/-- **`G_S` is analytic on `Re s > ½`.** -/
theorem residualProduct_analytic (hS : NormFour S) (η : Character) :
    AnalyticOnNhd ℂ (residualProduct S η) {s : ℂ | 1 / 2 < s.re} := by
  intro s₀ hs₀
  have hs₀' : (1 / 2 : ℝ) < s₀.re := hs₀
  have hθ1 : (1 / 2 : ℝ) < (1 / 2 + s₀.re) / 2 := by linarith
  have hθs : (1 / 2 + s₀.re) / 2 < s₀.re := by linarith
  have hg := gam1_gt_one hθ1
  have hr1 : 4 * (4 : ℝ) ^ (-(gam1 ((1 / 2 + s₀.re) / 2))) < 1 := by
    have : (4 : ℝ) ^ (-(gam1 ((1 / 2 + s₀.re) / 2))) < 4 ^ (-(1 : ℝ)) :=
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
    rw [Real.rpow_neg_one] at this
    linarith
  have hU : AnalyticOnNhd ℂ (fun s => ∏' P : {P : PrimeIdeal // P.val ∉ S}, residualFactor η P.val s)
      {s : ℂ | (1 / 2 + s₀.re) / 2 < s.re} := by
    refine tprod_analytic_of_lt_one (ι := {P : PrimeIdeal // P.val ∉ S})
      (fun P s => residualFactor η P.val s)
      (fun P => 4 * nrm P.val ^ (-(gam1 ((1 / 2 + s₀.re) / 2)))) hr1 {s : ℂ | (1 / 2 + s₀.re) / 2 < s.re}
      (Complex.isOpen_re_gt _) ((residual_summable hθ1).subtype (fun P : PrimeIdeal => P.val ∉ S)) ?_ ?_ ?_
    · intro P
      exact (residualFactor_analytic η P.val (hS.real P)).mono
        (fun s (hs : (1 / 2 + s₀.re) / 2 < s.re) => (lt_trans hθ1 hs : (1 / 2 : ℝ) < s.re))
    · intro P s hs
      exact residualFactor_defect η P.val (hS.real P) hθ1.le (le_of_lt hs)
    · intro P
      have h4 := hS.real P
      have := Real.rpow_le_rpow_of_nonpos (by norm_num : (0 : ℝ) < 4) h4
        (by linarith : -(gam1 ((1 / 2 + s₀.re) / 2)) ≤ 0)
      linarith
  exact hU s₀ hθs

/-! ## 5. The continuation and the exact clause -/

/-- **`L` continues the motive's Euler product** `L_S(λ̄η⁶, 6s − 3)` from `Re s > 2/3` to `Re s > ½`.
(Hecke; proved as `MotiveHecke.motiveContinuation`.) -/
def MotiveContinuation (S : Finset Id) (η : Character) (L : ℂ → ℂ) : Prop :=
  AnalyticOnNhd ℂ L {s : ℂ | 1 / 2 < s.re} ∧ ∀ s : ℂ, 2 / 3 < s.re → L s = motiveProduct S η s

/-- OpenAI's correction continued through `L`: `c_S · L · G_S`. -/
def probeCorrection (S : Finset Id) (η : Character) (L : ℂ → ℂ) (s : ℂ) : ℂ :=
  normConst S * L s * residualProduct S η s

theorem probeCorrection_analytic (hS : NormFour S) {η : Character} {L : ℂ → ℂ}
    (hL : MotiveContinuation S η L) :
    AnalyticOnNhd ℂ (probeCorrection S η L) {s : ℂ | 1 / 2 < s.re} := by
  intro s hs
  exact ((analyticAt_const.mul (hL.1 s hs)).mul (residualProduct_analytic hS η s hs))

theorem probeCorrection_eq (hS : NormFour S) {η : Character} {L : ℂ → ℂ} (hL : MotiveContinuation S η L)
    {s : ℂ} (hs : 2 / 3 < s.re) :
    probeCorrection S η L s = PrincipalSignalComparison.sourceCorrection η S s := by
  rw [sourceCorrection_factor hS η hs, probeCorrection, hL.2 s hs]

theorem probeCorrection_ne_zero_iff (hS : NormFour S) {η : Character} {L : ℂ → ℂ} {s : ℂ}
    (hs : 1 / 2 < s.re) : probeCorrection S η L s ≠ 0 ↔ L s ≠ 0 := by
  unfold probeCorrection
  constructor
  · intro h hL
    exact h (by rw [hL, mul_zero, zero_mul])
  · intro h
    exact mul_ne_zero (mul_ne_zero (normConst_ne_zero hS) h) (residualProduct_ne_zero hS η hs)

/-- **Clause 1 at `½` for the probe's own correction, exactly.** An `H` that agrees with OpenAI's correction above `2/3`
and meets the detector's form of the Euler clause on `Re s > ½` exists **iff** the motive's Euler product continues to
`Re s > ½` and does not vanish at a zero of `L(η, ·)` in the band `½ < Re s ≤ 2/3`. -/
theorem euler_clause_half_iff (hS : NormFour S) (η : Character) :
    (∃ H : ℂ → ℂ, AnalyticOnNhd ℂ H {s : ℂ | 1 / 2 < s.re} ∧
        (∀ s : ℂ, 2 / 3 < s.re → H s = PrincipalSignalComparison.sourceCorrection η S s) ∧
        ∀ s : ℂ, 1 / 2 < s.re → LFunction η s = 0 → H s ≠ 0) ↔
      ∃ L : ℂ → ℂ, MotiveContinuation S η L ∧
        ∀ s : ℂ, 1 / 2 < s.re → s.re ≤ 2 / 3 → LFunction η s = 0 → L s ≠ 0 := by
  constructor
  · rintro ⟨H, hH, hHeq, hHz⟩
    refine ⟨fun s => H s / (normConst S * residualProduct S η s), ⟨?_, ?_⟩, ?_⟩
    · intro s hs
      exact (hH s hs).div (analyticAt_const.mul (residualProduct_analytic hS η s hs))
        (mul_ne_zero (normConst_ne_zero hS) (residualProduct_ne_zero hS η hs))
    · intro s hs
      have hs' : (1 / 2 : ℝ) < s.re := by linarith
      dsimp only
      rw [hHeq s hs, sourceCorrection_factor hS η hs]
      field_simp [normConst_ne_zero hS, residualProduct_ne_zero hS η hs']
    · intro s hs _ hz
      exact div_ne_zero (hHz s hs hz)
        (mul_ne_zero (normConst_ne_zero hS) (residualProduct_ne_zero hS η hs))
  · rintro ⟨L, hL, hLz⟩
    refine ⟨probeCorrection S η L, probeCorrection_analytic hS hL, fun s hs => probeCorrection_eq hS hL hs, ?_⟩
    intro s hs hz
    rw [probeCorrection_ne_zero_iff hS hs]
    rcases le_or_gt s.re (2 / 3) with h23 | h23
    · exact hLz s hs h23 hz
    · rw [hL.2 s h23]
      exact motiveProduct_ne_zero hS η h23

/-- Two continuations of the probe's correction agree on `Re s > ½` (identity theorem). -/
theorem continuation_unique {H₁ H₂ : ℂ → ℂ} (h₁ : AnalyticOnNhd ℂ H₁ {s : ℂ | 1 / 2 < s.re})
    (h₂ : AnalyticOnNhd ℂ H₂ {s : ℂ | 1 / 2 < s.re}) (h : ∀ s : ℂ, 2 / 3 < s.re → H₁ s = H₂ s) :
    Set.EqOn H₁ H₂ {s : ℂ | 1 / 2 < s.re} := by
  apply h₁.eqOn_of_preconnected_of_eventuallyEq h₂ (convex_halfSpace_re_gt (1 / 2)).isPreconnected
    (z₀ := 1) (by simp; norm_num)
  filter_upwards [(Complex.isOpen_re_gt (2 / 3)).mem_nhds (by simp; norm_num : (1 : ℂ) ∈ {s : ℂ | 2 / 3 < s.re})]
    with s hs
  exact h s hs

/-- **The strict clause 1 for the probe's own correction forces the motive zero-free on `Re s > ½`.** -/
theorem strict_clause_forces (hS : NormFour S) {η : Character} {H : ℂ → ℂ}
    (hH : AnalyticOnNhd ℂ H {s : ℂ | 1 / 2 < s.re})
    (hHeq : ∀ s : ℂ, 2 / 3 < s.re → H s = PrincipalSignalComparison.sourceCorrection η S s)
    (hb : ∀ s : ℂ, 1 / 2 < s.re → ‖H s - 1‖ ≤ 1 / 2) {L : ℂ → ℂ} (hL : MotiveContinuation S η L) :
    ∀ s : ℂ, 1 / 2 < s.re → L s ≠ 0 := by
  intro s hs
  have heq := continuation_unique hH (probeCorrection_analytic hS hL)
    (fun t ht => (hHeq t ht).trans (probeCorrection_eq hS hL ht).symm) hs
  rw [← probeCorrection_ne_zero_iff hS hs, ← heq]
  exact factor_ne_zero_of_defect _ (hb s hs)

/-- **One zero of the continued motive on `Re s > ½` rules out the strict clause 1 for the probe's own correction.**
For `η` trivial the motive is `L(3.7.b.a, 6s)`, which vanishes at `s = 7/12 + 1.0850i` (PARI, not formalized). -/
theorem strict_clause_fails (hS : NormFour S) {η : Character} {L : ℂ → ℂ} (hL : MotiveContinuation S η L)
    {s₀ : ℂ} (hs₀ : 1 / 2 < s₀.re) (hz : L s₀ = 0) :
    ¬ ∃ H : ℂ → ℂ, AnalyticOnNhd ℂ H {s : ℂ | 1 / 2 < s.re} ∧
      (∀ s : ℂ, 2 / 3 < s.re → H s = PrincipalSignalComparison.sourceCorrection η S s) ∧
      ∀ s : ℂ, 1 / 2 < s.re → ‖H s - 1‖ ≤ 1 / 2 := by
  rintro ⟨H, hH, hHeq, hb⟩
  exact strict_clause_forces hS hH hHeq hb hL s₀ hs₀ hz

/-! ## 6. The spine at `½` with clause 1 in exact form -/

/-- **Clause 1′ at `½`:** for every primitive `η`, the motive's Euler product continues to `Re s > ½` and does not
vanish at a zero of `L(η, ·)` with `½ < Re s ≤ 2/3`. -/
def MotiveClauseHalf (S : Finset Id) : Prop :=
  ∀ η : Character, FiniteFourier.IsPrimitiveOnIdeals η.residue → ∃ L : ℂ → ℂ, MotiveContinuation S η L ∧
    ∀ s : ℂ, 1 / 2 < s.re → s.re ≤ 2 / 3 → LFunction η s = 0 → L s ≠ 0

/-- **The photon split at `½` with clause 1′ and OpenAI's own correction in clause 3.** -/
def PhotonSplitMotiveHalf (c : ℝ) : Prop :=
  1 / 2 < beta → ∃ ω σ : ℝ, 0 < ω ∧ ω < beta - 1 / 2 ∧ 0 < σ ∧
    ∃ Δ : ℝ, ∃ D : SevenEighths.Parameters.HighData Δ, ∃ F : SevenEighths.ProbeFinalAssembly.SourceData D,
      MotiveClauseHalf F.S ∧
      (∀ η, F.probe η =O[atTop] (fun x : ℝ => x ^ (1 / 2 + c + ω))) ∧
      (∀ η, (fun Z => sourcePhotonPrincipal F η Z / sourceNorm F Z -
        signal (η.excludePrimes F.S F.exclusions.prime) (PrincipalSignalComparison.sourceCorrection η F.S) c Z)
          =O[atTop] (fun x : ℝ => x ^ (beta + c - σ))) ∧
      (∀ η, (fun Z => sourceFree F η Z / sourceNorm F Z) =O[atTop] (fun x : ℝ => x ^ (beta + c - σ)))

/-- **The split fills the loosened contract at `½`** with `H = c_S · L_η · G_S`, OpenAI's correction continued. -/
theorem uniformCommonProbeMotive_of_split {c : ℝ} (h : PhotonSplitMotiveHalf c) :
    UniformCommonProbeMotive (1 / 2) c := by
  intro hβ
  obtain ⟨ω, σ, hω, hωβ, hσ, Δ, D, F, hM, hlow, hprin, hfree⟩ := h hβ
  refine ⟨ω, σ, hω, hωβ, hσ, ?_⟩
  intro η hp
  have hS : NormFour F.S := F.exclusions.tail.norm_four
  obtain ⟨L, hL, hLz⟩ := hM η hp
  obtain ⟨hmask, -, hb⟩ := ProbeFinalAssembly.actual_source_analytic F.S F.exclusions η
  have hzero : ∀ s : ℂ, 1 / 2 < s.re → LFunction η s = 0 → probeCorrection F.S η L s ≠ 0 := by
    intro s hs hz
    rw [probeCorrection_ne_zero_iff hS hs]
    rcases le_or_gt s.re (2 / 3) with h23 | h23
    · exact hLz s hs h23 hz
    · rw [hL.2 s h23]
      exact motiveProduct_ne_zero hS η h23
  refine ⟨η.excludePrimes F.S F.exclusions.prime, probeCorrection F.S η L, F.probe η, hmask,
    probeCorrection_analytic hS hL, ?_, hzero, hlow η, ?_⟩
  · intro s hs
    rw [probeCorrection_eq hS hL (by linarith)]
    exact hb s hs
  · have hsig : signal (η.excludePrimes F.S F.exclusions.prime) (probeCorrection F.S η L) c =
        signal (η.excludePrimes F.S F.exclusions.prime) (PrincipalSignalComparison.sourceCorrection η F.S) c :=
      signal_congr _ (fun s hs => probeCorrection_eq hS hL (by rw [hs]; norm_num)) c
    rw [hsig]
    refine ((hprin η).add (hfree η)).congr' ?_ (EventuallyEq.refl _ _)
    filter_upwards [probe_eventually_eq F η] with Z hZ
    rw [hZ, add_div]
    ring

/-- **RH for `ζ` from the photon split at `½` with clause 1′**, on OpenAI's own probe. -/
theorem rh_of_photonSplitMotive_half {c : ℝ} (h : PhotonSplitMotiveHalf c) (s : ℂ) (hs : 1 / 2 < s.re) :
    riemannZeta s ≠ 0 :=
  rh_of_probe_motive_half (uniformCommonProbeMotive_of_split h) s hs

/-- **Mathlib's `RiemannHypothesis`** from the same inputs. -/
theorem riemannHypothesis_of_photonSplitMotive_half {c : ℝ} (h : PhotonSplitMotiveHalf c) : RiemannHypothesis :=
  CMTower.riemannHypothesis_of_zeta_ne_zero (rh_of_photonSplitMotive_half h)

end Bridge.EulerHalf

end

end OAI

#print axioms OAI.Bridge.EulerHalf.euler_clause_unit
#print axioms OAI.Bridge.EulerHalf.signal_congr
#print axioms OAI.Bridge.EulerHalf.sourceCorrection_factor
#print axioms OAI.Bridge.EulerHalf.residualProduct_analytic
#print axioms OAI.Bridge.EulerHalf.residualProduct_ne_zero
#print axioms OAI.Bridge.EulerHalf.motiveProduct_ne_zero
#print axioms OAI.Bridge.EulerHalf.euler_clause_half_iff
#print axioms OAI.Bridge.EulerHalf.strict_clause_fails
#print axioms OAI.Bridge.EulerHalf.uniformCommonProbeMotive_of_split
#print axioms OAI.Bridge.EulerHalf.rh_of_photonSplitMotive_half
#print axioms OAI.Bridge.EulerHalf.riemannHypothesis_of_photonSplitMotive_half
