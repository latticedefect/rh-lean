import Vendor.Nov02.DLadder

/-!
# LadderRing: the level-one ladder on the E8 footing

Pure trio (`propext`, `Classical.choice`, `Quot.sound`) is checked with `lean_verify` per theorem; see NOTES.md.

* **Bridge.** The sphere-packing port (`intake/raw/plans_2026-11-02/sphere_packing_mathinc/port`) defines
  `E₄ := (1/2) • eisensteinSeriesMF _ 0` and `E₆` likewise, and `Δ` as the product `q ∏ (1 − qⁿ)²⁴`.
  The port is a `module` package that is not built here, so its two definitions are copied verbatim
  (`portE4`, `portE6`, `portDelta`) and shown to be Mathlib's `E₄`, `E₆`, `discriminant`.
* **E8 footing.** With the sealed `thetaE8MF = E₄` (`Vendor.Nov02.DLadder`), `Δ = (Θ_E8³ − E₆²)/1728`.
* **Coefficients.** `qExpansion 1 E₄ = 1 + 240 Σ σ₃(n) qⁿ`, `qExpansion 1 E₆ = 1 − 504 Σ σ₅(n) qⁿ`, hence the analytic
  `q`-expansions of `Δ` and of `E₄³ − 720Δ` are the explicit integer sequences below (all `n`, not a finite check).
  The numbers `τ(n)`, the Leech shells and `j − 720` are then finite evaluations of those sequences.
-/

open UpperHalfPlane MatrixGroups ModularForm EisensteinSeries ModularFormClass
open Finset.HasAntidiagonal
open scoped Real

noncomputable section

namespace RH.LadderRing

/-! ## 1. Bridge to the port -/

section Bridge

/-- The port's `E₄` (`SpherePacking/ModularForms/EisensteinBase.lean`), copied. Its congruence-condition argument
`standardcongruencecondition` is the zero vector of `Fin 2 → ZMod 1`. -/
def portE4 : ModularForm (CongruenceSubgroup.Gamma (1 : ℕ)) 4 :=
  (1 / 2 : ℂ) • eisensteinSeriesMF (by decide) 0

/-- The port's `E₆`, copied. -/
def portE6 : ModularForm (CongruenceSubgroup.Gamma (1 : ℕ)) 6 :=
  (1 / 2 : ℂ) • eisensteinSeriesMF (by decide) 0

/-- The port's `Δ` (`SpherePacking/ModularForms/Delta/Basic.lean`, `Δ`), copied. -/
def portDelta (z : ℍ) : ℂ := Complex.exp (2 * π * Complex.I * z) * ∏' (n : ℕ),
    (1 - Complex.exp (2 * π * Complex.I * (n + 1) * z)) ^ 24

/-- The port's `E₄` is Mathlib's normalised weight-4 Eisenstein series (definitionally). -/
theorem portE4_apply (z : ℍ) : portE4 z = ModularForm.E₄ z := rfl

/-- The port's `E₆` is Mathlib's normalised weight-6 Eisenstein series (definitionally). -/
theorem portE6_apply (z : ℍ) : portE6 z = ModularForm.E₆ z := rfl

/-- The port's `E₄` and Mathlib's `E₄` are the same function. -/
theorem portE4_eq : (portE4 : ℍ → ℂ) = (ModularForm.E₄ : ℍ → ℂ) := rfl

/-- The port's `E₆` and Mathlib's `E₆` are the same function. -/
theorem portE6_eq : (portE6 : ℍ → ℂ) = (ModularForm.E₆ : ℍ → ℂ) := rfl

/-- The port's product `Δ` is Mathlib's `discriminant` (`η²⁴`). -/
theorem portDelta_eq (z : ℍ) : portDelta z = ModularForm.discriminant z := by
  have h1 : Complex.exp (2 * π * Complex.I * z) = Function.Periodic.qParam 1 z := by
    simp [Function.Periodic.qParam]
  have h2 : ∀ n : ℕ, Complex.exp (2 * π * Complex.I * (n + 1) * z) = ModularForm.eta_q n z := by
    intro n
    simp only [ModularForm.eta_q, Function.Periodic.qParam, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [ModularForm.discriminant_eq_q_prod, portDelta, h1]
  simp only [h2]

/-- The port's `Delta_apply_eq_one_div_1728_mul_E4_pow_three_sub_E6_sq`, on the port's own objects, reproved from Mathlib. -/
theorem portDelta_eq_one_div_1728 (z : ℍ) :
    portDelta z = (1 / 1728 : ℂ) * (portE4 z ^ 3 - portE6 z ^ 2) := by
  rw [portDelta_eq, portE4_apply, portE6_apply, ModularForm.discriminant_eq_E₄_cube_sub_E₆_sq]
  ring

end Bridge

/-! ## 2. `Δ = (Θ_E8³ − E₆²) / 1728` -/

section Footing

open RH.DLadder in
/-- `Δ = (Θ_{E₈}³ − E₆²) / 1728`, with the sealed `Θ_{E₈} = E₄` (`thetaE8MF`). -/
theorem discriminant_eq_thetaE8_cube_sub_E6_sq (z : ℍ) :
    ModularForm.discriminant z = (thetaE8MF z ^ 3 - ModularForm.E₆ z ^ 2) / 1728 := by
  rw [thetaE8MF_eq_E4_vendored]
  exact ModularForm.discriminant_eq_E₄_cube_sub_E₆_sq z

open RH.DLadder in
/-- The same identity in the graded ring `⨁ k, M_k(SL₂(ℤ))`: `Δ = (1/1728)(Θ_{E₈}³ − E₆²)`. -/
theorem discriminant_eq_thetaE8_cube_sub_E6_sq_graded :
    DirectSum.of (ModularForm 𝒮ℒ) 12 CuspForm.discriminant =
      (1 / 1728 : ℂ) • (.of (ModularForm 𝒮ℒ) 4 thetaE8MF ^ 3 - .of (ModularForm 𝒮ℒ) 6 ModularForm.E₆ ^ 2) := by
  rw [thetaE8MF_eq_E4_vendored]
  exact ModularForm.discriminant_eq_E₄_cube_sub_E₆_sq_graded

end Footing

/-! ## 3. Coefficient sequences and the analytic `q`-expansions -/

section Sequences

/-- `σ_k(n) = Σ_{d ∣ n} d^k`, as an integer. -/
def sig (k n : ℕ) : ℤ := ∑ d ∈ Nat.divisors n, (d : ℤ) ^ k

/-- `q`-coefficients of `E₄`: `1, 240 σ₃(1), 240 σ₃(2), …`. -/
def e4c (n : ℕ) : ℤ := if n = 0 then 1 else 240 * sig 3 n

/-- `q`-coefficients of `E₆`: `1, −504 σ₅(1), −504 σ₅(2), …`. -/
def e6c (n : ℕ) : ℤ := if n = 0 then 1 else -504 * sig 5 n

/-- Cauchy product of two coefficient sequences. -/
def cauchy (a b : ℕ → ℤ) (n : ℕ) : ℤ := ∑ p ∈ antidiagonal n, a p.1 * b p.2

/-- `q`-coefficients of `E₄³`. -/
def cube4 : ℕ → ℤ := cauchy (cauchy e4c e4c) e4c

/-- `q`-coefficients of `E₆²`. -/
def sq6 : ℕ → ℤ := cauchy e6c e6c

/-- `τ(n) = (E₄³ − E₆²)_n / 1728` (integer division; exactness is checked for the indices used, and for all `n` the
analytic theorem `qExpansion_discriminant_coeff` has the real division). -/
def tauc (n : ℕ) : ℤ := (cube4 n - sq6 n) / 1728

/-- `q`-coefficients of `E₄³ − 720 Δ`. -/
def leechc (n : ℕ) : ℤ := cube4 n - 720 * tauc n

/-- The first `N` terms of a sequence. -/
def lst (f : ℕ → ℤ) (N : ℕ) : List ℤ := (List.range N).map f

theorem qExpansion_E4_coeff (n : ℕ) : (qExpansion 1 ⇑ModularForm.E₄).coeff n = (e4c n : ℂ) := by
  rw [E_qExpansion_coeff (by norm_num : 3 ≤ 4) ⟨2, rfl⟩ n,
    show bernoulli 4 = -1 / 30 by decide +kernel]
  unfold e4c sig
  split_ifs with h
  · simp
  · push_cast; norm_num [ArithmeticFunction.sigma_apply]

theorem qExpansion_E6_coeff (n : ℕ) : (qExpansion 1 ⇑ModularForm.E₆).coeff n = (e6c n : ℂ) := by
  rw [E_qExpansion_coeff (by norm_num : 3 ≤ 6) ⟨3, rfl⟩ n,
    show bernoulli 6 = 1 / 42 by decide +kernel]
  unfold e6c sig
  split_ifs with h
  · simp
  · push_cast; norm_num [ArithmeticFunction.sigma_apply]

/-- The `ℤ`-power series with coefficients `e4c`. -/
def E4Z : PowerSeries ℤ := PowerSeries.mk e4c
/-- The `ℤ`-power series with coefficients `e6c`. -/
def E6Z : PowerSeries ℤ := PowerSeries.mk e6c

theorem qExpansion_E4_eq : qExpansion 1 ⇑ModularForm.E₄ = E4Z.map (Int.castRingHom ℂ) := by
  ext n; simp [E4Z, qExpansion_E4_coeff]

theorem qExpansion_E6_eq : qExpansion 1 ⇑ModularForm.E₆ = E6Z.map (Int.castRingHom ℂ) := by
  ext n; simp [E6Z, qExpansion_E6_coeff]

private theorem coeff_mul_cauchy (P Q : PowerSeries ℤ) (n : ℕ) :
    PowerSeries.coeff n (P * Q) = cauchy (fun m => PowerSeries.coeff m P) (fun m => PowerSeries.coeff m Q) n := by
  rw [PowerSeries.coeff_mul]; rfl

theorem coeff_E4Z_cube (n : ℕ) : PowerSeries.coeff n (E4Z ^ 3) = cube4 n := by
  rw [pow_succ, pow_succ, pow_one, coeff_mul_cauchy, cube4]
  simp only [E4Z, PowerSeries.coeff_mk]
  congr 1
  funext m
  rw [coeff_mul_cauchy]; simp [cauchy]

theorem coeff_E6Z_sq (n : ℕ) : PowerSeries.coeff n (E6Z ^ 2) = sq6 n := by
  rw [pow_succ, pow_one, coeff_mul_cauchy, sq6]
  simp [E6Z]

/-- `(E₄³ − E₆²)/1728` as a level-one modular form of weight 12. -/
def deltaForm : ModularForm 𝒮ℒ 12 :=
  (1 / 1728 : ℂ) • (ModularForm.mcast (by decide) (ModularForm.E₄.pow 3) -
    ModularForm.mcast (by decide) (ModularForm.E₆.pow 2))

theorem deltaForm_apply (z : ℍ) : deltaForm z = (ModularForm.E₄ z ^ 3 - ModularForm.E₆ z ^ 2) / 1728 := by
  have h4 : (ModularForm.E₄.pow 3) z = ModularForm.E₄ z ^ 3 := by rw [ModularForm.coe_pow]; rfl
  have h6 : (ModularForm.E₆.pow 2) z = ModularForm.E₆ z ^ 2 := by rw [ModularForm.coe_pow]; rfl
  simp [deltaForm, h4, h6]; ring

theorem coe_deltaForm : ⇑deltaForm = ModularForm.discriminant := by
  funext z; rw [deltaForm_apply, ModularForm.discriminant_eq_E₄_cube_sub_E₆_sq]

theorem qExpansion_discriminant_eq :
    qExpansion 1 ModularForm.discriminant =
      (1 / 1728 : ℂ) • ((qExpansion 1 ⇑ModularForm.E₄) ^ 3 - (qExpansion 1 ⇑ModularForm.E₆) ^ 2) := by
  rw [← coe_deltaForm, deltaForm, FunLike.coe_smul,
    ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL]
  simp only [FunLike.coe_sub, ModularForm.coe_mcast,
    ModularForm.qExpansion_sub one_pos one_mem_strictPeriods_SL,
    ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL]

/-- **The `q`-expansion of `Δ`, all `n`:** `Δ = Σ ((E₄³ − E₆²)_n / 1728) qⁿ`, `E₄`, `E₆` through `σ₃`, `σ₅`. -/
theorem qExpansion_discriminant_coeff (n : ℕ) :
    (qExpansion 1 ModularForm.discriminant).coeff n = ((cube4 n - sq6 n : ℤ) : ℂ) / 1728 := by
  rw [qExpansion_discriminant_eq, qExpansion_E4_eq, qExpansion_E6_eq]
  have e4 : (E4Z.map (Int.castRingHom ℂ)) ^ 3 = (E4Z ^ 3).map (Int.castRingHom ℂ) := (map_pow _ _ _).symm
  have e6 : (E6Z.map (Int.castRingHom ℂ)) ^ 2 = (E6Z ^ 2).map (Int.castRingHom ℂ) := (map_pow _ _ _).symm
  rw [e4, e6, PowerSeries.coeff_smul, map_sub, PowerSeries.coeff_map, PowerSeries.coeff_map,
    coeff_E4Z_cube, coeff_E6Z_sq]
  simp only [smul_eq_mul, eq_intCast, Int.cast_sub]
  ring


/-! ### `E₄³ − 720 Δ`, written with the E8 theta -/

open RH.DLadder in
/-- `Θ_{E₈}³ − 720 Δ` as a level-one modular form of weight 12 (the Leech theta series is, classically, this form; that
classical statement is not proved here, only the coefficient match with `Thermo47.leech_shells`). -/
def leechForm : ModularForm 𝒮ℒ 12 :=
  ModularForm.mcast (by decide) (thetaE8MF.pow 3) - (720 : ℂ) • deltaForm

open RH.DLadder in
theorem leechForm_apply (z : ℍ) :
    leechForm z = thetaE8MF z ^ 3 - 720 * ModularForm.discriminant z := by
  have h : (thetaE8MF.pow 3) z = thetaE8MF z ^ 3 := by rw [ModularForm.coe_pow]; rfl
  have h' : deltaForm z = ModularForm.discriminant z := congrFun coe_deltaForm z
  simp [leechForm, h, h']

open RH.DLadder in
/-- **The `q`-expansion of `Θ_{E₈}³ − 720Δ`, all `n`:** coefficient `(E₄³)_n − 720 · (E₄³ − E₆²)_n / 1728`. -/
theorem qExpansion_leech_coeff (n : ℕ) :
    (qExpansion 1 ⇑leechForm).coeff n =
      (cube4 n : ℂ) - 720 * (((cube4 n - sq6 n : ℤ) : ℂ) / 1728) := by
  have hq : qExpansion 1 ⇑leechForm =
      (qExpansion 1 ⇑ModularForm.E₄) ^ 3 - (720 : ℂ) • qExpansion 1 ModularForm.discriminant := by
    rw [leechForm, FunLike.coe_sub,
      ModularForm.qExpansion_sub one_pos one_mem_strictPeriods_SL, FunLike.coe_smul,
      ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL, coe_deltaForm, ModularForm.coe_mcast,
      ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL, thetaE8MF_eq_E4_vendored]
  rw [hq, qExpansion_E4_eq]
  have e4 : (E4Z.map (Int.castRingHom ℂ)) ^ 3 = (E4Z ^ 3).map (Int.castRingHom ℂ) := (map_pow _ _ _).symm
  rw [e4, map_sub, PowerSeries.coeff_smul, PowerSeries.coeff_map, coeff_E4Z_cube,
    qExpansion_discriminant_coeff]
  simp

/-! ## 4. Finite evaluations: `τ`, the Leech shells, `j − 720` -/

/-- `1728 ∣ (E₄³ − E₆²)_n` for `n < 12`, so `tauc` is exact there. -/
theorem tau_exact : ∀ n ∈ Finset.range 12, (1728 : ℤ) ∣ cube4 n - sq6 n := by decide +kernel

/-- `τ(0..11)`: Ramanujan's tau, from `σ₃`, `σ₅` alone. -/
theorem tau_values : lst tauc 12 =
    [0, 1, -24, 252, -1472, 4830, -6048, -16744, 84480, -113643, -115920, 534612] := by decide +kernel

/-- `E₄³ − 720Δ = 1 + 0·q + 196560 q² + 16773120 q³ + 398034000 q⁴ + …` (the first twelve coefficients; the first four
nonconstant ones are the Leech shells of `Thermo47.leech_shells`). -/
theorem leech_values : lst leechc 12 =
    [1, 0, 196560, 16773120, 398034000, 4629381120, 34417656000, 187489935360, 814879774800,
      2975551488000, 9486551299680, 27052945920000] := by decide +kernel

/-- The analytic `q`-coefficients of `Δ` are `τ(n)` for `n < 12`. -/
theorem qExpansion_discriminant_coeff_tau (n : ℕ) (hn : n < 12) :
    (qExpansion 1 ModularForm.discriminant).coeff n = (tauc n : ℂ) := by
  obtain ⟨t, ht⟩ := tau_exact n (Finset.mem_range.2 hn)
  rw [qExpansion_discriminant_coeff, ht, tauc, ht]
  rw [Int.mul_ediv_cancel_left _ (by norm_num)]
  push_cast; ring

/-- The analytic `q`-coefficients of `Θ_{E₈}³ − 720Δ` are `leechc n` for `n < 12`. -/
theorem qExpansion_leech_coeff_values (n : ℕ) (hn : n < 12) :
    (qExpansion 1 ⇑leechForm).coeff n = (leechc n : ℂ) := by
  rw [qExpansion_leech_coeff, leechc]
  obtain ⟨t, ht⟩ := tau_exact n (Finset.mem_range.2 hn)
  rw [tauc, ht, Int.mul_ediv_cancel_left _ (by norm_num)]
  push_cast; ring

/-- The analytic first coefficients of `Θ_{E₈}³ − 720Δ`: `1, 0, 196560, 16773120` (the Leech theta series begins
`1 + 196560 q² + 16773120 q³`). -/
theorem qExpansion_leech_first_four :
    (qExpansion 1 ⇑leechForm).coeff 0 = 1 ∧ (qExpansion 1 ⇑leechForm).coeff 1 = 0 ∧
    (qExpansion 1 ⇑leechForm).coeff 2 = 196560 ∧ (qExpansion 1 ⇑leechForm).coeff 3 = 16773120 := by
  have h : lst leechc 4 = [1, 0, 196560, 16773120] := by decide +kernel
  have h0 : leechc 0 = 1 := by decide +kernel
  have h1 : leechc 1 = 0 := by decide +kernel
  have h2 : leechc 2 = 196560 := by decide +kernel
  have h3 : leechc 3 = 16773120 := by decide +kernel
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [qExpansion_leech_coeff_values 0 (by norm_num), h0]; norm_num
  · rw [qExpansion_leech_coeff_values 1 (by norm_num), h1]; norm_num
  · rw [qExpansion_leech_coeff_values 2 (by norm_num), h2]; norm_num
  · rw [qExpansion_leech_coeff_values 3 (by norm_num), h3]; norm_num

/-- `Δ / q = Σ τ(m+1) qᵐ = 1 − 24 q + 252 q² − …`. -/
def dq (m : ℕ) : ℤ := tauc (m + 1)

/-- `q · (1/Δ) = Σ p₂₄(m) qᵐ = 1 + 24 q + 324 q² + 3200 q³ + …` (coefficients of `∏ (1 − qⁿ)⁻²⁴`). So
`1/Δ = q⁻¹ + 24 + 324 q + 3200 q² + …`; `p24 2 = 324` is the coefficient of `q¹` in `1/Δ`. -/
def p24 (m : ℕ) : ℤ :=
  [1, 24, 324, 3200, 25650, 176256, 1073720, 5930496, 30178575, 143184000, 639249300].getD m 0

/-- `q · (j − 720) = Σ jm(m) qᵐ = 1 + 24 q + 196884 q² + 21493760 q³ + …`; so
`j − 720 = q⁻¹ + 24 + 196884 q + 21493760 q² + …` (`jm m` is the coefficient of `q^(m-1)` in `j − 720`). -/
def jm (m : ℕ) : ℤ :=
  [1, 24, 196884, 21493760, 864299970, 20245856256, 333202640600, 4252023300096, 44656994071935,
    401490886656000, 3176440229784420].getD m 0

/-- `p24` inverts `Δ/q`: `(Δ/q)(q · 1/Δ) = 1` through order `q¹⁰`. -/
theorem p24_inverse : ∀ n ∈ Finset.range 11, cauchy dq p24 n = if n = 0 then 1 else 0 := by decide +kernel

/-- `(Δ/q) · (q (j − 720)) = E₄³ − 720Δ`, i.e. `(E₄³ − 720Δ)/Δ = j − 720`, through order `q¹⁰`. -/
theorem jm_times_delta : ∀ n ∈ Finset.range 11, cauchy dq jm n = leechc n := by decide +kernel

/-- `q (j − 720) = (q · 1/Δ) · (E₄³ − 720Δ)`: the Laurent expansion of `(E₄³ − 720Δ)/Δ`, through order `q¹⁰`. -/
theorem jm_eq_p24_mul_leech : ∀ n ∈ Finset.range 11, jm n = cauchy p24 leechc n := by decide +kernel

/-- `(E₄³ − 720Δ)/Δ = q⁻¹ + 24 + 196884 q + …`, and `196884 = 196560 + 324 = 196883 + 1`.
Exactly: `jm 2 = p24 2 · leechc 0 + p24 1 · leechc 1 + p24 0 · leechc 2` with `p24 2 = 324` (the `q¹` coefficient of
`1/Δ`), `leechc 1 = 0`, `leechc 2 = 196560`; and `196883 + 1 = 196884` with `196883` the dimension of the smallest
nontrivial Monster representation (only the arithmetic is proved, not the representation theory). -/
theorem coefficient_196884 :
    jm 0 = 1 ∧ jm 1 = 24 ∧ jm 2 = 196884 ∧
    jm 2 = p24 2 * leechc 0 + p24 1 * leechc 1 + p24 0 * leechc 2 ∧
    p24 2 = 324 ∧ leechc 0 = 1 ∧ leechc 1 = 0 ∧ leechc 2 = 196560 ∧
    (196884 : ℤ) = 196560 + 324 ∧ (196884 : ℤ) = 196883 + 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by norm_num, by norm_num⟩ <;> decide +kernel

end Sequences

/-! ## 5. Every level-one form is a polynomial in `Θ_{E₈}` and `E₆` -/

section Generation

open RH.DLadder

/-- The monomial `Θ_{E₈}^a E₆^b`, as a level-one modular form of weight `4a + 6b`. -/
def monoForm (a b : ℕ) (k : ℤ) (h : (a : ℤ) * 4 + (b : ℤ) * 6 = k) : ModularForm 𝒮ℒ k :=
  ModularForm.mcast h ((thetaE8MF.pow a).mul (ModularForm.E₆.pow b))

theorem monoForm_apply (a b : ℕ) (k : ℤ) (h : (a : ℤ) * 4 + (b : ℤ) * 6 = k) (z : ℍ) :
    monoForm a b k h z = thetaE8MF z ^ a * ModularForm.E₆ z ^ b := by
  have e1 : (thetaE8MF.pow a) z = thetaE8MF z ^ a := by rw [ModularForm.coe_pow]; rfl
  have e2 : (ModularForm.E₆.pow b) z = ModularForm.E₆ z ^ b := by rw [ModularForm.coe_pow]; rfl
  have : monoForm a b k h z = ((thetaE8MF.pow a).mul (ModularForm.E₆.pow b)) z := by
    simp [monoForm]
  rw [this, show ((thetaE8MF.pow a).mul (ModularForm.E₆.pow b)) z =
    (thetaE8MF.pow a) z * (ModularForm.E₆.pow b) z from by rw [ModularForm.coe_mul]; rfl, e1, e2]

theorem monoForm_coeff_zero (a b : ℕ) (k : ℤ) (h : (a : ℤ) * 4 + (b : ℤ) * 6 = k) :
    (qExpansion 1 ⇑(monoForm a b k h)).coeff 0 = 1 := by
  rw [monoForm, ModularForm.coe_mcast, ModularForm.qExpansion_mul one_pos one_mem_strictPeriods_SL,
    ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL,
    ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL, thetaE8MF_eq_E4_vendored]
  rw [PowerSeries.coeff_zero_eq_constantCoeff, map_mul, map_pow, map_pow,
    ← PowerSeries.coeff_zero_eq_constantCoeff]
  simp [qExpansion_E4_coeff, qExpansion_E6_coeff, e4c, e6c]

/-- One step of the ladder: `f = c · Θ^a E₆^b + Δ · g` with `g` of weight `k − 12`
(`c` the constant `q`-coefficient of `f`). -/
theorem split_off_discriminant (a b : ℕ) (k : ℤ) (h : (a : ℤ) * 4 + (b : ℤ) * 6 = k)
    (f : ModularForm 𝒮ℒ k) :
    ∃ g : ModularForm 𝒮ℒ (k - 12), ∀ z : ℍ,
      f z = (qExpansion 1 ⇑f).coeff 0 * (thetaE8MF z ^ a * ModularForm.E₆ z ^ b) +
        ModularForm.discriminant z * g z := by
  have hc : ModularForm.IsCuspForm (f - (qExpansion 1 ⇑f).coeff 0 • monoForm a b k h) :=
    ModularForm.sub_smul_isCuspForm f _ (monoForm_coeff_zero a b k h)
  have hc0 := (ModularForm.isCuspForm_iff_coeffZero_eq_zero _).1 hc
  refine ⟨CuspForm.discriminantEquiv (ModularForm.toCuspForm _ hc0), fun z => ?_⟩
  have e := ModularForm.discriminant_mul_discriminantEquiv_apply (ModularForm.toCuspForm _ hc0) z
  rw [ModularForm.toCuspForm_apply] at e
  have e' : (f - (qExpansion 1 ⇑f).coeff 0 • monoForm a b k h) z =
      f z - (qExpansion 1 ⇑f).coeff 0 * monoForm a b k h z := by simp
  rw [e', monoForm_apply] at e
  linear_combination -e

/-- **Every level-one modular form, of any weight, is a polynomial in `Θ_{E₈}` and `E₆`**:
`f(z) = P(Θ_{E₈}(z), E₆(z))` for a polynomial `P` over `ℂ`. (Weight `4a + 6b` monomials; the proof is the
ladder `f ↦ (f − f(∞)·Θ^a E₆^b)/Δ` on weights, down to weight `< 4`, where `M_k` is `0` or the constants.) -/
theorem levelOne_generated_aux (n : ℕ) : ∀ (k : ℤ), k ≤ n → ∀ f : ModularForm 𝒮ℒ k,
    ∃ P : MvPolynomial (Fin 2) ℂ, ∀ z : ℍ, f z = MvPolynomial.eval ![thetaE8MF z, ModularForm.E₆ z] P := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro k hk f
    -- weight 0 and negative weight
    by_cases hneg : k < 0
    · exact ⟨0, fun z => by simp [levelOne_neg_weight_eq_zero hneg f]⟩
    by_cases hodd : Odd k
    · exact ⟨0, fun z => by simp [ModularForm.levelOne_odd_weight_eq_zero hodd f]⟩
    by_cases h0 : k = 0
    · subst h0
      obtain ⟨c, hc⟩ := levelOne_weight_zero_const f
      exact ⟨MvPolynomial.C c, fun z => by simp [congrFun hc z]⟩
    by_cases h2 : k = 2
    · subst h2
      have : f = 0 := rank_zero_iff_forall_zero.1 ModularForm.levelOne_weight_two_rank_zero f
      exact ⟨0, fun z => by simp [this]⟩
    -- k even, k ≥ 4
    have hk4 : 4 ≤ k := by
      rcases Int.even_or_odd k with he | ho
      · obtain ⟨m, hm⟩ := he; omega
      · exact absurd ho hodd
    obtain ⟨a, b, hab⟩ : ∃ a b : ℕ, (a : ℤ) * 4 + (b : ℤ) * 6 = k := by
      have he : Even k := by simpa using hodd
      obtain ⟨m, hm⟩ := he
      rcases Int.even_or_odd m with ⟨j, hj⟩ | ⟨j, hj⟩
      · refine ⟨j.toNat, 0, ?_⟩
        omega
      · refine ⟨(j - 1).toNat, 1, ?_⟩
        omega
    obtain ⟨g, hg⟩ := split_off_discriminant a b k hab f
    obtain ⟨Q, hQ⟩ := ih (k - 12).toNat (by omega) (k - 12) (by omega) g
    refine ⟨MvPolynomial.C ((qExpansion 1 ⇑f).coeff 0) * (MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ b) +
      (MvPolynomial.C (1 / 1728 : ℂ) * (MvPolynomial.X 0 ^ 3 - MvPolynomial.X 1 ^ 2)) * Q, fun z => ?_⟩
    rw [hg z, hQ z, discriminant_eq_thetaE8_cube_sub_E6_sq z]
    simp only [map_add, map_mul, map_pow, map_sub, MvPolynomial.eval_C, MvPolynomial.eval_X,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    ring

/-- **Every level-one modular form is a polynomial in `Θ_{E₈}` and `E₆`.** -/
theorem levelOne_generated (k : ℤ) (f : ModularForm 𝒮ℒ k) :
    ∃ P : MvPolynomial (Fin 2) ℂ, ∀ z : ℍ, f z = MvPolynomial.eval ![thetaE8MF z, ModularForm.E₆ z] P := by
  exact levelOne_generated_aux k.toNat k (Int.self_le_toNat k) f

end Generation

end RH.LadderRing
