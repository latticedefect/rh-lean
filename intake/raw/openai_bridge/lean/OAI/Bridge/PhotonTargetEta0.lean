import OAI.Bridge.PhotonLevel

/-!
# The photon target of the trivial character `η₀` (2026-10-20)

`photonTargetEta0 : PhotonTarget` is the `ℤ[ω]` lattice theta at level `Q = 3`, with
`b(n) = r(n)/6`, `r(n) = #{(x, y) ∈ ℤ² : x² − xy + y² = n}` (so `b(0) = 1/6`, `B = 5`).
`photonTarget_eta0_L`: its L-function is OpenAI's, `L_b(s) = L(η₀, s)` for `s ≠ 0, 1`.

* **Theta identity** (`theta_bEta0_eq`): `θ_b(3, t) = f(2t/√3)/6`, `f = (pair (coefficients η₀)).f`, since
  every coefficient of `η₀` is `1` (`elementCoeff_eta0`; the modulus is `⊤`) and
  `e^{−2πnt/√3} = e^{−πn(2t/√3)}`.
* **Dual theta** (`pair_g_eq`): at period `1` (`period_eta0`), `g(t) = (2/√3) f(4t/3)`. OpenAI's `g` is
  `3^{−1/2} Σ_{m,n} (1 + (−1)^{m+n}) e^{−π(m² + n²/3)t}` (the two parity classes, `cosKernel` sums); the
  sign kills `m + n` odd and `(x, y) ↦ (y, 2x − y)` carries `m² + n²/3` to `(4/3)(x² − xy + y²)`.
* **Functional equation** (`theta_bEta0_fe`): OpenAI's `h_feq` (`ε = 1`, `k = 1`) gives
  `f(1/x) = x·(2/√3) f(4x/3)`, i.e. `θ_b(3, 1/y) = y·θ_b(3, y)`.
* **L identity**: for `Re s > 1`, `Λ_b(s) = ∫_0^∞ (θ_b − b₀) t^{s−1} dt` (`completed_eq_mellin`, for any
  photon target) `= (1/6)(2/√3)^{−s} Λ_{η₀}(s)` (`psi_mellin`, Mathlib's `hasMellin` and
  `mellin_comp_mul_left`). Both sides are analytic off `{0, 1}`, so `completed_eq` holds there, and
  `(2/√3)^{−s} = π^s (√3/2π)^s` turns `L_b = Λ_b/((√3/2π)^s Γ(s))` into `π^s Γ(s)⁻¹ Λ_{η₀}(s)/6`.

Note: `scale 3 = √3/(2π) < 1`, so the `1 ≤ scale T.Q` bounds of `PhotonLevelBound` do not apply verbatim
to this target; `Q = 3` is forced by `L_b = L(η₀, ·)` (a level `3m²` would give `m^{−s} L(η₀, s)`).
-/

namespace OAI

noncomputable section
open Filter Topology MeasureTheory Complex Set
open scoped Real

namespace Bridge.PhotonEta0
open SevenEighths SevenEighths.HeckeFamily SevenEighths.EisensteinTheta Bridge.CMStrip
  Bridge.PhotonLevels Bridge.Hurwitz

/-! ### OpenAI's trivial character: every coefficient is `1`, the period is `1` -/

lemma eta0_modulus : η₀.modulus = ⊤ := by
  show HeckeDirichlet.modulus 1 = ⊤
  simp [HeckeDirichlet.modulus]

lemma elementCoeff_eta0 (z : O) : elementCoeff η₀ z = 1 := by
  have h : Ideal.Quotient.mk η₀.modulus z = Ideal.Quotient.mk η₀.modulus 1 := by
    rw [Ideal.Quotient.eq, eta0_modulus]; trivial
  rw [elementCoeff, h, ← elementCoeff, elementCoeff_one]

lemma coefficients_eta0 (a : Fin η₀.period × Fin η₀.period) : coefficients η₀ a = 1 :=
  elementCoeff_eta0 _

lemma card_quot_top (M : Ideal O) (hM : M = ⊤) (inst : Fintype (O ⧸ M)) :
    @Fintype.card (O ⧸ M) inst = 1 := by
  have : Subsingleton (O ⧸ M) := Ideal.Quotient.subsingleton_iff.mpr hM
  exact Fintype.card_eq_one_iff.mpr ⟨0, fun y => Subsingleton.elim _ _⟩

lemma period_eta0 : η₀.period = 1 :=
  card_quot_top (HeckeDirichlet.modulus 1) eta0_modulus _

/-! ### OpenAI's lattice theta pair with all weights `1` -/

lemma pair_f_hasSum {N : ℕ} [NeZero N] (w : Fin N × Fin N → ℂ) (hw : ∀ a, w a = 1)
    {t : ℝ} (ht : 0 < t) :
    HasSum (fun n : ℤ × ℤ => ((Real.exp (-π * normForm n.1 n.2 * t) : ℝ) : ℂ))
      ((HeckeTheta.pair w).f t) := by
  have h := HeckeTheta.theta_hasSum w ht
  simpa [HeckeTheta.periodicCoeff, hw] using h

lemma pair_f₀_eq {N : ℕ} [NeZero N] (w : Fin N × Fin N → ℂ) (hw : ∀ a, w a = 1) :
    (HeckeTheta.pair w).f₀ = 1 := by
  rw [HeckeTheta.pair_f₀, hw]

lemma rect_g_hasSum (a b u v : ℝ) (hu : 0 < u) (hv : 0 < v) {t : ℝ} (ht : 0 < t) :
    HasSum (fun n : ℤ × ℤ =>
      (cexp (2 * π * I * a * n.1) * ((Real.exp (-π * n.1 ^ 2 * (u⁻¹ * t)) : ℝ) : ℂ)) *
      (cexp (2 * π * I * b * n.2) * ((Real.exp (-π * n.2 ^ 2 * (v⁻¹ * t)) : ℝ) : ℂ)))
      ((ThetaProduct.rectangularPair a b u v hu hv).g t) := by
  have h₁ := HurwitzZeta.hasSum_int_cosKernel a (mul_pos (inv_pos.mpr hu) ht)
  have h₂ := HurwitzZeta.hasSum_int_cosKernel b (mul_pos (inv_pos.mpr hv) ht)
  have hn₁ : Summable fun n : ℤ => ‖cexp (2 * π * I * a * n) *
      ((Real.exp (-π * n ^ 2 * (u⁻¹ * t)) : ℝ) : ℂ)‖ := summable_norm_iff.mpr h₁.summable
  have hn₂ : Summable fun n : ℤ => ‖cexp (2 * π * I * b * n) *
      ((Real.exp (-π * n ^ 2 * (v⁻¹ * t)) : ℝ) : ℂ)‖ := summable_norm_iff.mpr h₂.summable
  have hs := summable_mul_of_summable_norm hn₁ hn₂
  have hm := h₁.mul h₂ hs
  have hval : (ThetaProduct.rectangularPair a b u v hu hv).g t =
      ((HurwitzZeta.cosKernel a (u⁻¹ * t) : ℝ) : ℂ) * ((HurwitzZeta.cosKernel b (v⁻¹ * t) : ℝ) : ℂ) :=
    rfl
  rw [hval]
  exact hm

lemma parityPair_ε (a b L : ℝ) (hL : 0 < L) (e : Fin 2) :
    (parityPair a b L hL e).ε =
      (1 * (((L ^ 2) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)) * (1 * (((3 * L ^ 2) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)) :=
  rfl

/-- The weight-`1` dual theta at period `1`, as a sum over `ℤ²` with the parity sign. -/
lemma pair_g_hasSum_aux {N : ℕ} [NeZero N] (hN : N = 1) (w : Fin N × Fin N → ℂ)
    (hw : ∀ a, w a = 1) {t : ℝ} (ht : 0 < t) :
    HasSum (fun n : ℤ × ℤ => ((1 / Real.sqrt 3 : ℝ) : ℂ) *
        ((1 + cexp (π * I * (n.2 - n.1))) * cexp (-(π * (n.1 ^ 2 + n.2 ^ 2 / 3) * t))))
      ((HeckeTheta.pair w).g t) := by
  subst hN
  have hL : (0 : ℝ) < ((1 : ℕ) : ℝ) := Nat.cast_pos.mpr (NeZero.pos 1)
  have hP (p : (Fin 1 × Fin 1) × Fin 2) :=
    (rect_g_hasSum (xShift (p.1.1 : ℝ) (p.1.2 : ℝ) ((1 : ℕ) : ℝ) p.2)
      (yShift (p.1.2 : ℝ) ((1 : ℕ) : ℝ) p.2) (((1 : ℕ) : ℝ) ^ 2) (3 * ((1 : ℕ) : ℝ) ^ 2)
      (sq_pos_of_pos hL) (mul_pos (by norm_num) (sq_pos_of_pos hL)) ht).mul_left
      (w p.1 * (parityPair (p.1.1 : ℝ) (p.1.2 : ℝ) ((1 : ℕ) : ℝ) hL p.2).ε)
  have hS := hasSum_sum (s := Finset.univ) (fun p _ => hP p)
  convert hS using 1
  · funext n
    simp [Fintype.sum_prod_type, Fin.sum_univ_two, hw, parityPair_ε, xShift, yShift]
    have h3 : (((3 : ℝ) ^ (-2⁻¹ : ℝ) : ℝ) : ℂ) = ((Real.sqrt 3 : ℝ) : ℂ)⁻¹ := by
      rw [Real.rpow_neg (by norm_num), show (2⁻¹ : ℝ) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow,
        Complex.ofReal_inv]
    have k1 : cexp (-(π * (n.1 : ℂ) ^ 2 * t)) * cexp (-(π * (n.2 : ℂ) ^ 2 * (3⁻¹ * t))) =
        cexp (-(π * ((n.1 : ℂ) ^ 2 + (n.2 : ℂ) ^ 2 / 3) * t)) := by
      rw [← Complex.exp_add]; congr 1; ring
    have k2 : cexp (2 * π * I * (-1 / 2) * n.1) * cexp (-(π * (n.1 : ℂ) ^ 2 * t)) *
        (cexp (2 * π * I * 2⁻¹ * n.2) * cexp (-(π * (n.2 : ℂ) ^ 2 * (3⁻¹ * t)))) =
        cexp (π * I * ((n.2 : ℂ) - n.1)) * cexp (-(π * ((n.1 : ℂ) ^ 2 + (n.2 : ℂ) ^ 2 / 3) * t)) := by
      simp only [← Complex.exp_add]; congr 1; ring
    rw [h3, k1, k2]
    ring
  · simp only [HeckeTheta.pair, HeckeTheta.finitePair, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rfl

/-- **The dual theta of the weight-`1` lattice theta at period `1`:** `g(t) = (2/√3)·f(4t/3)`.
The parity sign kills the classes with `m + n` odd; `(x, y) ↦ (y, 2x − y)` maps `ℤ²` onto the rest,
carrying `m² + n²/3` to `(4/3)(x² − xy + y²)`. -/
lemma pair_g_eq {N : ℕ} [NeZero N] (hN : N = 1) (w : Fin N × Fin N → ℂ) (hw : ∀ a, w a = 1)
    {t : ℝ} (ht : 0 < t) :
    (HeckeTheta.pair w).g t = ((2 / Real.sqrt 3 : ℝ) : ℂ) * (HeckeTheta.pair w).f (4 / 3 * t) := by
  set F : ℤ × ℤ → ℂ := fun n => ((1 / Real.sqrt 3 : ℝ) : ℂ) *
    ((1 + cexp (π * I * (n.2 - n.1))) * cexp (-(π * (n.1 ^ 2 + n.2 ^ 2 / 3) * t))) with hF
  have h1 : HasSum F ((HeckeTheta.pair w).g t) := pair_g_hasSum_aux hN w hw ht
  set φ : ℤ × ℤ → ℤ × ℤ := fun p => (p.2, 2 * p.1 - p.2) with hφ
  have hinj : Function.Injective φ := by
    intro p q h
    simp only [hφ, Prod.mk.injEq] at h
    ext <;> omega
  have hoff : ∀ x ∉ Set.range φ, F x = 0 := by
    intro x hx
    have hodd : ¬ Even (x.1 + x.2) := by
      rintro ⟨k, hk⟩
      exact hx ⟨(k, x.1), by simp only [hφ]; ext <;> simp; omega⟩
    obtain ⟨m, hm⟩ := Int.not_even_iff_odd.mp (by
      rw [Int.even_sub, iff_comm]; rwa [Int.even_add] at hodd : ¬ Even (x.2 - x.1))
    have he : cexp (π * I * ((x.2 : ℂ) - x.1)) = -1 := by
      rw [show π * I * ((x.2 : ℂ) - x.1) = (m : ℂ) * (2 * π * I) + π * I by
        rw [show (x.2 : ℂ) - x.1 = ((x.2 - x.1 : ℤ) : ℂ) by push_cast; ring, hm]; push_cast; ring,
        Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, Complex.exp_pi_mul_I]
      ring
    simp only [hF, he]
    ring
  have h2 : HasSum (F ∘ φ) ((HeckeTheta.pair w).g t) := (hinj.hasSum_iff hoff).mpr h1
  have h3 : HasSum (F ∘ φ) (((2 / Real.sqrt 3 : ℝ) : ℂ) * (HeckeTheta.pair w).f (4 / 3 * t)) := by
    have := (pair_f_hasSum w hw (by positivity : 0 < 4 / 3 * t)).mul_left
      ((2 / Real.sqrt 3 : ℝ) : ℂ)
    convert this using 1
    funext p
    simp only [Function.comp_apply, hφ, hF]
    have e1 : cexp (π * I * (((2 * p.1 - p.2 : ℤ) : ℂ) - ((p.2 : ℤ) : ℂ))) = 1 := by
      rw [show π * I * (((2 * p.1 - p.2 : ℤ) : ℂ) - ((p.2 : ℤ) : ℂ)) =
        ((p.1 - p.2 : ℤ) : ℂ) * (2 * π * I) by push_cast; ring]
      exact Complex.exp_int_mul_two_pi_mul_I _
    have e2 : cexp (-(π * (((p.2 : ℤ) : ℂ) ^ 2 + ((2 * p.1 - p.2 : ℤ) : ℂ) ^ 2 / 3) * t)) =
        ((Real.exp (-π * normForm p.1 p.2 * (4 / 3 * t)) : ℝ) : ℂ) := by
      rw [Complex.ofReal_exp]; congr 1; unfold normForm; push_cast; ring
    rw [e1, e2]
    push_cast
    ring
  exact h2.unique h3

/-! ### The coefficients `b(n) = r(n)/6` and the theta identity -/

/-- The norm form `x² − xy + y²` on `ℤ²`, as a natural number. -/
def normNat (p : ℤ × ℤ) : ℕ := (p.1 ^ 2 - p.1 * p.2 + p.2 ^ 2).toNat

lemma normInt_nonneg (x y : ℤ) : 0 ≤ x ^ 2 - x * y + y ^ 2 := by
  nlinarith [sq_nonneg (x - y), sq_nonneg x, sq_nonneg y]

lemma normNat_cast_int (p : ℤ × ℤ) : ((normNat p : ℕ) : ℤ) = p.1 ^ 2 - p.1 * p.2 + p.2 ^ 2 :=
  Int.toNat_of_nonneg (normInt_nonneg p.1 p.2)

lemma normNat_cast (p : ℤ × ℤ) : ((normNat p : ℕ) : ℝ) = normForm p.1 p.2 := by
  have h : (((normNat p : ℕ) : ℤ) : ℝ) = ((p.1 ^ 2 - p.1 * p.2 + p.2 ^ 2 : ℤ) : ℝ) := by
    rw [normNat_cast_int]
  unfold normForm
  push_cast at h
  exact_mod_cast h

/-- **The photon coefficients of `η₀`:** `b(n) = r(n)/6`, where `r(n) = #{(x, y) ∈ ℤ² : x² − xy + y² = n}`
(the number of `z ∈ ℤ[ω]` of norm `n`). So `b(0) = 1/6`. -/
def bEta0 (n : ℕ) : ℂ := (6 : ℂ)⁻¹ * (Nat.card (normNat ⁻¹' {n}) : ℂ)

/-- **The theta identity:** `θ_b(3, t) = f(2t/√3)/6`, with `f` OpenAI's lattice theta of weights `1`. -/
lemma theta_bEta0 {N : ℕ} [NeZero N] (w : Fin N × Fin N → ℂ) (hw : ∀ a, w a = 1)
    {t : ℝ} (ht : 0 < t) :
    theta bEta0 3 t = (6 : ℂ)⁻¹ * (HeckeTheta.pair w).f (2 / Real.sqrt 3 * t) := by
  have hτ : 0 < 2 / Real.sqrt 3 * t := by positivity
  have hf := (pair_f_hasSum w hw hτ).tsum_fiberwise normNat
  have hfib : ∀ n : ℕ, ∑' p : normNat ⁻¹' {n},
      ((Real.exp (-π * normForm (p : ℤ × ℤ).1 (p : ℤ × ℤ).2 * (2 / Real.sqrt 3 * t)) : ℝ) : ℂ) =
      (Nat.card (normNat ⁻¹' {n}) : ℂ) * ((Real.exp (-2 * π * n * t / Real.sqrt 3) : ℝ) : ℂ) := by
    intro n
    have : ∀ p : normNat ⁻¹' {n},
        ((Real.exp (-π * normForm (p : ℤ × ℤ).1 (p : ℤ × ℤ).2 * (2 / Real.sqrt 3 * t)) : ℝ) : ℂ) =
        ((Real.exp (-2 * π * n * t / Real.sqrt 3) : ℝ) : ℂ) := by
      rintro ⟨p, hp⟩
      have hp' : normNat p = n := hp
      rw [← normNat_cast, hp']
      congr 2
      field_simp
    rw [tsum_congr this, tsum_const, nsmul_eq_mul]
  simp_rw [hfib] at hf
  unfold theta bEta0
  rw [← (hf.mul_left (6 : ℂ)⁻¹).tsum_eq]
  exact tsum_congr fun n => by ring

/-- The lattice theta of `η₀` at the photon scale: `θ_b(3, t) = f(2t/√3)/6`. -/
lemma theta_bEta0_eq {t : ℝ} (ht : 0 < t) :
    theta bEta0 3 t = (6 : ℂ)⁻¹ * (HeckeTheta.pair (coefficients η₀)).f (2 / Real.sqrt 3 * t) :=
  theta_bEta0 _ coefficients_eta0 ht

/-- **The functional equation** `θ_b(3, 1/y) = y·θ_b(3, y)`, from OpenAI's `h_feq` and `g(t) = (2/√3) f(4t/3)`. -/
lemma theta_bEta0_fe {y : ℝ} (hy : 0 < y) :
    theta bEta0 3 (1 / y) = (y : ℂ) * theta bEta0 3 y := by
  set P := HeckeTheta.pair (coefficients η₀) with hP
  set c : ℝ := 2 / Real.sqrt 3 with hc
  have hs3 : 0 < Real.sqrt 3 := by positivity
  have hc0 : 0 < c := by positivity
  have hcc : c * c = 4 / 3 := by
    rw [hc, div_mul_div_comm, Real.mul_self_sqrt (by norm_num)]; norm_num
  have hx : 0 < y / c := div_pos hy hc0
  rw [theta_bEta0_eq (one_div_pos.mpr hy), theta_bEta0_eq hy]
  have hfe := P.h_feq (y / c) hx
  have hε : P.ε = 1 := rfl
  have hk : P.k = 1 := HeckeTheta.pair_k _
  have hg := pair_g_eq period_eta0 (coefficients η₀) coefficients_eta0 hx
  rw [hε, hk, Real.rpow_one, hg] at hfe
  have h1 : c * (1 / y) = 1 / (y / c) := by field_simp
  have h2 : 4 / 3 * (y / c) = c * y := by
    rw [← hcc]; field_simp
  rw [h1, hfe, h2, smul_eq_mul]
  have h3 : ((y / c : ℝ) : ℂ) * ((2 / Real.sqrt 3 : ℝ) : ℂ) = (y : ℂ) := by
    rw [← Complex.ofReal_mul, ← hc, div_mul_cancel₀ _ hc0.ne']
  linear_combination (6 : ℂ)⁻¹ * P.f (c * y) * h3

/-- The norm fiber of `n ≥ 1` lies in the box `[−2n, 2n]²`, so `r(n) ≤ (4n + 1)² ≤ 25 n²`. -/
lemma card_fiber_le {n : ℕ} (hn : 1 ≤ n) : (Nat.card (normNat ⁻¹' {n}) : ℝ) ≤ 25 * (n : ℝ) ^ 2 := by
  set M : ℤ := 2 * n with hM
  set box : Finset (ℤ × ℤ) := Finset.Icc (-M) M ×ˢ Finset.Icc (-M) M with hbox
  have hsub : normNat ⁻¹' {n} ⊆ (box : Set (ℤ × ℤ)) := by
    intro p hp
    have hp' : normNat p = n := hp
    have hpi : p.1 ^ 2 - p.1 * p.2 + p.2 ^ 2 = (n : ℤ) := by rw [← normNat_cast_int, hp']
    have hn' : (1 : ℤ) ≤ n := by exact_mod_cast hn
    simp only [hbox, Finset.coe_product, Finset.coe_Icc, Set.mem_prod, Set.mem_Icc]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
      nlinarith [sq_nonneg (2 * p.1 - p.2), sq_nonneg (2 * p.2 - p.1), sq_nonneg (p.1 + 2 * n),
        sq_nonneg (p.2 + 2 * n), sq_nonneg (p.1 - 2 * n), sq_nonneg (p.2 - 2 * n)]
  have hcard : Nat.card (normNat ⁻¹' {n}) ≤ box.card := by
    rw [Nat.card_coe_set_eq, ← Set.ncard_coe_finset]
    exact Set.ncard_le_ncard hsub (Finset.finite_toSet _)
  have hbc : (box.card : ℝ) = (4 * n + 1) ^ 2 := by
    rw [hbox, Finset.card_product, Int.card_Icc]
    have : M + 1 - -M = ((4 * n + 1 : ℕ) : ℤ) := by rw [hM]; push_cast; ring
    rw [this, Int.toNat_natCast]
    push_cast; ring
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  calc (Nat.card (normNat ⁻¹' {n}) : ℝ) ≤ box.card := by exact_mod_cast hcard
    _ = (4 * n + 1) ^ 2 := hbc
    _ ≤ 25 * (n : ℝ) ^ 2 := by nlinarith

lemma norm_bEta0 (n : ℕ) : ‖bEta0 n‖ = (Nat.card (normNat ⁻¹' {n}) : ℝ) / 6 := by
  rw [bEta0, norm_mul, norm_inv, Complex.norm_natCast]
  norm_num
  ring

lemma bEta0_bound (n : ℕ) : ‖bEta0 n‖ ≤ 5 * (n : ℝ) ^ 2 + ‖bEta0 0‖ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [norm_bEta0]
    have := card_fiber_le hn
    have h0 : 0 ≤ ‖bEta0 0‖ := norm_nonneg _
    nlinarith

/-! ### The photon target -/

/-- **The photon target of `η₀`:** the `ℤ[ω]` lattice theta at level `Q = 3`, `b(n) = r(n)/6`. -/
def photonTargetEta0 : PhotonTarget where
  b := bEta0
  Q := 3
  Q_pos := by norm_num
  B := 5
  b_bound := bEta0_bound
  fe := fun _ hy => theta_bEta0_fe hy

/-! ### The completed function of a photon target is the Mellin transform of `θ_b − b₀`

For `Re s > 1`: split the Mellin integral at `1` and fold `(0, 1]` onto `[1, ∞)` by `t ↦ 1/t`, using
`θ_b(1/t) = t·θ_b(t)`. -/

/-- `ψ = θ_b − b₀`. -/
def psi (T : PhotonTarget) (t : ℝ) : ℂ := theta T.b T.Q t - T.b 0

lemma completed_eq_mellin (T : PhotonTarget) {s : ℂ} (hs : 1 < s.re)
    (hconv : MellinConvergent (psi T) s)
    (hint : ∀ z : ℂ, IntegrableOn (fun t : ℝ => (t : ℂ) ^ z * psi T t) (Ioi 1)) :
    T.completed s = mellin (psi T) s := by
  have hI : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (s - 1) • psi T t) (Ioi 0) := hconv
  have hsplit := setIntegral_union (Ioc_disjoint_Ioi (le_refl (1 : ℝ))) measurableSet_Ioi
    (hI.mono_set Ioc_subset_Ioi_self) (hI.mono_set (Ioi_subset_Ioi zero_le_one))
  rw [Ioc_union_Ioi_eq_Ioi (zero_le_one' ℝ)] at hsplit
  -- the part on `(0, 1)` is a Mellin transform at `−s` after `t ↦ 1/t`
  have h1 : ∫ t in Ioo (0 : ℝ) 1, (t : ℂ) ^ (s - 1) • psi T t =
      mellin (indicator (Ioi 1) (fun u : ℝ => psi T u⁻¹)) (-s) := by
    rw [← mellin_comp_inv]
    unfold mellin
    rw [show Ioo (0 : ℝ) 1 = Ioi 0 ∩ Ioo 0 1 from (inter_eq_right.mpr Ioo_subset_Ioi_self).symm,
      ← setIntegral_indicator measurableSet_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioi (fun t ht => ?_)
    have ht0 : 0 < t := ht
    dsimp only
    by_cases h : t < 1
    · have hi : 1 < t⁻¹ := (one_lt_inv₀ ht0).mpr h
      rw [indicator_of_mem (mem_Ioo.mpr ⟨ht0, h⟩), indicator_of_mem (mem_Ioi.mpr hi), inv_inv]
    · have hi : ¬ 1 < t⁻¹ := fun hi => h ((one_lt_inv₀ ht0).mp hi)
      rw [indicator_of_notMem (fun hm => h (mem_Ioo.mp hm).2),
        indicator_of_notMem (fun hm => hi (mem_Ioi.mp hm)), smul_zero]
  rw [ThetaAux.mellin_indicator_Ioi_one] at h1
  -- the functional equation on `(1, ∞)`
  have h2 : ∫ t in Ioi (1 : ℝ), (t : ℂ) ^ (-s - 1) * psi T t⁻¹ =
      ∫ t in Ioi (1 : ℝ), ((t : ℂ) ^ (-s) * psi T t +
        T.b 0 * ((t : ℂ) ^ (-s) - (t : ℂ) ^ (-s - 1))) := by
    refine setIntegral_congr_fun measurableSet_Ioi (fun t ht => ?_)
    have ht0 : 0 < t := lt_trans zero_lt_one ht
    have htc : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht0.ne'
    have hfe := T.fe t ht0
    rw [one_div] at hfe
    have hcp : (t : ℂ) ^ (-s - 1) * t = (t : ℂ) ^ (-s) := by
      rw [Complex.cpow_sub _ _ htc, Complex.cpow_one, div_mul_cancel₀ _ htc]
    simp only [psi, hfe]
    linear_combination (theta T.b T.Q t) * hcp
  have hre1 : (-s).re < -1 := by simp only [Complex.neg_re]; linarith
  have hre2 : (-s - 1).re < -1 := by
    simp only [Complex.sub_re, Complex.neg_re, Complex.one_re]; linarith
  have hc1 := integrableOn_Ioi_cpow_of_lt hre1 zero_lt_one
  have hc2 := integrableOn_Ioi_cpow_of_lt hre2 zero_lt_one
  have hc12 : IntegrableOn (fun t : ℝ => T.b 0 * ((t : ℂ) ^ (-s) - (t : ℂ) ^ (-s - 1))) (Ioi 1) :=
    (hc1.sub hc2).const_mul _
  rw [integral_add (hint (-s)) hc12, integral_const_mul,
    integral_sub hc1 hc2, integral_Ioi_cpow_of_lt hre1 zero_lt_one,
    integral_Ioi_cpow_of_lt hre2 zero_lt_one] at h2
  have hs0 : s ≠ 0 := by intro h; rw [h, Complex.zero_re] at hs; linarith
  have hs1 : s - 1 ≠ 0 := by intro h; rw [sub_eq_zero.mp h, Complex.one_re] at hs; linarith
  -- assemble
  unfold mellin
  rw [hsplit, integral_Ioc_eq_integral_Ioo, h1, h2]
  unfold PhotonTarget.completed
  have hsum : ∫ t in Ioi (1 : ℝ), (theta T.b T.Q t - T.b 0) * ((t : ℂ) ^ (s - 1) + (t : ℂ) ^ (-s)) =
      (∫ t in Ioi (1 : ℝ), (t : ℂ) ^ (s - 1) * psi T t) +
        ∫ t in Ioi (1 : ℝ), (t : ℂ) ^ (-s) * psi T t := by
    rw [← integral_add (hint (s - 1)) (hint (-s))]
    refine setIntegral_congr_fun measurableSet_Ioi (fun t _ => ?_)
    simp only [psi]
    ring
  rw [hsum]
  have ha : -s + 1 ≠ 0 := by intro h; apply hs1; linear_combination -h
  have hb : -s - 1 + 1 ≠ 0 := by intro h; apply hs0; linear_combination -h
  have hc : (1 : ℂ) - s ≠ 0 := by intro h; apply hs1; linear_combination -h
  simp only [smul_eq_mul, Complex.ofReal_one, Complex.one_cpow]
  field_simp
  ring

/-! ### Analysis of `ψ = θ_b − b₀` for the target of `η₀` -/

lemma normNat_eq_zero_iff (p : ℤ × ℤ) : normNat p = 0 ↔ p = (0, 0) := by
  constructor
  · intro h
    have hp := normNat_cast_int p
    rw [h, Nat.cast_zero] at hp
    have h1 : p.1 = 0 := by nlinarith [sq_nonneg (2 * p.1 - p.2), sq_nonneg (2 * p.2 - p.1)]
    have h2 : p.2 = 0 := by nlinarith [sq_nonneg (2 * p.1 - p.2), sq_nonneg (2 * p.2 - p.1)]
    exact Prod.ext h1 h2
  · rintro rfl
    rfl

lemma bEta0_zero : bEta0 0 = (6 : ℂ)⁻¹ := by
  have h : normNat ⁻¹' {0} = {((0 : ℤ), (0 : ℤ))} := by
    ext p
    simp only [mem_preimage, mem_singleton_iff, normNat_eq_zero_iff]
  rw [bEta0, h, Nat.card_coe_set_eq, Set.ncard_singleton]
  simp

/-- The constant `c = 2/√3`: `θ_b(3, t) = f(ct)/6`. -/
abbrev cη : ℝ := 2 / Real.sqrt 3

lemma cη_pos : 0 < cη := by positivity

/-- OpenAI's lattice theta pair of `η₀`. -/
abbrev Pη : WeakFEPair ℂ := HeckeTheta.pair (coefficients η₀)

lemma Pη_f₀ : Pη.f₀ = 1 := pair_f₀_eq _ coefficients_eta0

lemma psi_eq {t : ℝ} (ht : 0 < t) :
    psi photonTargetEta0 t = (6 : ℂ)⁻¹ • (Pη.f (cη * t) - Pη.f₀) := by
  show theta bEta0 3 t - bEta0 0 = _
  rw [theta_bEta0_eq ht, bEta0_zero, Pη_f₀, smul_eq_mul]
  ring

lemma psi_isBigO (r : ℝ) : psi photonTargetEta0 =O[atTop] (· ^ r) := by
  have h := (ThetaProduct.rapid_rescale Pη.f Pη.f₀ Pη.hf_top cη_pos r).const_mul_left (6 : ℂ)⁻¹
  refine h.congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_gt_atTop 0] with t ht
  rw [psi_eq ht, smul_eq_mul]

lemma psi_mellinConvergent {s : ℂ} (hs : 1 < s.re) : MellinConvergent (psi photonTargetEta0) s := by
  have hM := (Pη.hasMellin (show Pη.k < s.re by rw [HeckeTheta.pair_k]; exact hs)).1
  have h2 := ((MellinConvergent.comp_mul_left (f := fun x => Pη.f x - Pη.f₀) cη_pos).2 hM).const_smul
    (6 : ℂ)⁻¹
  refine IntegrableOn.congr_fun h2 (fun t ht => ?_) measurableSet_Ioi
  simp only
  rw [psi_eq ht]

lemma psi_mellin {s : ℂ} (hs : 1 < s.re) :
    mellin (psi photonTargetEta0) s = (6 : ℂ)⁻¹ * ((cη : ℝ) : ℂ) ^ (-s) * Pη.Λ s := by
  have hM := Pη.hasMellin (show Pη.k < s.re by rw [HeckeTheta.pair_k]; exact hs)
  have h1 : mellin (psi photonTargetEta0) s =
      mellin (fun t => (6 : ℂ)⁻¹ • (fun x => Pη.f x - Pη.f₀) (cη * t)) s := by
    unfold mellin
    refine setIntegral_congr_fun measurableSet_Ioi (fun t ht => ?_)
    simp only
    rw [psi_eq ht]
  rw [h1, mellin_const_smul]
  beta_reduce
  rw [mellin_comp_mul_left (fun x => Pη.f x - Pη.f₀) s cη_pos, hM.2, smul_eq_mul, smul_eq_mul]
  ring

lemma psi_integrableOn (z : ℂ) :
    IntegrableOn (fun t : ℝ => (t : ℂ) ^ z * psi photonTargetEta0 t) (Ioi 1) := by
  set σ : ℝ := |z.re| + 2 with hσ
  have hσ1 : 1 < ((σ : ℂ)).re := by
    rw [Complex.ofReal_re, hσ]; linarith [abs_nonneg z.re]
  have hzσ : z.re ≤ σ - 1 := by rw [hσ]; linarith [le_abs_self z.re]
  have hI : IntegrableOn (fun t : ℝ => (t : ℂ) ^ ((σ : ℂ) - 1) • psi photonTargetEta0 t) (Ioi 1) :=
    (psi_mellinConvergent hσ1).mono_set (Ioi_subset_Ioi zero_le_one)
  have hcont : ContinuousOn (fun t : ℝ => (t : ℂ) ^ (z - ((σ : ℂ) - 1))) (Ioi 1) := fun t ht =>
    (Complex.continuousAt_ofReal_cpow_const t _
      (Or.inr (lt_trans zero_lt_one ht).ne')).continuousWithinAt
  have hmeas : AEStronglyMeasurable (fun t : ℝ => (t : ℂ) ^ z * psi photonTargetEta0 t)
      (volume.restrict (Ioi 1)) := by
    refine (hI.aestronglyMeasurable.mul (hcont.aestronglyMeasurable measurableSet_Ioi)).congr ?_
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht => ?_)
    have htc : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (lt_trans zero_lt_one ht).ne'
    simp only [Pi.mul_apply, smul_eq_mul]
    rw [mul_right_comm, ← Complex.cpow_add _ _ htc,
      show (σ : ℂ) - 1 + (z - ((σ : ℂ) - 1)) = z by ring]
  refine Integrable.mono' hI.norm hmeas ?_
  refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht => ?_)
  have ht0 : 0 < t := lt_trans zero_lt_one ht
  rw [norm_mul, norm_smul, Complex.norm_cpow_eq_rpow_re_of_pos ht0,
    Complex.norm_cpow_eq_rpow_re_of_pos ht0]
  have : t ^ z.re ≤ t ^ ((σ : ℂ) - 1).re := by
    apply Real.rpow_le_rpow_of_exponent_le ht.le
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.one_re]
    exact hzσ
  exact mul_le_mul_of_nonneg_right this (norm_nonneg _)

/-! ### Continuation: both sides are analytic off `{0, 1}` -/

/-- The target's completed function through the tail Mellin transform `M(s) = ∫_1^∞ ψ(t) t^{s−1} dt`. -/
lemma completed_eq_tail (s : ℂ) :
    photonTargetEta0.completed s =
      mellin (indicator (Ioi 1) (psi photonTargetEta0)) s +
        mellin (indicator (Ioi 1) (psi photonTargetEta0)) (1 - s) +
        bEta0 0 / (s - 1) - bEta0 0 / s := by
  unfold PhotonTarget.completed
  rw [ThetaAux.mellin_indicator_Ioi_one, ThetaAux.mellin_indicator_Ioi_one,
    show (1 : ℂ) - s - 1 = -s by ring, ← integral_add (psi_integrableOn (s - 1)) (psi_integrableOn (-s))]
  congr 2
  · refine setIntegral_congr_fun measurableSet_Ioi (fun t _ => ?_)
    show (theta bEta0 3 t - bEta0 0) * _ = _
    simp only [psi]
    show _ = _ * (theta bEta0 3 t - bEta0 0) + _ * (theta bEta0 3 t - bEta0 0)
    ring

lemma tail_differentiableAt (s : ℂ) :
    DifferentiableAt ℂ (mellin (indicator (Ioi 1) (psi photonTargetEta0))) s := by
  apply mellin_differentiableAt_of_isBigO_rpow (a := s.re + 1) (b := s.re - 1)
  · have h : IntegrableOn (psi photonTargetEta0) (Ioi 1) := by
      simpa using psi_integrableOn 0
    exact ((integrable_indicator_iff measurableSet_Ioi).mpr h).integrableOn.locallyIntegrableOn
  · refine (psi_isBigO (-(s.re + 1))).congr' ?_ EventuallyEq.rfl
    filter_upwards [eventually_gt_atTop 1] with t ht
    exact (indicator_of_mem (mem_Ioi.mpr ht) _).symm
  · linarith
  · refine Asymptotics.IsBigO.of_bound 0 ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    rw [indicator_of_notMem (by simpa using ht.2.le)]
    simp
  · linarith

lemma completed_differentiableAt {s : ℂ} (h0 : s ≠ 0) (h1 : s ≠ 1) :
    DifferentiableAt ℂ photonTargetEta0.completed s := by
  have hfun : photonTargetEta0.completed = fun s =>
      mellin (indicator (Ioi 1) (psi photonTargetEta0)) s +
        mellin (indicator (Ioi 1) (psi photonTargetEta0)) (1 - s) +
        bEta0 0 / (s - 1) - bEta0 0 / s := funext completed_eq_tail
  rw [hfun]
  have hs1 : s - 1 ≠ 0 := sub_ne_zero.mpr h1
  have hA := tail_differentiableAt s
  have hB : DifferentiableAt ℂ (fun s => mellin (indicator (Ioi 1) (psi photonTargetEta0)) (1 - s)) s :=
    (tail_differentiableAt (1 - s)).comp s ((differentiableAt_const _).sub differentiableAt_id)
  have hC : DifferentiableAt ℂ (fun s : ℂ => bEta0 0 / (s - 1)) s :=
    (differentiableAt_const _).div (differentiableAt_id.sub (differentiableAt_const _)) hs1
  have hD : DifferentiableAt ℂ (fun s : ℂ => bEta0 0 / s) s :=
    (differentiableAt_const _).div differentiableAt_id h0
  exact ((hA.add hB).add hC).sub hD

/-- OpenAI's side, rescaled: `s ↦ (1/6)(2/√3)^{−s} Λ_{η₀}(s)`. -/
lemma rhs_differentiableAt {s : ℂ} (h0 : s ≠ 0) (h1 : s ≠ 1) :
    DifferentiableAt ℂ (fun s => (6 : ℂ)⁻¹ * ((cη : ℝ) : ℂ) ^ (-s) * Pη.Λ s) s := by
  have hc : ((cη : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr cη_pos.ne'
  have hΛ : DifferentiableAt ℂ Pη.Λ s :=
    Pη.differentiableAt_Λ (Or.inl h0) (Or.inl (by rw [HeckeTheta.pair_k, Complex.ofReal_one]; exact h1))
  exact ((differentiableAt_const _).mul
    ((differentiableAt_id.neg).const_cpow (Or.inl hc))).mul hΛ

/-- **The completed functions agree:** `Λ_b(s) = (1/6)(2/√3)^{−s} Λ_{η₀}(s)` for `s ≠ 0, 1`. -/
theorem completed_eq {s : ℂ} (h0 : s ≠ 0) (h1 : s ≠ 1) :
    photonTargetEta0.completed s = (6 : ℂ)⁻¹ * ((cη : ℝ) : ℂ) ^ (-s) * Pη.Λ s := by
  let U : Set ℂ := {0, 1}ᶜ
  have hU : IsOpen U := (Set.toFinite ({0, 1} : Set ℂ)).isClosed.isOpen_compl
  have hpc : IsPreconnected U :=
    ((Set.toFinite ({0, 1} : Set ℂ)).countable.isConnected_compl_of_one_lt_rank
      (Complex.rank_real_complex ▸ Nat.one_lt_ofNat)).isPreconnected
  have hmem : s ∈ U := by simp [U, h0, h1]
  have htwo : (2 : ℂ) ∈ U := by norm_num [U]
  apply AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (𝕜 := ℂ)
    (f := photonTargetEta0.completed)
    (g := fun s => (6 : ℂ)⁻¹ * ((cη : ℝ) : ℂ) ^ (-s) * Pη.Λ s) _ _ hpc htwo _ hmem
  · apply DifferentiableOn.analyticOnNhd _ hU
    intro z hz
    have hz' : z ≠ 0 ∧ z ≠ 1 := by simpa [U] using hz
    exact (completed_differentiableAt hz'.1 hz'.2).differentiableWithinAt
  · apply DifferentiableOn.analyticOnNhd _ hU
    intro z hz
    have hz' : z ≠ 0 ∧ z ≠ 1 := by simpa [U] using hz
    exact (rhs_differentiableAt hz'.1 hz'.2).differentiableWithinAt
  · filter_upwards [(Complex.isOpen_re_gt 1).mem_nhds
      (by norm_num : (1 : ℝ) < (2 : ℂ).re)] with z hz
    rw [completed_eq_mellin photonTargetEta0 hz (psi_mellinConvergent hz) psi_integrableOn,
      psi_mellin hz]

/-- **The photon target of `η₀` has OpenAI's L-function:** `L_b(s) = L(η₀, s)` for `s ≠ 0, 1`. -/
theorem photonTarget_eta0_L {s : ℂ} (h0 : s ≠ 0) (h1 : s ≠ 1) :
    photonTargetEta0.L s = LFunction η₀ s := by
  unfold PhotonTarget.L
  rw [completed_eq h0 h1]
  have hQ : photonTargetEta0.Q = 3 := rfl
  rw [hQ, show ((cη : ℝ) : ℂ) = ((2 / Real.sqrt 3 : ℝ) : ℂ) from rfl,
    cpow_two_div_sqrt (by norm_num : (0 : ℝ) < 3) s]
  simp only [LFunction, continuedLattice, HeckeTheta.latticeL, HeckeTheta.completed]
  have hX : (((scale 3 : ℝ) : ℂ)) ^ s ≠ 0 := by
    intro h
    rw [Complex.cpow_eq_zero_iff] at h
    exact (Complex.ofReal_ne_zero.mpr (scale_pos (by norm_num : (0 : ℝ) < 3)).ne') h.1
  by_cases hG : Complex.Gamma s = 0
  · simp [hG]
  · field_simp

end Bridge.PhotonEta0

end

end OAI
