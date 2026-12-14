import Vendor.Whole.Dec13.BoostRotation.BoostRotation
import Vendor.Whole.Dec13.ClassGaugeBridge.ClassGaugeBridge
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# The Hecke angle law is an SU(2) class law with one adjoint letter

Tom, 2026-12-14: "Put it all in".

On the `(q + 1)`-regular tree a Hecke eigenvalue is `λ = 2√q cos θ` (`RH.BoostRotation.angle_of_ramanujan`). The law of
the angle `θ ∈ [0, π]` (Kesten–McKay; Serre's `p`-adic Plancherel measure, `q = p`) is, with `r = 1/q`,

  `μ_q(θ) = (2/π) sin²θ · (1 + r)/(1 − 2r cos 2θ + r²)`.

* **One adjoint letter** (`law_eq_haar_div_detAdj`, `detAdj_eq_prod`, `letter_eq_prod`): `μ_q` is Haar's class density
  `(2/π) sin²θ` divided by `det_adj(1 − rV) = (1 − r)(1 − re^{2iθ})(1 − re^{−2iθ})`, times `1 − r²`: the integrand of an
  `SU(2)` matrix model with one bosonic adjoint letter of fugacity `r`, whose partition function is `1/(1 − r²)`
  (`oneLetter_partition`).
* **In the boost's variables** (`plancherel_eq_cosh`): `μ_q(θ) = (2/π)(q + 1) sin²θ / (4(cosh²η − cos²θ))`, `η = ½ log q`
  the rapidity of `RH.BoostRotation`; its denominator is `(q + 1)² − 4q cos²θ` over `4q` (`sq_mul_letter_inv`). In the
  eigenvalue variable `x = λ/√q = 2 cos θ` it is `(q + 1)√(4 − x²)/(2π((q + 1)²/q − x²))` (`plancherel_eq_kestenMcKay`),
  at `q = 2` Hartnoll–Yang's `3√(4 − x²)/(2π(9/2 − x²))` (`plancherel_two_eq_hartnollYang`).
* **A probability law** (`integral_law`, `plancherel_mass`), by the antiderivative
  `(θ + arctan(r sin 2θ/(1 − r cos 2θ)))/(1 − r²)` of `1/(1 − 2r cos 2θ + r²)` (`integral_inv_letter`).
* **Its spin-`k/2` moments** (`moment_eq`, `plancherel_moment_pow`, `plancherel_moment`): `∫ χ_k dμ_q = r^{k/2} = e^{−kη}`
  for even `k`, `0` for odd `k`. Odd: `θ ↦ π − θ` fixes `μ_q` and sends `χ_k` to `(−1)^k χ_k`. Even: Weyl's orthogonality
  (`integral_su2Char_haar`, from `RH.ClassGaugeBridge.decayRatio_zero`), the shift `2 cos 2θ χ_{k+2} = χ_{k+4} + χ_k`,
  and the total mass give `r M_{k+4} = (1 + r²) M_{k+2} − r M_k` from `M₀ = 1`, `M₂ = r`.
* **The decay at spin `k/2` is exactly the rapidity** (`plancherel_decay`): `⟨χ_k⟩/(k + 1) = e^{−kη}/(k + 1)` for even
  `k`; the average Hecke eigenvalue at `p^k` is `1` for even `k` and `0` for odd `k` (`average_heckePow`); the average
  of `cos nθ` is `0` for odd `n` and `−(q − 1)/(2q^{n/2})` for even `n ≥ 2` (`plancherel_cos_odd`, `plancherel_cos_even`).
* **Against the one-link Wilson law** (`RH.ClassGaugeBridge`): at spin ½ the Wilson ratio at `β*(q)` is the Hecke edge
  ratio `(k + 1)/B_k(η)` (`wilson_one_eq_edge`, `edge_ratio`); the Plancherel law is no Wilson law at any coupling
  (`plancherel_ne_wilson`). Beyond spin ½ the Wilson ratio at `β*(q)` and the Hecke edge are compared numerically only
  (they differ at every `k ≥ 2`; receipt `2026-12-14_hecke_angle_law`).

That the Satake angles of `T_p` on `S_k(Γ₀(N))` are equidistributed in `μ_p` as the level grows is Serre's theorem
(1997); it is cited, not proved here. Mathlib only, rh-lean's pin.

Sources: `new-physics/thesis_final` Chapter 5 §5.5.5 item (xxvi) (`05_brandt_hamiltonian/chapter.md`, lines 4570–4606:
the measure as Haar over one adjoint letter, the partition function `1/(1 − x²)`, the moments `u_odd = 0`,
`u_{2k} = −(p − 1)/2p^k`), Chapter 4 lines 1474–1500 (Hartnoll–Yang's eq. (88)), and its
`lean/Framework/Substrate/HagedornGibbsBias.lean` (`plancherel_is_haar_times_adjoint_letter`, a `ring` identity, restated
here). There the measure is stated; here its density forms, mass and moments are proved.
-/

set_option autoImplicit false

namespace RH.HeckeAngleLaw

open Real RH.BoostRotation RH.ClassGaugeBridge intervalIntegral

/-! ## The law -/

/-- Haar's class density of `SU(2)` on the angle `θ ∈ [0, π]`: `(2/π) sin²θ`. -/
noncomputable def haar (θ : ℝ) : ℝ := 2 / π * sin θ ^ 2

/-- One adjoint letter of fugacity `r` at the class angle `θ`: `1 − 2r cos 2θ + r² = |1 − r e^{2iθ}|²`. -/
noncomputable def letter (r θ : ℝ) : ℝ := 1 - 2 * r * cos (2 * θ) + r ^ 2

/-- `det(1 − r Ad V)` for `V ∈ SU(2)` of angle `θ` (adjoint weights `1, e^{±2iθ}`): `(1 − r)(1 − 2r cos 2θ + r²)`. -/
noncomputable def detAdj (r θ : ℝ) : ℝ := (1 - r) * letter r θ

/-- **The class law with one adjoint letter of fugacity `r`**: `(2/π) sin²θ (1 + r)/(1 − 2r cos 2θ + r²)`. -/
noncomputable def law (r θ : ℝ) : ℝ := haar θ * (1 + r) / letter r θ

/-- **The Hecke angle law of the `(q + 1)`-regular tree** (Kesten–McKay; Serre's `p`-adic Plancherel measure): the
one-letter law at fugacity `1/q`. -/
noncomputable def plancherel (q θ : ℝ) : ℝ := law q⁻¹ θ

/-- The spin-`k/2` moment of the one-letter law, `∫₀^π χ_k(θ) law r θ dθ`. -/
noncomputable def moment (r : ℝ) (k : ℕ) : ℝ := ∫ θ in (0 : ℝ)..π, su2Char k θ * law r θ

/-- **The Hecke angle law, written out**: `μ_q(θ) = (2/π) sin²θ (1 + 1/q)/(1 − (2/q) cos 2θ + 1/q²)`. -/
theorem plancherel_apply (q θ : ℝ) :
    plancherel q θ = 2 / π * sin θ ^ 2 * (1 + q⁻¹) / (1 - 2 * q⁻¹ * cos (2 * θ) + q⁻¹ ^ 2) := rfl

theorem letter_eq (r θ : ℝ) : letter r θ = (1 - r) ^ 2 + 4 * r * sin θ ^ 2 := by
  unfold letter; rw [cos_two_mul, cos_sq']; ring

theorem mul_cos_le_abs (r x : ℝ) : r * cos x ≤ |r| :=
  calc r * cos x ≤ |r * cos x| := le_abs_self _
    _ = |r| * |cos x| := abs_mul _ _
    _ ≤ |r| * 1 := mul_le_mul_of_nonneg_left (abs_cos_le_one _) (abs_nonneg _)
    _ = |r| := mul_one _

/-- For `|r| < 1` the letter is positive: `1 − 2r cos 2θ + r² ≥ (1 − |r|)² > 0`. -/
theorem letter_pos {r : ℝ} (hr : |r| < 1) (θ : ℝ) : 0 < letter r θ := by
  unfold letter
  have h1 := mul_cos_le_abs r (2 * θ)
  have h2 : r ^ 2 = |r| ^ 2 := (sq_abs r).symm
  have h3 : 0 < (1 - |r|) * (1 - |r|) := mul_pos (by linarith) (by linarith)
  nlinarith

@[fun_prop] theorem continuous_letter (r : ℝ) : Continuous (letter r) := by unfold letter; fun_prop

@[fun_prop] theorem continuous_haar : Continuous haar := by unfold haar; fun_prop

theorem continuous_law {r : ℝ} (hr : |r| < 1) : Continuous (law r) := by
  have h : Continuous fun θ => haar θ * (1 + r) := by fun_prop
  exact h.div (continuous_letter r) (fun θ => (letter_pos hr θ).ne')

/-- **The letter is one adjoint pair**: `(1 − r e^{2iθ})(1 − r e^{−2iθ}) = 1 − 2r cos 2θ + r²`. -/
theorem letter_eq_prod (r θ : ℝ) :
    (1 - (r : ℂ) * Complex.exp (2 * (θ : ℂ) * Complex.I)) *
        (1 - (r : ℂ) * Complex.exp (-(2 * (θ : ℂ)) * Complex.I)) = (letter r θ : ℂ) := by
  have h1 : Complex.exp (2 * (θ : ℂ) * Complex.I) * Complex.exp (-(2 * (θ : ℂ)) * Complex.I) = 1 := by
    rw [← Complex.exp_add]; ring_nf; exact Complex.exp_zero
  have h2 : Complex.exp (2 * (θ : ℂ) * Complex.I) + Complex.exp (-(2 * (θ : ℂ)) * Complex.I) =
      2 * Complex.cos (2 * (θ : ℂ)) := (Complex.two_cos _).symm
  unfold letter
  push_cast
  linear_combination (r : ℂ) ^ 2 * h1 - (r : ℂ) * h2

/-- **The adjoint determinant**: `(1 − r)(1 − r e^{2iθ})(1 − r e^{−2iθ}) = det_adj(1 − rV)`, the characteristic
polynomial of `Ad V` (weights `1, e^{±2iθ}`) at `1/r`, scaled. -/
theorem detAdj_eq_prod (r θ : ℝ) :
    (1 - (r : ℂ)) * (1 - (r : ℂ) * Complex.exp (2 * (θ : ℂ) * Complex.I)) *
        (1 - (r : ℂ) * Complex.exp (-(2 * (θ : ℂ)) * Complex.I)) = (detAdj r θ : ℂ) := by
  rw [mul_assoc, letter_eq_prod]; unfold detAdj; push_cast; ring

/-- **The law is Haar over one adjoint letter**: `law r = (1 − r²) · Haar / det_adj(1 − rV)` (`r ≠ 1`). -/
theorem law_eq_haar_div_detAdj {r : ℝ} (hr : r ≠ 1) (θ : ℝ) :
    law r θ = (1 - r ^ 2) * haar θ / detAdj r θ := by
  unfold law detAdj
  have h : (1 - r) ≠ 0 := sub_ne_zero.2 (Ne.symm hr)
  rw [show (1 - r ^ 2) * haar θ = (1 - r) * (haar θ * (1 + r)) by ring, mul_div_mul_left _ _ h]

/-- **The Kesten–McKay denominator is one adjoint letter**: `p² − 2p(2c² − 1) + 1 = (p + 1)² − 4pc²`, `c = cos θ`; the
left side is `p²|1 − e^{2iθ}/p|²`. -/
theorem plancherel_is_haar_times_adjoint_letter (p c : ℝ) :
    p ^ 2 - 2 * p * (2 * c ^ 2 - 1) + 1 = (p + 1) ^ 2 - 4 * p * c ^ 2 := by ring

/-- At fugacity `1/q`: `q² (1 − (2/q) cos 2θ + 1/q²) = (q + 1)² − 4q cos²θ`. -/
theorem sq_mul_letter_inv {q : ℝ} (hq : q ≠ 0) (θ : ℝ) :
    q ^ 2 * letter q⁻¹ θ = (q + 1) ^ 2 - 4 * q * cos θ ^ 2 := by
  unfold letter; rw [cos_two_mul]; field_simp; ring

/-- **The Hecke angle law is one adjoint letter at fugacity `1/q`**:
`μ_q = (1 − q⁻²) · Haar / det_adj(1 − V/q)`. -/
theorem plancherel_eq_haar_div_detAdj {q : ℝ} (hq : q ≠ 1) (θ : ℝ) :
    plancherel q θ = (1 - q⁻¹ ^ 2) * haar θ / detAdj q⁻¹ θ :=
  law_eq_haar_div_detAdj (fun h => hq (by rw [← inv_inv q, h, inv_one])) θ

/-- **The Hecke angle law in the boost's variables**: `μ_q(θ) = (2/π)(q + 1) sin²θ / (4(cosh²η − cos²θ))`,
`η = ½ log q` (`RH.BoostRotation.rapidity`). -/
theorem plancherel_eq_cosh {q : ℝ} (hq : 1 < q) (θ : ℝ) :
    plancherel q θ = 2 / π * (q + 1) * sin θ ^ 2 / (4 * (cosh (rapidity q) ^ 2 - cos θ ^ 2)) := by
  have hq0 : 0 < q := by linarith
  have hss : √q ^ 2 = q := sq_sqrt hq0.le
  have hs : 0 < √q := sqrt_pos.2 hq0
  have hc : cosh (rapidity q) ^ 2 = (q + 1) ^ 2 / (4 * q) := by
    rw [cosh_rapidity hq0, div_pow, mul_pow, hss]; ring
  have hD : 4 * (cosh (rapidity q) ^ 2 - cos θ ^ 2) = q * letter q⁻¹ θ := by
    have hK := sq_mul_letter_inv hq0.ne' θ
    rw [hc]
    have : q * letter q⁻¹ θ = (q ^ 2 * letter q⁻¹ θ) / q := by field_simp
    rw [this, hK]
    field_simp
  have hL : 0 < letter q⁻¹ θ :=
    letter_pos (by rw [abs_inv, abs_of_pos hq0]; exact inv_lt_one_of_one_lt₀ hq) θ
  unfold plancherel law haar
  rw [hD]
  field_simp

/-! ## The mass -/

/-- **The integral of one letter**: for `|r| < 1`, `∫₀^π dθ/(1 − 2r cos 2θ + r²) = π/(1 − r²)`, by the antiderivative
`(θ + arctan(r sin 2θ/(1 − r cos 2θ)))/(1 − r²)`. -/
theorem integral_inv_letter {r : ℝ} (hr : |r| < 1) :
    ∫ θ in (0 : ℝ)..π, 1 / letter r θ = π / (1 - r ^ 2) := by
  have hr2 : 0 < 1 - r ^ 2 := by
    have : |r| ^ 2 < 1 := by nlinarith [abs_nonneg r]
    rw [sq_abs] at this; linarith
  have hden : ∀ θ : ℝ, 0 < 1 - r * cos (2 * θ) := fun θ => by
    have := mul_cos_le_abs r (2 * θ); linarith
  have hderiv : ∀ θ : ℝ, HasDerivAt
      (fun θ => (θ + arctan (r * sin (2 * θ) / (1 - r * cos (2 * θ)))) / (1 - r ^ 2))
      (1 / letter r θ) θ := by
    intro θ
    have h2 : HasDerivAt (fun θ : ℝ => 2 * θ) 2 θ := by
      simpa using (hasDerivAt_id' (x := θ)).const_mul (2 : ℝ)
    have hs : HasDerivAt (fun θ => r * sin (2 * θ)) (r * (cos (2 * θ) * 2)) θ := h2.sin.const_mul r
    have hc : HasDerivAt (fun θ => 1 - r * cos (2 * θ)) (-(r * (-sin (2 * θ) * 2))) θ :=
      (h2.cos.const_mul r).const_sub 1
    refine (((hasDerivAt_id' (x := θ)).add (hs.div hc (hden θ).ne').arctan).div_const (1 - r ^ 2)).congr_deriv ?_
    have hd := (hden θ).ne'
    have hL := (letter_pos hr θ).ne'
    have hsc := sin_sq_add_cos_sq (2 * θ)
    have e1 : 1 + (r * sin (2 * θ) / (1 - r * cos (2 * θ))) ^ 2 = letter r θ / (1 - r * cos (2 * θ)) ^ 2 := by
      unfold letter; field_simp; linear_combination r ^ 2 * hsc
    simp only [Pi.div_apply]
    rw [e1]
    unfold letter at hL ⊢
    field_simp
    linear_combination (-2 * r ^ 2) * hsc
  have hcont : Continuous fun θ => 1 / letter r θ :=
    continuous_const.div (continuous_letter r) (fun θ => (letter_pos hr θ).ne')
  rw [integral_eq_sub_of_hasDerivAt (fun θ _ => hderiv θ) (hcont.intervalIntegrable _ _)]
  simp

theorem law_zero : law 0 = haar := by
  funext θ; simp [law, letter]

/-- **Weyl's orthogonality for `SU(2)`**: `∫₀^π χ_k (2/π) sin²θ dθ = δ_{k0}`. -/
theorem integral_su2Char_haar (k : ℕ) :
    ∫ θ in (0 : ℝ)..π, su2Char k θ * haar θ = if k = 0 then 1 else 0 := by
  have hcm : ∫ θ in (0 : ℝ)..π, su2Char k θ * haar θ = 2 / π * classMoment k 0 := by
    unfold classMoment classWeight haar
    rw [← integral_const_mul]
    congr 1; ext θ; simp; ring
  rw [hcm]
  split_ifs with hk
  · subst hk
    have : classMoment 0 0 = classZ 0 := by
      unfold classMoment classZ; simp [su2Char_zero]
    rw [this, classZ_zero]
    field_simp
  · have h := decayRatio_zero (k := k) (by omega)
    unfold decayRatio at h
    rw [classZ_zero] at h
    have hne : ((k : ℝ) + 1) * (π / 2) ≠ 0 := by positivity
    rcases div_eq_zero_iff.1 h with h | h
    · rw [h, mul_zero]
    · exact absurd h hne

/-- **The one-letter law is a probability law**: `∫₀^π law r = 1` for `|r| < 1`. -/
theorem integral_law {r : ℝ} (hr : |r| < 1) : ∫ θ in (0 : ℝ)..π, law r θ = 1 := by
  rcases eq_or_ne r 0 with rfl | hr0
  · rw [law_zero]
    simpa [su2Char_zero] using integral_su2Char_haar 0
  · have hpt : ∀ θ, law r θ =
        (1 + r) / (2 * π * r) - (1 + r) * (1 - r) ^ 2 / (2 * π * r) * (1 / letter r θ) := by
      intro θ
      have hL := (letter_pos hr θ).ne'
      have he := letter_eq r θ
      unfold law haar
      field_simp
      rw [he]
      ring
    have hcont : Continuous fun θ => 1 / letter r θ :=
      continuous_const.div (continuous_letter r) (fun θ => (letter_pos hr θ).ne')
    have hr2 : 1 - r ^ 2 ≠ 0 := by
      have : |r| ^ 2 < 1 := by nlinarith [abs_nonneg r]
      rw [sq_abs] at this; linarith
    rw [integral_congr (fun θ _ => hpt θ), integral_sub intervalIntegrable_const
      ((hcont.intervalIntegrable _ _).const_mul _), integral_const, integral_const_mul,
      integral_inv_letter hr]
    have hπ := pi_pos.ne'
    simp only [sub_zero, smul_eq_mul]
    field_simp
    ring

/-- **The one-letter partition function** `∫ dU / det_adj(1 − rU) = 1/(1 − r²)`: one invariant, `tr Φ²`. -/
theorem oneLetter_partition {r : ℝ} (hr : |r| < 1) :
    ∫ θ in (0 : ℝ)..π, haar θ / detAdj r θ = 1 / (1 - r ^ 2) := by
  have hr1 : r ≠ 1 := by intro h; rw [h, abs_one] at hr; exact lt_irrefl _ hr
  have hr2 : 1 - r ^ 2 ≠ 0 := by
    have : |r| ^ 2 < 1 := by nlinarith [abs_nonneg r]
    rw [sq_abs] at this; linarith
  have h := integral_law hr
  rw [integral_congr (fun θ _ => law_eq_haar_div_detAdj hr1 θ)] at h
  have e : (fun θ => (1 - r ^ 2) * haar θ / detAdj r θ) = fun θ => (1 - r ^ 2) * (haar θ / detAdj r θ) := by
    funext θ; ring
  rw [e, integral_const_mul] at h
  field_simp
  linarith

/-! ## Symmetry: the odd moments -/

/-- `θ ↦ π − θ` sends the spin-`k/2` character to `(−1)^k` times itself. -/
theorem su2Char_pi_sub (k : ℕ) (θ : ℝ) : su2Char k (π - θ) = (-1) ^ k * su2Char k θ := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    match k, ih with
    | 0, _ => simp [su2Char_zero]
    | 1, _ => simp [su2Char_one, cos_pi_sub]
    | k + 2, ih =>
      rw [su2Char_succ_succ k (π - θ), su2Char_succ_succ k θ, ih (k + 1) (by omega), ih k (by omega), cos_pi_sub]
      ring

/-- `θ ↦ π − θ` fixes the one-letter law. -/
theorem law_pi_sub (r θ : ℝ) : law r (π - θ) = law r θ := by
  have hc : cos (2 * (π - θ)) = cos (2 * θ) := by
    rw [cos_two_mul, cos_pi_sub, neg_sq, ← cos_two_mul]
  unfold law haar letter
  rw [sin_pi_sub, hc]

/-- A function odd under `θ ↦ π − θ` has zero average against the law. -/
theorem integral_mul_law_eq_zero {f : ℝ → ℝ} (hf : ∀ θ, f (π - θ) = -f θ) (r : ℝ) :
    ∫ θ in (0 : ℝ)..π, f θ * law r θ = 0 := by
  have e := intervalIntegral.integral_comp_sub_left (fun θ => f θ * law r θ) (a := 0) (b := π) π
  simp only [sub_self, sub_zero, hf, law_pi_sub, neg_mul, intervalIntegral.integral_neg] at e
  linarith

/-- **The odd moments vanish**: `∫ χ_{2m+1} law r = 0`. -/
theorem moment_odd (r : ℝ) (m : ℕ) : moment r (2 * m + 1) = 0 := by
  unfold moment
  apply integral_mul_law_eq_zero _ r
  intro θ
  rw [su2Char_pi_sub, pow_succ, pow_mul]
  simp

/-! ## The shift and the recursion: the even moments -/

/-- **The shift by one adjoint weight**: `2 cos 2θ χ_{k+2} = χ_{k+4} + χ_k`. -/
theorem su2Char_shift (k : ℕ) (θ : ℝ) :
    2 * cos (2 * θ) * su2Char (k + 2) θ = su2Char (k + 4) θ + su2Char k θ := by
  have h4 : su2Char (k + 4) θ = 2 * cos θ * su2Char (k + 3) θ - su2Char (k + 2) θ := su2Char_succ_succ (k + 2) θ
  have h3 : su2Char (k + 3) θ = 2 * cos θ * su2Char (k + 2) θ - su2Char (k + 1) θ := su2Char_succ_succ (k + 1) θ
  have h2 : su2Char (k + 2) θ = 2 * cos θ * su2Char (k + 1) θ - su2Char k θ := su2Char_succ_succ k θ
  rw [cos_two_mul]
  linear_combination (-1 : ℝ) * h4 + (-2 * cos θ) * h3 + (-1 : ℝ) * h2

/-- The shift at the bottom, `χ_{−2} = −χ₀`: `2 cos 2θ χ₀ = χ₂ − χ₀`. -/
theorem su2Char_shift_zero (θ : ℝ) : 2 * cos (2 * θ) * su2Char 0 θ = su2Char 2 θ - su2Char 0 θ := by
  have h2 : su2Char 2 θ = 2 * cos θ * su2Char 1 θ - su2Char 0 θ := su2Char_succ_succ 0 θ
  rw [h2, su2Char_one, su2Char_zero, cos_two_mul]; ring

/-- **Multiplying by the letter returns Haar**: `∫ ((1 + r²) − 2r cos 2θ) χ_k law r = (1 + r) δ_{k0}`. -/
theorem moment_letter {r : ℝ} (hr : |r| < 1) (k : ℕ) :
    (1 + r ^ 2) * moment r k - r * ∫ θ in (0 : ℝ)..π, 2 * cos (2 * θ) * su2Char k θ * law r θ =
      (1 + r) * (if k = 0 then 1 else 0) := by
  have hc := continuous_law hr
  unfold moment
  rw [← integral_su2Char_haar k, ← integral_const_mul, ← integral_const_mul, ← integral_const_mul, ← integral_sub
    ((Continuous.intervalIntegrable (by fun_prop) _ _)) ((Continuous.intervalIntegrable (by fun_prop) _ _))]
  apply integral_congr
  intro θ _
  have hl : law r θ * letter r θ = haar θ * (1 + r) := by
    unfold law; exact div_mul_cancel₀ _ (letter_pos hr θ).ne'
  unfold letter at hl
  simp only
  linear_combination (su2Char k θ) * hl

/-- **The recursion of the even moments**: `r M_{k+4} = (1 + r²) M_{k+2} − r M_k`. -/
theorem moment_rec {r : ℝ} (hr : |r| < 1) (k : ℕ) :
    r * moment r (k + 4) = (1 + r ^ 2) * moment r (k + 2) - r * moment r k := by
  have h := moment_letter hr (k + 2)
  have hc := continuous_law hr
  have e : ∫ θ in (0 : ℝ)..π, 2 * cos (2 * θ) * su2Char (k + 2) θ * law r θ = moment r (k + 4) + moment r k := by
    unfold moment
    rw [← integral_add ((Continuous.intervalIntegrable (by fun_prop) _ _))
      ((Continuous.intervalIntegrable (by fun_prop) _ _))]
    apply integral_congr
    intro θ _
    simp only
    rw [su2Char_shift]; ring
  rw [e] at h
  simp only [Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false, if_false, mul_zero] at h
  linarith

/-- The bottom of the recursion: `r M₂ = (1 + r + r²) M₀ − (1 + r)`. -/
theorem moment_rec_zero {r : ℝ} (hr : |r| < 1) :
    r * moment r 2 = (1 + r + r ^ 2) * moment r 0 - (1 + r) := by
  have h := moment_letter hr 0
  have hc := continuous_law hr
  have e : ∫ θ in (0 : ℝ)..π, 2 * cos (2 * θ) * su2Char 0 θ * law r θ = moment r 2 - moment r 0 := by
    unfold moment
    rw [← integral_sub ((Continuous.intervalIntegrable (by fun_prop) _ _))
      ((Continuous.intervalIntegrable (by fun_prop) _ _))]
    apply integral_congr
    intro θ _
    simp only
    rw [su2Char_shift_zero]; ring
  rw [e] at h
  simp only [if_true, mul_one] at h
  linarith

theorem moment_zero {r : ℝ} (hr : |r| < 1) : moment r 0 = 1 := by
  unfold moment; simpa [su2Char_zero] using integral_law hr

/-- **The even moments**: `∫ χ_{2m} law r = r^m` for `|r| < 1`. -/
theorem moment_even {r : ℝ} (hr : |r| < 1) (m : ℕ) : moment r (2 * m) = r ^ m := by
  rcases eq_or_ne r 0 with rfl | hr0
  · unfold moment
    rw [law_zero, integral_su2Char_haar]
    rcases m with _ | m <;> simp
  · induction m using Nat.strong_induction_on with
    | _ m ih =>
      match m, ih with
      | 0, _ => simpa using moment_zero hr
      | 1, _ =>
        have h := moment_rec_zero hr
        rw [moment_zero hr] at h
        apply mul_left_cancel₀ hr0
        simp only [mul_one, pow_one]
        linarith
      | m + 2, ih =>
        have h := moment_rec hr (2 * m)
        rw [show 2 * m + 2 = 2 * (m + 1) by ring, ih (m + 1) (by omega), ih m (by omega)] at h
        rw [show 2 * (m + 2) = 2 * m + 4 by ring]
        apply mul_left_cancel₀ hr0
        rw [h]; ring

/-- **The moment theorem**: for `|r| < 1`, `∫₀^π χ_k law r = r^{k/2}` for even `k` and `0` for odd `k`. -/
theorem moment_eq {r : ℝ} (hr : |r| < 1) (k : ℕ) : moment r k = if Even k then r ^ (k / 2) else 0 := by
  rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
  · rw [if_pos (even_two_mul m), moment_even hr, Nat.mul_div_cancel_left m (by norm_num)]
  · rw [if_neg (Nat.not_even_two_mul_add_one m), moment_odd]

/-! ## The Hecke angle law: the decay is the rapidity -/

theorem abs_inv_lt_one {q : ℝ} (hq : 1 < q) : |q⁻¹| < 1 := by
  rw [abs_inv, abs_of_pos (by linarith)]; exact inv_lt_one_of_one_lt₀ hq

/-- **The Hecke angle law has mass one.** -/
theorem plancherel_mass {q : ℝ} (hq : 1 < q) : ∫ θ in (0 : ℝ)..π, plancherel q θ = 1 :=
  integral_law (abs_inv_lt_one hq)

/-- **Kesten–McKay in the eigenvalue variable**: with `x = λ/√q = 2 cos θ`, `θ ∈ [0, π]`,
`μ_q(θ) = 2 sin θ · (q + 1)√(4 − x²)/(2π((q + 1)²/q − x²))`, the density in `x` times `|dx/dθ|`. -/
theorem plancherel_eq_kestenMcKay {q : ℝ} (hq : 1 < q) {θ : ℝ} (h0 : 0 ≤ θ) (hπ : θ ≤ π) :
    plancherel q θ =
      2 * sin θ * ((q + 1) * √(4 - (2 * cos θ) ^ 2) / (2 * π * ((q + 1) ^ 2 / q - (2 * cos θ) ^ 2))) := by
  have hq0 : 0 < q := by linarith
  have hs : 0 ≤ sin θ := sin_nonneg_of_nonneg_of_le_pi h0 hπ
  have hsq : √(4 - (2 * cos θ) ^ 2) = 2 * sin θ := by
    rw [show 4 - (2 * cos θ) ^ 2 = (2 * sin θ) ^ 2 by linear_combination (-4 : ℝ) * sin_sq_add_cos_sq θ]
    exact sqrt_sq (by positivity)
  have hL : 0 < letter q⁻¹ θ := letter_pos (abs_inv_lt_one hq) θ
  have hK := sq_mul_letter_inv hq0.ne' θ
  have hD : (q + 1) ^ 2 / q - (2 * cos θ) ^ 2 = q * letter q⁻¹ θ := by
    rw [show q * letter q⁻¹ θ = (q ^ 2 * letter q⁻¹ θ) / q by field_simp, hK]; field_simp; ring
  rw [hsq, hD]
  unfold plancherel law haar
  field_simp

/-- **Hartnoll–Yang's eq. (88)**: at `q = 2`, `μ₂(x) = 3√(4 − x²)/(2π(9/2 − x²))` on `|x| ≤ 2`, `x = 2 cos θ`. -/
theorem plancherel_two_eq_hartnollYang {θ : ℝ} (h0 : 0 ≤ θ) (hπ : θ ≤ π) :
    plancherel 2 θ = 2 * sin θ * (3 * √(4 - (2 * cos θ) ^ 2) / (2 * π * (9 / 2 - (2 * cos θ) ^ 2))) := by
  rw [plancherel_eq_kestenMcKay (by norm_num) h0 hπ]; norm_num

/-- `q^{−m} = e^{−2mη}`, `η = ½ log q`. -/
theorem inv_pow_eq_exp {q : ℝ} (hq : 0 < q) (m : ℕ) :
    q⁻¹ ^ m = exp (-(((2 * m : ℕ) : ℝ) * rapidity q)) := by
  unfold rapidity
  rw [show -(((2 * m : ℕ) : ℝ) * (Real.log q / 2)) = (m : ℝ) * (-Real.log q) by push_cast; ring, exp_nat_mul,
    exp_neg, exp_log hq]

/-- **The spin-`k/2` moments of the Hecke angle law**: `∫₀^π χ_k dμ_q = e^{−kη}` for even `k`, `0` for odd `k`,
`η = ½ log q`. -/
theorem plancherel_moment {q : ℝ} (hq : 1 < q) (k : ℕ) :
    ∫ θ in (0 : ℝ)..π, su2Char k θ * plancherel q θ = if Even k then exp (-(k * rapidity q)) else 0 := by
  have h := moment_eq (abs_inv_lt_one hq) k
  unfold moment at h
  unfold plancherel
  rw [h]
  rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
  · rw [if_pos (even_two_mul m), if_pos (even_two_mul m), Nat.mul_div_cancel_left m (by norm_num),
      inv_pow_eq_exp (by linarith)]
  · rw [if_neg (Nat.not_even_two_mul_add_one m), if_neg (Nat.not_even_two_mul_add_one m)]

/-- **The moment theorem for the Hecke angle law**: `∫₀^π χ_k dμ_q = (1/q)^{k/2}` for even `k`, `0` for odd `k`. -/
theorem plancherel_moment_pow {q : ℝ} (hq : 1 < q) (k : ℕ) :
    ∫ θ in (0 : ℝ)..π, su2Char k θ * plancherel q θ = if Even k then q⁻¹ ^ (k / 2) else 0 :=
  moment_eq (abs_inv_lt_one hq) k

/-- **The decay at spin `k/2` is the rapidity**: for even `k`, `⟨χ_k⟩_{μ_q}/(k + 1) = e^{−kη}/(k + 1)`; for odd `k` it
is `0`. -/
theorem plancherel_decay {q : ℝ} (hq : 1 < q) (k : ℕ) :
    (∫ θ in (0 : ℝ)..π, su2Char k θ * plancherel q θ) / (k + 1) =
      if Even k then exp (-(k * rapidity q)) / (k + 1) else 0 := by
  rw [plancherel_moment hq]
  split_ifs <;> simp

/-- **The average Hecke eigenvalue at `p^k`**: `∫ a_{p^k}(θ) dμ_q = 1` for even `k`, `0` for odd `k`, with
`a_{p^k} = heckePow q (2√q cos θ) k = √q^k χ_k(θ)`. -/
theorem average_heckePow {q : ℝ} (hq : 1 < q) (k : ℕ) :
    ∫ θ in (0 : ℝ)..π, heckePow q (2 * √q * cos θ) k * plancherel q θ = if Even k then 1 else 0 := by
  have hq0 : 0 < q := by linarith
  have e : (fun θ => heckePow q (2 * √q * cos θ) k * plancherel q θ) =
      fun θ => √q ^ k * (su2Char k θ * plancherel q θ) := by
    funext θ; rw [heckePow_rotation hq0.le]; ring
  rw [e, integral_const_mul]
  have h := moment_eq (abs_inv_lt_one hq) k
  unfold moment at h
  unfold plancherel
  rw [h]
  rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
  · rw [if_pos (even_two_mul m), if_pos (even_two_mul m), Nat.mul_div_cancel_left m (by norm_num), pow_mul,
      sq_sqrt hq0.le, inv_pow, mul_inv_cancel₀ (pow_ne_zero m hq0.ne')]
  · rw [if_neg (Nat.not_even_two_mul_add_one m), if_neg (Nat.not_even_two_mul_add_one m), mul_zero]

/-- `χ_{k+2} − χ_k = 2 cos((k + 2)θ)`. -/
theorem su2Char_add_two_sub (k : ℕ) (θ : ℝ) :
    su2Char (k + 2) θ - su2Char k θ = 2 * cos (((k : ℝ) + 2) * θ) := by
  unfold su2Char
  rw [Finset.sum_range_succ' _ (k + 2), Finset.sum_range_succ _ (k + 1)]
  have hmid : ∑ j ∈ Finset.range (k + 1), cos ((((k + 2 : ℕ) : ℝ) - 2 * ((j + 1 : ℕ) : ℝ)) * θ) =
      ∑ j ∈ Finset.range (k + 1), cos (((k : ℝ) - 2 * j) * θ) := by
    apply Finset.sum_congr rfl; intro j _; push_cast; ring_nf
  rw [hmid]
  push_cast
  rw [show ((k : ℝ) + 2 - 2 * ((k : ℝ) + 1 + 1)) * θ = -(((k : ℝ) + 2) * θ) by ring, cos_neg]
  simp
  ring

/-- **The average of `cos nθ`, `n` odd**: `∫₀^π cos((2m + 1)θ) dμ_q = 0`, the limit of the odd normalised Frobenius
traces. -/
theorem plancherel_cos_odd (q : ℝ) (m : ℕ) :
    ∫ θ in (0 : ℝ)..π, cos ((2 * m + 1 : ℝ) * θ) * plancherel q θ = 0 := by
  apply integral_mul_law_eq_zero _ q⁻¹
  intro θ
  have := cos_nat_mul_pi_sub (((2 * m + 1 : ℕ) : ℝ) * θ) (2 * m + 1)
  rw [show (2 * m + 1 : ℝ) * (π - θ) = ((2 * m + 1 : ℕ) : ℝ) * π - ((2 * m + 1 : ℕ) : ℝ) * θ by push_cast; ring,
    this, pow_succ, pow_mul]
  push_cast
  simp

/-- **The average of `cos nθ`, `n = 2m + 2` even**: `∫₀^π cos((2m + 2)θ) dμ_q = −(q − 1)/(2q^{m+1})`, the limit of the
even normalised Frobenius traces. -/
theorem plancherel_cos_even {q : ℝ} (hq : 1 < q) (m : ℕ) :
    ∫ θ in (0 : ℝ)..π, cos ((2 * m + 2 : ℝ) * θ) * plancherel q θ = -(q - 1) / (2 * q ^ (m + 1)) := by
  have hq0 : 0 < q := by linarith
  have hr := abs_inv_lt_one hq
  have hc := continuous_law hr
  have e : (fun θ => cos ((2 * m + 2 : ℝ) * θ) * plancherel q θ) =
      fun θ => (1 / 2) * (su2Char (2 * m + 2) θ * law q⁻¹ θ - su2Char (2 * m) θ * law q⁻¹ θ) := by
    funext θ
    have := su2Char_add_two_sub (2 * m) θ
    push_cast at this
    unfold plancherel
    rw [← sub_mul, this]; ring
  rw [e, integral_const_mul, integral_sub ((Continuous.intervalIntegrable (by fun_prop) _ _))
    ((Continuous.intervalIntegrable (by fun_prop) _ _))]
  have h1 := moment_even hr (m + 1)
  have h0 := moment_even hr m
  unfold moment at h1 h0
  rw [show 2 * (m + 1) = 2 * m + 2 by ring] at h1
  rw [h1, h0, inv_pow, inv_pow]
  field_simp
  ring

/-! ## Against the one-link Wilson law -/

theorem su2Char_at_zero (k : ℕ) : su2Char k 0 = k + 1 := by simp [su2Char]

/-- **Matter at the Ramanujan edge over the vacuum at range `k`**: `a_k(2√q)/a_k(q + 1) = (k + 1)/B_k(η)`. -/
theorem edge_ratio {q : ℝ} (hq : 0 < q) (k : ℕ) :
    heckePow q (2 * √q) k / heckePow q (q + 1) k = (k + 1) / boostChar k (rapidity q) := by
  have hs : 0 < √q ^ k := pow_pos (sqrt_pos.2 hq) k
  have h1 : heckePow q (2 * √q) k = √q ^ k * (k + 1) := by
    have := heckePow_rotation hq.le 0 k
    rwa [cos_zero, mul_one, su2Char_at_zero] at this
  have h2 : heckePow q (q + 1) k = √q ^ k * boostChar k (rapidity q) := by
    rw [vacuum_eq hq, heckePow_boost hq.le]
  rw [h1, h2, mul_div_mul_left _ _ hs.ne']

/-- **At spin ½ the Wilson law at `β*(q)` is the Hecke edge**: `decayRatio 1 β*(q) = 2/B₁(η) = sech η`. -/
theorem wilson_one_eq_edge {q : ℝ} (hq : 1 < q) :
    decayRatio 1 (couplingStar q) = heckePow q (2 * √q) 1 / heckePow q (q + 1) 1 := by
  have h := (couplingStar_spec hq).2
  unfold r1 at h
  rw [h, edge_ratio (by linarith) 1, boostChar_one]
  have := cosh_pos (rapidity q)
  push_cast
  field_simp
  ring

/-- **The Hecke angle law is no one-link Wilson law**: no coupling `β` gives its spin-½ and spin-1 ratios
`⟨χ₁⟩/2 = 0` and `⟨χ₂⟩/3 = 1/(3q)`. -/
theorem plancherel_ne_wilson {q : ℝ} (hq : 1 < q) (β : ℝ) :
    ¬ ((∫ θ in (0 : ℝ)..π, su2Char 1 θ * plancherel q θ) / 2 = decayRatio 1 β ∧
      (∫ θ in (0 : ℝ)..π, su2Char 2 θ * plancherel q θ) / 3 = decayRatio 2 β) := by
  rintro ⟨h1, h2⟩
  rw [plancherel_moment hq] at h1 h2
  rw [if_neg (by decide)] at h1
  rw [if_pos (by decide)] at h2
  have hβ : β = 0 := by
    apply r1_strictMono.injective
    show r1 β = r1 0
    rw [r1_zero]; unfold r1; linarith
  subst hβ
  rw [decayRatio_zero (by norm_num)] at h2
  have := exp_pos (-((2 : ℕ) * rapidity q))
  push_cast at h2 this
  linarith

end RH.HeckeAngleLaw
