-- MOVED from intake/raw/plans_2026-11-20/alpo_formalism/FamilyW3.lean@b75b7a677 (whole file, raw).
import Vendor.Whole.Nov20.AlpoFormalism.ChebyshevAverage
import Vendor.Whole.Nov20.AlpoFormalism.TailsLandau

/-!
# FamilyW3 — Landau's door for a complex family combination, and for its Chebyshev-weighted average

For Dirichlet characters `χᵢ ≠ 1` and complex coefficients `cᵢ`, the family combination is
`famComb x = Gz(x) − Re Σᵢ cᵢ gChi(χᵢ, x)`, `gChi(χ, x) = Σ_{n≤x} Λ(n) χ(n) (x/n − 1) + x L′(1, χ)/L(1, χ)`
(`RH.FamilyDoor.gChi`). When `Σᵢ cᵢ gChi(χᵢ, x)` is real for `x ≥ 1`, its coefficients `Λ(n) Σᵢ cᵢ χᵢ(n)` are real, and
the transform of `famComb` is `(−ζ′/ζ(s) + Σᵢ cᵢ L′/L(s, χᵢ))/(s(s − 1))` plus terms regular right of `0`. Landau's
step, with the multiplier `s · zetaReg(s) · Π_{cᵢ ≠ 0} L(s, χᵢ)` (real-zero-free right of `θ` by hypothesis), then shows:
* `family_landau_c`: a one-sided bound `s₀ famComb(x) ≤ C x^θ` gives `ζ(ρ) ≠ 0` at every
  `Re ρ > θ` where the `L(χᵢ)` with `cᵢ ≠ 0` do not vanish;
* `famComb_lip` / `famComb_growth`: `famComb` grows like `x log x` and is locally Lipschitz with constant
  `O(1 + log x)` (Mertens for the twisted sums), so its Chebyshev-weighted average approximates its integral average;
* `family_landau_c_w3`: the same conclusion from the bound asked only of the
  Chebyshev-weighted average with `m ≥ x^{1−θ−ε}` nodes, through the strip Landau step for the average.
These are the statements `FamilyLandauC` and `FamilyLandauCW3` of the alpo.ge tree's `Formalism/StatementFL.lean`
(`famComb`, `SchiC`, `GchiC` there are `famComb`, `RH.FamilyDoor.Schi`, `RH.FamilyDoor.gChi` here) on our objects.
-/

set_option autoImplicit false
noncomputable section

namespace RH.FamilyW3

open MeasureTheory Set Filter Topology Real DirichletCharacter
open RH.Collab.Mellin DesertTargetAudit.V305 RH.OneSided RH.GzDoor RH.GzBar RH.GzCheb
open RH.FamilyDoor (SC gC rC GintC tailMellin_rC SC_eq_GintC abs_rC_le continuous_GintC LSeries_twist_eq_neg_logDeriv
  LSeries_vonM_eq_neg_logDeriv gChi)
open scoped ArithmeticFunction

section Defs

variable {ι : Type} [Fintype ι] (N : ι → ℕ) [∀ i, NeZero (N i)]
  (χ : (i : ι) → DirichletCharacter ℂ (N i)) (c : ι → ℂ)

/-- `famComb x = Gz(x) − Re Σᵢ cᵢ gChi(χᵢ, x)`. On the proof path it is the family quantity whose one-sided
growth Landau's step turns into zero-freeness of `ζ` where the `L(χᵢ)` do not vanish. -/
def famComb (x : ℝ) : ℝ := Gz x - (∑ i, c i * gChi (χ i) x).re

/-- `L′(1, χᵢ)/L(1, χᵢ)`. -/
def kap (i : ι) : ℂ := deriv (LFunction (χ i)) 1 / LFunction (χ i) 1

/-- The real coefficient `1 − Re Σᵢ cᵢ χᵢ(n)` of `Λ(n)` in `famComb`. -/
def ccoef (n : ℕ) : ℝ := 1 - (∑ i, c i * χ i n).re

/-- The linear coefficient `1 + γ − Re Σᵢ cᵢ L′/L(1, χᵢ)`. -/
def Acoef : ℝ := 1 + Real.eulerMascheroniConstant - (∑ i, c i * kap N χ i).re

/-- The indices with `cᵢ ≠ 0`. -/
def supp [DecidableEq ι] : Finset ι := Finset.univ.filter fun i => c i ≠ 0

/-- `Π_{cᵢ ≠ 0} L(s, χᵢ)`. -/
def prodLc [DecidableEq ι] (s : ℂ) : ℂ := ∏ i ∈ supp c, LFunction (χ i) s

/-- `Σ_{cᵢ ≠ 0} cᵢ L′(s, χᵢ) Π_{j ≠ i} L(s, χⱼ)`. -/
def famNc [DecidableEq ι] (s : ℂ) : ℂ :=
  ∑ i ∈ supp c, c i * (deriv (LFunction (χ i)) s * ∏ j ∈ (supp c).erase i, LFunction (χ j) s)

/-- `F(s) = −zetaReg′ Π L + zetaReg (famNc + (A s − 1) Π L)`. -/
def famFc [DecidableEq ι] (s : ℂ) : ℂ :=
  -deriv zetaReg s * prodLc N χ c s + zetaReg s * (famNc N χ c s + ((Acoef N χ c : ℂ) * s - 1) * prodLc N χ c s)

/-- `F(s)/(s − 1)`, extended across `s = 1`. -/
def famRc [DecidableEq ι] : ℂ → ℂ := dslope (famFc N χ c) 1

/-- The multiplier `s · zetaReg(s) · Π_{cᵢ ≠ 0} L(s, χᵢ)`. -/
def famPc [DecidableEq ι] (s : ℂ) : ℂ := s * zetaReg s * prodLc N χ c s

end Defs

section Algebra

variable {ι : Type} [Fintype ι] {N : ι → ℕ} [∀ i, NeZero (N i)]
  {χ : (i : ι) → DirichletCharacter ℂ (N i)} {c : ι → ℂ}

/-- The bound `1 + Σ ‖cᵢ‖` on the coefficients. -/
def cM (c : ι → ℂ) : ℝ := 1 + ∑ i, ‖c i‖

omit [∀ i, NeZero (N i)] in
theorem abs_ccoef_le (n : ℕ) : |ccoef N χ c n| ≤ cM c := by
  unfold ccoef cM
  have h1 : |(∑ i, c i * χ i n).re| ≤ ∑ i, ‖c i‖ := by
    refine (Complex.abs_re_le_norm _).trans ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_))
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (norm_le_one _ _)
  calc |1 - (∑ i, c i * χ i n).re| ≤ |(1 : ℝ)| + |(∑ i, c i * χ i n).re| := abs_sub _ _
    _ ≤ 1 + ∑ i, ‖c i‖ := by rw [abs_one]; linarith

theorem cM_pos (c : ι → ℂ) : 0 < cM c := by unfold cM; positivity

/-- `Σᵢ cᵢ gChi(χᵢ, x) = Σ_{n≤x} Λ(n)(x/n − 1) Σᵢ cᵢ χᵢ(n) + x Σᵢ cᵢ L′/L(1, χᵢ)`. -/
theorem sum_gChi_eq (x : ℝ) :
    ∑ i, c i * gChi (χ i) x = ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (((Λ n : ℝ) * (x / n - 1) : ℝ) : ℂ) * ∑ i, c i * χ i n
      + (x : ℂ) * ∑ i, c i * kap N χ i := by
  unfold gChi RH.FamilyDoor.Schi kap
  simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun i _ => ?_
    push_cast; ring
  · exact Finset.sum_congr rfl fun i _ => by ring

/-- `famComb x = Σ_{n≤x} Λ(n) ccoef(n) (x/n − 1) − x log x + A x`. -/
theorem famComb_eq (x : ℝ) :
    famComb N χ c x = SC (ccoef N χ c) x - 1 * x * Real.log x + Acoef N χ c * x := by
  unfold famComb
  rw [sum_gChi_eq]
  unfold Gz Sz SC ccoef Acoef
  rw [Complex.add_re, Complex.re_sum]
  simp only [Complex.re_ofReal_mul]
  have : ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (Λ n : ℝ) * (1 - (∑ i, c i * χ i n).re) * (x / n - 1)
      = ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (Λ n : ℝ) * (x / n - 1)
        - ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (Λ n : ℝ) * (x / n - 1) * (∑ i, c i * χ i n).re := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun n _ => by ring
  rw [this]; ring

/-- **The coefficients are real.** If `Σᵢ cᵢ gChi(χᵢ, x)` is real for every `x ≥ 1`, then `Σᵢ cᵢ L′/L(1, χᵢ)` is real
and so is `Λ(n) Σᵢ cᵢ χᵢ(n)` for every `n`: the imaginary part is the Riesz sum of `Λ(n) Im Σᵢ cᵢ χᵢ(n)` plus a linear
term, and a piecewise-linear function vanishing on `[1, ∞)` has zero slope and zero value at each integer. -/
theorem im_coeff_zero (hIm : ∀ x : ℝ, 1 ≤ x → (∑ i, c i * gChi (χ i) x).im = 0) :
    (∑ i, c i * kap N χ i).im = 0 ∧ ∀ n : ℕ, (Λ n : ℝ) * (∑ i, c i * χ i n).im = 0 := by
  set b : ℕ → ℝ := fun n => (Λ n : ℝ) * (∑ i, c i * χ i n).im with hb
  set β := (∑ i, c i * kap N χ i).im with hβ
  have hF : ∀ x : ℝ, 1 ≤ x → ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, b n * (x / n - 1) + x * β = 0 := by
    intro x hx
    have := hIm x hx
    rw [sum_gChi_eq, Complex.add_im, Complex.im_sum] at this
    simp only [Complex.im_ofReal_mul] at this
    rw [← this]
    congr 1
    exact Finset.sum_congr rfl fun n _ => by simp only [hb]; ring
  have hβ0 : β = 0 := by
    have := hF 1 le_rfl
    simpa using this
  have hlin : ∀ (M : ℕ) (y : ℝ), ∑ n ∈ Finset.Icc 1 M, b n * (y / n - 1)
      = y * ∑ n ∈ Finset.Icc 1 M, b n / n - ∑ n ∈ Finset.Icc 1 M, b n := by
    intro M y
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun n _ => by ring
  have hT0 : ∀ M : ℕ, ∑ n ∈ Finset.Icc 1 M, b n = 0 := by
    intro M
    rcases Nat.eq_zero_or_pos M with h | h
    · subst h; simp
    have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast h
    have h1 := hF M hM1
    have h2 := hF (M + 1 / 2) (by linarith)
    rw [Nat.floor_natCast, hlin, hβ0, mul_zero, add_zero] at h1
    have hfl : ⌊(M : ℝ) + 1 / 2⌋₊ = M := by
      rw [Nat.floor_eq_iff (by positivity)]; constructor <;> linarith
    rw [hfl, hlin, hβ0, mul_zero, add_zero] at h2
    have : ∑ n ∈ Finset.Icc 1 M, b n / n = 0 := by linarith
    rw [this, mul_zero, zero_sub, neg_eq_zero] at h1
    exact h1
  refine ⟨hβ0, fun n => ?_⟩
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h; simp
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have := hT0 (k + 1)
  rw [Finset.sum_Icc_succ_top (by omega), hT0 k, zero_add] at this
  exact this

/-- With real coefficients, `Λ(n) ccoef(n) = Λ(n) − Σᵢ cᵢ χᵢ(n) Λ(n)` as complex sequences. -/
theorem gC_ccoef (hIm : ∀ x : ℝ, 1 ≤ x → (∑ i, c i * gChi (χ i) x).im = 0) :
    gC (ccoef N χ c) = vonM - ∑ i, c i • fun n : ℕ => χ i n * ((Λ n : ℝ) : ℂ) := by
  have h := (im_coeff_zero hIm).2
  funext n
  simp only [gC, ccoef, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, vonM]
  apply Complex.ext
  · simp only [Complex.ofReal_re, Complex.sub_re, Complex.ofReal_re, Complex.re_sum]
    rw [mul_sub, mul_one, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    have : c i * (χ i n * ((Λ n : ℝ) : ℂ)) = (c i * χ i n) * ((Λ n : ℝ) : ℂ) := by ring
    rw [this, Complex.re_mul_ofReal]; ring
  · simp only [Complex.ofReal_im, Complex.sub_im, Complex.im_sum]
    have hn := h n
    have : ∑ i, (c i * (χ i n * ((Λ n : ℝ) : ℂ))).im = (Λ n : ℝ) * (∑ i, c i * χ i n).im := by
      rw [Complex.im_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have : c i * (χ i n * ((Λ n : ℝ) : ℂ)) = (c i * χ i n) * ((Λ n : ℝ) : ℂ) := by ring
      rw [this, Complex.im_mul_ofReal]; ring
    rw [this, hn]; simp

/-- `L(Λ ccoef, s) = −zetaReg′/zetaReg(s) + 1/(s − 1) + Σᵢ cᵢ L′/L(s, χᵢ)` for `Re s > 1`. -/
theorem LSeries_ccoef (hIm : ∀ x : ℝ, 1 ≤ x → (∑ i, c i * gChi (χ i) x).im = 0) {s : ℂ} (hs : 1 < s.re) :
    LSeries (gC (ccoef N χ c)) s = (-logDeriv zetaReg s + 1 / (s - 1))
      + ∑ i, c i * logDeriv (LFunction (χ i)) s := by
  have hv : LSeriesSummable vonM s := ArithmeticFunction.LSeriesSummable_vonMangoldt hs
  have ht : ∀ i, LSeriesSummable (fun n : ℕ => χ i n * ((Λ n : ℝ) : ℂ)) s := fun i =>
    LSeriesSummable_twist_vonMangoldt (χ i) hs
  have hsum : LSeriesSummable (∑ i, c i • fun n : ℕ => χ i n * ((Λ n : ℝ) : ℂ)) s :=
    LSeriesSummable.sum fun i _ => (ht i).smul _
  rw [gC_ccoef hIm, LSeries_sub hv hsum, LSeries_sum (fun i _ => (ht i).smul _)]
  simp only [LSeries_smul, LSeries_vonM_eq_neg_logDeriv hs, LSeries_twist_eq_neg_logDeriv _ hs]
  rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by ring

variable [DecidableEq ι]

theorem mem_supp {i : ι} : i ∈ supp c ↔ c i ≠ 0 := by simp [supp]

theorem sum_supp (g : ι → ℂ) : ∑ i ∈ supp c, c i * g i = ∑ i, c i * g i :=
  Finset.sum_filter_of_ne fun i _ h => by intro hc; rw [hc, zero_mul] at h; exact h rfl

theorem differentiable_prodLc (hχ : ∀ i, χ i ≠ 1) : Differentiable ℂ (prodLc N χ c) := by
  have : prodLc N χ c = ∏ i ∈ supp c, LFunction (χ i) := by
    funext s; simp [prodLc, Finset.prod_apply]
  rw [this]
  exact Differentiable.finsetProd fun i _ => differentiable_LFunction (hχ i)

theorem differentiable_famNc (hχ : ∀ i, χ i ≠ 1) : Differentiable ℂ (famNc N χ c) := by
  unfold famNc
  refine Differentiable.fun_sum fun i _ => (differentiable_const _).mul
    ((RH.TailsLandau.differentiable_deriv_of_entire (differentiable_LFunction (hχ i))).mul ?_)
  exact Differentiable.fun_finsetProd fun j _ => differentiable_LFunction (hχ j)

theorem differentiable_famFc (hχ : ∀ i, χ i ≠ 1) : Differentiable ℂ (famFc N χ c) := by
  unfold famFc
  have hz := differentiable_zetaReg
  have hdz := RH.TailsLandau.differentiable_deriv_of_entire hz
  have hp := differentiable_prodLc (c := c) hχ
  have hn := differentiable_famNc (c := c) hχ
  exact (hdz.neg.mul hp).add (hz.mul (hn.add ((((differentiable_const _).mul differentiable_id).sub
    (differentiable_const _)).mul hp)))

theorem differentiable_famRc (hχ : ∀ i, χ i ≠ 1) : Differentiable ℂ (famRc N χ c) :=
  differentiableOn_univ.1 ((Complex.differentiableOn_dslope Filter.univ_mem).2
    (differentiable_famFc hχ).differentiableOn)

theorem differentiable_famPc (hχ : ∀ i, χ i ≠ 1) : Differentiable ℂ (famPc N χ c) :=
  (differentiable_id.mul differentiable_zetaReg).mul (differentiable_prodLc hχ)

theorem famNc_eq {s : ℂ} (hL : ∀ i ∈ supp c, LFunction (χ i) s ≠ 0) :
    famNc N χ c s = prodLc N χ c s * ∑ i, c i * logDeriv (LFunction (χ i)) s := by
  unfold famNc prodLc
  rw [← sum_supp, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [← Finset.mul_prod_erase (supp c) (fun j => LFunction (χ j) s) hi, logDeriv_apply]
  field_simp [hL i hi]

theorem famFc_one (hχ : ∀ i, χ i ≠ 1) (hIm : ∀ x : ℝ, 1 ≤ x → (∑ i, c i * gChi (χ i) x).im = 0) :
    famFc N χ c 1 = 0 := by
  have hL : ∀ i ∈ supp c, LFunction (χ i) 1 ≠ 0 := fun i _ => LFunction_apply_one_ne_zero (hχ i)
  have hz1 : zetaReg 1 = 1 := by simp [zetaReg]
  have hA : (Acoef N χ c : ℂ) = 1 + Real.eulerMascheroniConstant - ∑ i, c i * kap N χ i := by
    have him := (im_coeff_zero hIm).1
    have : (((∑ i, c i * kap N χ i).re : ℝ) : ℂ) = ∑ i, c i * kap N χ i := Complex.ext (by simp) (by simp [him])
    unfold Acoef; push_cast; rw [this]
  have hk : ∀ i, logDeriv (LFunction (χ i)) 1 = kap N χ i := fun i => by rw [logDeriv_apply]; rfl
  unfold famFc
  rw [famNc_eq hL, hz1, deriv_zetaReg_one, hA]
  simp only [hk]
  ring

theorem sub_mul_famRc (hχ : ∀ i, χ i ≠ 1) (hIm : ∀ x : ℝ, 1 ≤ x → (∑ i, c i * gChi (χ i) x).im = 0) (s : ℂ) :
    (s - 1) * famRc N χ c s = famFc N χ c s := by
  have := sub_smul_dslope (famFc N χ c) 1 s
  rw [smul_eq_mul, famFc_one hχ hIm, sub_zero] at this
  exact this

/-- **The relation**: `s · zetaReg(s) · Π_{cᵢ ≠ 0} L(s, χᵢ) · (transform of the reader of famComb) = famRc(s)` for
`Re s > 2`. -/
theorem famPc_mul_tailMellin (hχ : ∀ i, χ i ≠ 1) (hIm : ∀ x : ℝ, 1 ≤ x → (∑ i, c i * gChi (χ i) x).im = 0)
    {s : ℂ} (hs : 2 < s.re) :
    famPc N χ c s * tailMellin (rC (ccoef N χ c) 1 (Acoef N χ c)) s = famRc N χ c s := by
  have h1 : 1 < s.re := by linarith
  have hs1 : s ≠ 1 := fun h => by rw [h] at h1; norm_num at h1
  have hs0 : s ≠ 0 := fun h => by rw [h] at h1; norm_num at h1
  have hs1' : s - 1 ≠ 0 := sub_ne_zero.2 hs1
  have hz : zetaReg s ≠ 0 := zetaReg_ne_zero_of_one_le_re h1.le
  have hL : ∀ i ∈ supp c, LFunction (χ i) s ≠ 0 := fun i _ =>
    LFunction_ne_zero_of_one_le_re _ (Or.inl (hχ i)) h1.le
  have hR : famRc N χ c s = famFc N χ c s / (s - 1) := by
    rw [← sub_mul_famRc hχ hIm s]; field_simp
  rw [tailMellin_rC abs_ccoef_le _ _ hs, LSeries_ccoef hIm h1, hR]
  unfold famPc famFc
  rw [famNc_eq hL, logDeriv_apply]
  push_cast
  field_simp
  ring

omit [DecidableEq ι] in
/-- The reader `rC ccoef 1 A` of `FamilyDoor` is `famComb(x) x^{−1/2}` for `x ≥ 1`. -/
theorem rC_eq_famComb {x : ℝ} (hx : 1 ≤ x) :
    rC (ccoef N χ c) 1 (Acoef N χ c) x = famComb N χ c x * x ^ (-(1 / 2 : ℝ)) := by
  unfold rC
  rw [← SC_eq_GintC abs_ccoef_le _ _ hx, famComb_eq]

omit [DecidableEq ι] in
theorem GintC_eq_famComb {x : ℝ} (hx : 1 ≤ x) : GintC (ccoef N χ c) 1 (Acoef N χ c) x = famComb N χ c x := by
  rw [← SC_eq_GintC abs_ccoef_le _ _ hx, famComb_eq]

/-- The multiplier `s · zetaReg(s) · Π_{cᵢ ≠ 0} L(s, χᵢ)` has no real zero in `(b, ∞)` when `b ≥ 0` and the `L(χᵢ)`
with `cᵢ ≠ 0` have no real zero in `(b, 1)`. -/
theorem famPc_real_ne_zero (hχ : ∀ i, χ i ≠ 1) {b : ℝ} (hb : 0 ≤ b)
    (hLreal : ∀ i, c i ≠ 0 → ∀ σ : ℝ, b < σ → σ < 1 → LFunction (χ i) σ ≠ 0) {t : ℝ} (ht : b < t) :
    famPc N χ c (t : ℂ) ≠ 0 := by
  have ht0 : 0 < t := lt_of_le_of_lt hb ht
  refine mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.2 ht0.ne') (zetaReg_real_ne_zero' ht0))
    (Finset.prod_ne_zero_iff.2 fun i hi => ?_)
  rcases lt_or_ge t 1 with h1 | h1
  · exact hLreal i (mem_supp.1 hi) t ht h1
  · exact LFunction_ne_zero_of_one_le_re _ (Or.inl (hχ i)) (by simpa using h1)

/-- **The family door.** Let `χᵢ ≠ 1`, let `Σᵢ cᵢ gChi(χᵢ, x)` be real for `x ≥ 1`, `0 < θ < 1`, and let the
`L(χᵢ)` with `cᵢ ≠ 0` have no real zero in `(θ, 1)`. If `s₀ · famComb(x) ≤ C x^θ` for `x ≥ x₀`, then `ζ(ρ) ≠ 0` at
every `ρ ≠ 1` with `Re ρ > θ` where the `L(χᵢ, ρ)` with `cᵢ ≠ 0` do not vanish. On the proof path it is the family door:
Landau's step for the reader of `famComb`, whose transform is `(−ζ′/ζ + Σᵢ cᵢ L′/L(χᵢ))/(s(s−1))` plus a regular part. -/
theorem family_landau_c (hχ : ∀ i, χ i ≠ 1) (hIm : ∀ x : ℝ, 1 ≤ x → (∑ i, c i * gChi (χ i) x).im = 0)
    (s₀ : ℝ) (hs₀ : s₀ = 1 ∨ s₀ = -1) (θ : ℝ) (hθ0 : 0 < θ) (_hθ1 : θ < 1)
    (hLreal : ∀ i, c i ≠ 0 → ∀ σ : ℝ, θ < σ → σ < 1 → LFunction (χ i) σ ≠ 0)
    (hbound : ∃ C x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → s₀ * famComb N χ c x ≤ C * x ^ θ) :
    ∀ ρ : ℂ, θ < ρ.re → ρ ≠ 1 → (∀ i, c i ≠ 0 → LFunction (χ i) ρ ≠ 0) → riemannZeta ρ ≠ 0 := by
  intro ρ hρ hρ1 hLρ
  obtain ⟨C, x₀, hC⟩ := hbound
  have habs : |s₀| = 1 := by rcases hs₀ with h | h <;> simp [h]
  have hs0 : (s₀ : ℂ) ≠ 0 := by rcases hs₀ with h | h <;> simp [h]
  set r := rC (ccoef N χ c) 1 (Acoef N χ c) with hr
  set B : ℝ := cM c + |(1 : ℝ)| + |Acoef N χ c| with hB
  have hB0 : 0 ≤ B := by have := cM_pos c; positivity
  set X1 : ℝ := max x₀ 1 with hX1
  have hX1 : 1 ≤ X1 := le_max_right _ _
  set K : ℝ := B * X1 ^ (2 : ℝ) with hK
  have hone : ∀ x : ℝ, 1 < x → s₀ * r x ≤ max C K * x ^ (θ - 1 / 2) := by
    intro x hx
    have hx0 : 0 < x := by linarith
    have hp : 0 < x ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos hx0 _
    have hxe : 0 < x ^ (θ - 1 / 2) := Real.rpow_pos_of_pos hx0 _
    rcases le_or_gt X1 x with hX | hX
    · calc s₀ * r x = (s₀ * famComb N χ c x) * x ^ (-(1 / 2 : ℝ)) := by rw [hr, rC_eq_famComb hx.le]; ring
        _ ≤ (C * x ^ θ) * x ^ (-(1 / 2 : ℝ)) :=
            mul_le_mul_of_nonneg_right (hC x (le_trans (le_max_left _ _) hX)) hp.le
        _ = C * x ^ (θ - 1 / 2) := by rw [mul_assoc, ← Real.rpow_add hx0]; congr 2
        _ ≤ max C K * x ^ (θ - 1 / 2) := mul_le_mul_of_nonneg_right (le_max_left _ _) hxe.le
    · have h1 : x ^ (-(1 / 2 : ℝ)) ≤ x ^ (θ - 1 / 2) := Real.rpow_le_rpow_of_exponent_le hx.le (by linarith)
      have h2 : X1 ^ (-(1 / 2 : ℝ)) ≤ x ^ (-(1 / 2 : ℝ)) := Real.rpow_le_rpow_of_nonpos hx0 hX.le (by norm_num)
      have h3 : x ^ (3 / 2 : ℝ) ≤ X1 ^ (3 / 2 : ℝ) := Real.rpow_le_rpow hx0.le hX.le (by norm_num)
      have hX0 : (0 : ℝ) < X1 := by linarith
      have e1 : X1 ^ (2 : ℝ) * X1 ^ (-(1 / 2 : ℝ)) = X1 ^ (3 / 2 : ℝ) := by rw [← Real.rpow_add hX0]; norm_num
      calc s₀ * r x ≤ |s₀ * r x| := le_abs_self _
        _ = |r x| := by rw [abs_mul, habs, one_mul]
        _ ≤ B * x ^ (3 / 2 : ℝ) := abs_rC_le abs_ccoef_le _ _ hx.le
        _ ≤ B * X1 ^ (3 / 2 : ℝ) := by gcongr
        _ = K * X1 ^ (-(1 / 2 : ℝ)) := by rw [hK, mul_assoc, e1]
        _ ≤ K * x ^ (θ - 1 / 2) := mul_le_mul_of_nonneg_left (h2.trans h1) (by positivity)
        _ ≤ max C K * x ^ (θ - 1 / 2) := mul_le_mul_of_nonneg_right (le_max_right _ _) hxe.le
  have hcont : ContinuousOn r (Ioi 1) := (continuous_GintC abs_ccoef_le _ _).continuousOn.mul fun x hx =>
    (Real.continuousAt_rpow_const x _ (Or.inl (lt_trans one_pos hx).ne')).continuousWithinAt
  have hloc : LocallyIntegrableOn r (Ioi 1) := hcont.locallyIntegrableOn measurableSet_Ioi
  have hinit : IntegrableOn (tailFun r ((3 : ℝ) : ℂ)) (Ioi 1) := by
    refine integrableOn_of_bound' (a := -2) (K := B) ?_ (by norm_num) ?_
    · exact ((Complex.measurable_ofReal.pow_const _).mul (Complex.measurable_ofReal.comp
        ((continuous_GintC abs_ccoef_le _ _).measurable.mul (measurable_id.pow_const _)))).aestronglyMeasurable
    · intro t ht
      have ht0 : (0 : ℝ) < t := by linarith
      simp only [tailFun]
      rw [norm_mul, norm_cpow_of_pos ht0, Complex.norm_real, Real.norm_eq_abs]
      have hrr := abs_rC_le (abs_ccoef_le (χ := χ) (c := c)) 1 (Acoef N χ c) ht.le
      have hp : 0 < t ^ (-((3 : ℝ) : ℂ) - 1 / 2).re := Real.rpow_pos_of_pos ht0 _
      calc t ^ (-((3 : ℝ) : ℂ) - 1 / 2).re * |r t|
          ≤ t ^ (-((3 : ℝ) : ℂ) - 1 / 2).re * (B * t ^ (3 / 2 : ℝ)) := mul_le_mul_of_nonneg_left hrr hp.le
        _ = B * t ^ (-2 : ℝ) := by rw [mul_left_comm, ← Real.rpow_add ht0]; congr 2; norm_num
  obtain ⟨T, hTd, hTrel, -⟩ := RH.TailsLandau.landau_cont r (famPc N χ c) (famRc N χ c) (differentiable_famPc hχ)
    (differentiable_famRc hχ) hloc 3 hinit (fun s hs => famPc_mul_tailMellin hχ hIm (by linarith)) s₀ θ (max C K)
    hone θ le_rfl (fun t ht => famPc_real_ne_zero hχ hθ0.le hLreal ht)
  have hUo : IsOpen {z : ℂ | θ < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hρU : ρ ∈ {z : ℂ | θ < z.re} := hρ
  have hbne : ∀ z : ℂ, θ < z.re → z - θ ≠ 0 := by
    intro z hz h0; have := congrArg Complex.re h0; simp at this; linarith
  have hP : prodLc N χ c ρ ≠ 0 := Finset.prod_ne_zero_iff.2 fun i hi => hLρ i (mem_supp.1 hi)
  have hPc : Continuous (prodLc N χ c) := (differentiable_prodLc hχ).continuous
  set X : ℂ → ℂ := fun z => famNc N χ c z + ((Acoef N χ c : ℂ) * z - 1) * prodLc N χ c z with hX
  set q : ℂ → ℂ := fun z => ((s₀ : ℂ) * (z - θ) * X z
    - (z - 1) * z * prodLc N χ c z * ((max C K : ℝ) - (z - θ) * T z)) / ((s₀ : ℂ) * (z - θ) * prodLc N χ c z)
    with hq
  have hTc : ContinuousAt T ρ := (hTd.differentiableAt (hUo.mem_nhds hρU)).continuousAt
  have hXc : ContinuousAt X ρ :=
    ((differentiable_famNc hχ).continuous.continuousAt).add
      (((continuousAt_const.mul continuousAt_id).sub continuousAt_const).mul hPc.continuousAt)
  have hden : (s₀ : ℂ) * (ρ - θ) * prodLc N χ c ρ ≠ 0 := mul_ne_zero (mul_ne_zero hs0 (hbne ρ hρ)) hP
  have hqc : ContinuousAt q ρ := by
    refine ContinuousAt.div ?_ ((continuousAt_const.mul (continuousAt_id.sub continuousAt_const)).mul
      hPc.continuousAt) hden
    exact ((continuousAt_const.mul (continuousAt_id.sub continuousAt_const)).mul hXc).sub
      ((((continuousAt_id.sub continuousAt_const).mul continuousAt_id).mul hPc.continuousAt).mul
        (continuousAt_const.sub ((continuousAt_id.sub continuousAt_const).mul hTc)))
  have hPev : ∀ᶠ z in 𝓝 ρ, prodLc N χ c z ≠ 0 := hPc.continuousAt.eventually_ne hP
  have hode : ∀ᶠ z in 𝓝 ρ, deriv zetaReg z = q z * zetaReg z := by
    filter_upwards [hUo.mem_nhds hρU, hPev] with z hz hPz
    have he := hTrel z hz
    have hdz : (s₀ : ℂ) * (z - θ) * prodLc N χ c z ≠ 0 := mul_ne_zero (mul_ne_zero hs0 (hbne z hz)) hPz
    have hsm := sub_mul_famRc hχ hIm z
    unfold famFc at hsm
    unfold famPc at he
    simp only [hq]
    rw [div_mul_eq_mul_div, eq_div_iff hdz]
    linear_combination ((s₀ : ℂ) * (z - θ)) * hsm - (z - 1) * he
  intro hzero
  have hz0 : zetaReg ρ = 0 := by rw [zetaReg_of_ne hρ1, hzero, mul_zero]
  have hloc0 := eventually_eq_zero_of_deriv_eq_mul (differentiable_zetaReg.analyticAt ρ) hqc hode hz0
  have hall : Set.EqOn zetaReg 0 (Set.univ : Set ℂ) :=
    (differentiable_zetaReg.differentiableOn.analyticOnNhd isOpen_univ).eqOn_zero_of_preconnected_of_eventuallyEq_zero
      isPreconnected_univ (Set.mem_univ ρ) hloc0
  exact zetaReg_ne_zero_of_one_le_re (s := 2) (by norm_num) (hall (Set.mem_univ 2))

end Algebra

/-! ## The twisted sums are locally Lipschitz -/

section Lipschitz

/-- `SC c y = Σ_{n ≤ N} Λ(n) c(n) max(y/n − 1, 0)` for `N ≥ ⌊y⌋`. -/
theorem SC_eq_sum_max (c : ℕ → ℝ) (y : ℝ) {M : ℕ} (hM : ⌊y⌋₊ ≤ M) (hy : 0 ≤ y) :
    SC c y = ∑ n ∈ Finset.Icc 1 M, (Λ n : ℝ) * c n * max (y / n - 1) 0 := by
  unfold SC
  have h1 : ∑ n ∈ Finset.Icc 1 ⌊y⌋₊, (Λ n : ℝ) * c n * (y / n - 1)
      = ∑ n ∈ Finset.Icc 1 ⌊y⌋₊, (Λ n : ℝ) * c n * max (y / n - 1) 0 := by
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn1 : 1 ≤ n := (Finset.mem_Icc.1 hn).1
    have hny : (n : ℝ) ≤ y := (Nat.le_floor_iff hy).1 (Finset.mem_Icc.1 hn).2
    have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
    have : 0 ≤ y / n - 1 := by rw [sub_nonneg, le_div_iff₀ hnpos]; linarith
    rw [max_eq_left this]
  rw [h1]
  refine Finset.sum_subset (Finset.Icc_subset_Icc le_rfl hM) (fun n hn hn' => ?_)
  have hn1 : 1 ≤ n := (Finset.mem_Icc.1 hn).1
  have hlt : ⌊y⌋₊ < n := by
    by_contra hc; push Not at hc; exact hn' (Finset.mem_Icc.2 ⟨hn1, hc⟩)
  have hyn : y < n := (Nat.floor_lt hy).1 hlt
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
  have : y / n - 1 ≤ 0 := by rw [sub_nonpos, div_le_one hnpos]; exact hyn.le
  rw [max_eq_right this, mul_zero]

/-- **The slope of a twisted sum.** For `|c n| ≤ M` and `0 ≤ t ≤ t′`,
`|SC c t′ − SC c t| ≤ M (t′ − t) Σ_{n ≤ t′} Λ(n)/n`. -/
theorem SC_sub_le (c : ℕ → ℝ) {M : ℝ} (hc : ∀ n, |c n| ≤ M) {t t' : ℝ} (ht : 0 ≤ t) (htt : t ≤ t') :
    |SC c t' - SC c t| ≤ M * (t' - t) * Amer t' := by
  set K := ⌊t'⌋₊
  have hK : ⌊t⌋₊ ≤ K := Nat.floor_le_floor htt
  rw [SC_eq_sum_max c t' le_rfl (ht.trans htt), SC_eq_sum_max c t hK ht, ← Finset.sum_sub_distrib]
  unfold Amer
  rw [Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun n hn => ?_)
  have hn1 : 1 ≤ n := (Finset.mem_Icc.1 hn).1
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
  have hL := ArithmeticFunction.vonMangoldt_nonneg (n := n)
  have hm : |max (t' / n - 1) 0 - max (t / n - 1) 0| ≤ (t' - t) / n := by
    have h := abs_max_sub_max_le_abs (t' / n - 1) (t / n - 1) 0
    have : |t' / n - 1 - (t / n - 1)| = (t' - t) / n := by
      rw [show t' / n - 1 - (t / n - 1) = (t' - t) / n by ring, abs_of_nonneg (by
        exact div_nonneg (by linarith) hnpos.le)]
    linarith
  have hM : 0 ≤ M := (abs_nonneg _).trans (hc 0)
  rw [← mul_sub, abs_mul, abs_mul, abs_of_nonneg hL]
  calc (Λ n : ℝ) * |c n| * |max (t' / n - 1) 0 - max (t / n - 1) 0|
      ≤ (Λ n : ℝ) * M * |max (t' / n - 1) 0 - max (t / n - 1) 0| :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hc n) hL) (abs_nonneg _)
    _ ≤ (Λ n : ℝ) * M * ((t' - t) / n) := mul_le_mul_of_nonneg_left hm (mul_nonneg hL hM)
    _ = M * (t' - t) * ((Λ n : ℝ) / n) := by ring

variable {ι : Type} [Fintype ι] {N : ι → ℕ} [∀ i, NeZero (N i)]
  {χ : (i : ι) → DirichletCharacter ℂ (N i)} {c : ι → ℂ}

/-- The Lipschitz constant `6 cM + 1 + |A|` of `famComb` per unit of `1 + log`. -/
def KL (N : ι → ℕ) [∀ i, NeZero (N i)] (χ : (i : ι) → DirichletCharacter ℂ (N i)) (c : ι → ℂ) : ℝ :=
  6 * cM c + 1 + |Acoef N χ c|

theorem KL_nonneg : 0 ≤ KL N χ c := by unfold KL; have := cM_pos c; positivity

/-- **`famComb` is locally Lipschitz** (the analogue of `gz_lipschitz` for the twisted sums): for `1 ≤ t ≤ t′`,
`|famComb t′ − famComb t| ≤ (6 cM + 1 + |A|)(1 + log t′)(t′ − t)`, from Mertens's bound on `Σ_{n≤t′} Λ(n)/n` and
`|Σᵢ cᵢ χᵢ(n)| ≤ Σ ‖cᵢ‖`. On the proof path it carries the Chebyshev quadrature of `famComb`. -/
theorem famComb_lip {t t' : ℝ} (ht : 1 ≤ t) (htt : t ≤ t') :
    |famComb N χ c t' - famComb N χ c t| ≤ KL N χ c * (1 + Real.log t') * (t' - t) := by
  have ht0 : 0 < t := by linarith
  have ht'1 : 1 ≤ t' := ht.trans htt
  have hd : 0 ≤ t' - t := by linarith
  have hS := SC_sub_le (ccoef N χ c) abs_ccoef_le ht0.le htt
  have hA := (Amer_bounds ht'1).2
  have l4 := log_four_lt_two
  have hlog : 0 ≤ Real.log t' := Real.log_nonneg ht'1
  have hlogt : 0 ≤ Real.log t := Real.log_nonneg ht
  obtain ⟨hL1, hL2⟩ := mul_log_sub_bounds ht0 htt
  have hcM := cM_pos c
  rw [famComb_eq, famComb_eq]
  have e : SC (ccoef N χ c) t' - 1 * t' * Real.log t' + Acoef N χ c * t'
      - (SC (ccoef N χ c) t - 1 * t * Real.log t + Acoef N χ c * t)
      = (SC (ccoef N χ c) t' - SC (ccoef N χ c) t) - (t' * Real.log t' - t * Real.log t)
        + Acoef N χ c * (t' - t) := by ring
  rw [e]
  have h1 : |SC (ccoef N χ c) t' - SC (ccoef N χ c) t| ≤ cM c * (t' - t) * (Real.log t' + 6) :=
    hS.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  have h2 : |t' * Real.log t' - t * Real.log t| ≤ (t' - t) * (Real.log t' + 1) := by
    rw [abs_le]; constructor <;> nlinarith
  have h3 : |Acoef N χ c * (t' - t)| = |Acoef N χ c| * (t' - t) := by rw [abs_mul, abs_of_nonneg hd]
  calc |(SC (ccoef N χ c) t' - SC (ccoef N χ c) t) - (t' * Real.log t' - t * Real.log t)
        + Acoef N χ c * (t' - t)|
      ≤ |SC (ccoef N χ c) t' - SC (ccoef N χ c) t| + |t' * Real.log t' - t * Real.log t|
        + |Acoef N χ c * (t' - t)| := by
        refine (abs_add_le _ _).trans ?_
        gcongr
        exact abs_sub _ _
    _ ≤ cM c * (t' - t) * (Real.log t' + 6) + (t' - t) * (Real.log t' + 1) + |Acoef N χ c| * (t' - t) := by
        rw [h3]; gcongr
    _ ≤ KL N χ c * (1 + Real.log t') * (t' - t) := by
        unfold KL
        have hAa := abs_nonneg (Acoef N χ c)
        nlinarith [mul_nonneg hd hlog, mul_nonneg (mul_nonneg hd hlog) hcM.le, mul_nonneg (mul_nonneg hd hlog) hAa]

theorem famComb_one : famComb N χ c 1 = Acoef N χ c := by
  rw [famComb_eq]
  unfold SC
  simp

/-- `|famComb t| ≤ (KL + |A|)(1 + log t) t` for `t ≥ 1`. -/
theorem famComb_growth_log {t : ℝ} (ht : 1 ≤ t) :
    |famComb N χ c t| ≤ (KL N χ c + |Acoef N χ c|) * (1 + Real.log t) * t := by
  have h := famComb_lip (N := N) (χ := χ) (c := c) le_rfl ht
  rw [famComb_one] at h
  have hlog : 0 ≤ Real.log t := Real.log_nonneg ht
  have hK := KL_nonneg (N := N) (χ := χ) (c := c)
  have hAa := abs_nonneg (Acoef N χ c)
  calc |famComb N χ c t| ≤ |famComb N χ c t - Acoef N χ c| + |Acoef N χ c| := by
        have := abs_sub_abs_le_abs_sub (famComb N χ c t) (Acoef N χ c); linarith
    _ ≤ KL N χ c * (1 + Real.log t) * (t - 1) + |Acoef N χ c| := by linarith
    _ ≤ (KL N χ c + |Acoef N χ c|) * (1 + Real.log t) * t := by
        nlinarith [mul_nonneg hK (by linarith : (0 : ℝ) ≤ 1 + Real.log t), mul_nonneg hAa hlog,
          mul_nonneg (mul_nonneg hAa (by linarith : (0 : ℝ) ≤ 1 + Real.log t)) (by linarith : (0 : ℝ) ≤ t - 1)]

/-- `1 + log y ≤ (1 + 1/δ) y^δ` for `y ≥ 1`, `δ > 0`. -/
theorem one_add_log_le_rpow {y δ : ℝ} (hy : 1 ≤ y) (hδ : 0 < δ) : 1 + Real.log y ≤ (1 + 1 / δ) * y ^ δ := by
  have h1 := Real.log_le_rpow_div (by linarith : (0 : ℝ) ≤ y) hδ
  have h2 : 1 ≤ y ^ δ := Real.one_le_rpow hy hδ.le
  have : y ^ δ / δ = 1 / δ * y ^ δ := by ring
  nlinarith

/-- The constant `(KL + |A|)(1 + 1/δ)` of the `δ`-form bounds on `famComb`. -/
def Kd (N : ι → ℕ) [∀ i, NeZero (N i)] (χ : (i : ι) → DirichletCharacter ℂ (N i)) (c : ι → ℂ) (δ : ℝ) : ℝ :=
  (KL N χ c + |Acoef N χ c|) * (1 + 1 / δ)

theorem Kd_nonneg {δ : ℝ} (hδ : 0 < δ) : 0 ≤ Kd N χ c δ := by
  unfold Kd; have := KL_nonneg (N := N) (χ := χ) (c := c); positivity

/-- `|famComb y| ≤ Kd · y^{1+δ}` for `y ≥ 1`. -/
theorem famComb_growth {δ : ℝ} (hδ : 0 < δ) : ∀ y, 1 ≤ y → |famComb N χ c y| ≤ Kd N χ c δ * y ^ (1 + δ) := by
  intro y hy
  have hy0 : 0 < y := by linarith
  have h := famComb_growth_log (N := N) (χ := χ) (c := c) hy
  have hl := one_add_log_le_rpow hy hδ
  have hK : 0 ≤ KL N χ c + |Acoef N χ c| := by have := KL_nonneg (N := N) (χ := χ) (c := c); positivity
  calc |famComb N χ c y| ≤ (KL N χ c + |Acoef N χ c|) * (1 + Real.log y) * y := h
    _ ≤ (KL N χ c + |Acoef N χ c|) * ((1 + 1 / δ) * y ^ δ) * y := by gcongr
    _ = Kd N χ c δ * y ^ (1 + δ) := by
        unfold Kd; rw [Real.rpow_add hy0, Real.rpow_one]; ring

/-- `|famComb y − famComb y′| ≤ Kd · max(y, y′)^δ |y − y′|` for `y, y′ ≥ 1`. -/
theorem famComb_lip_rpow {δ : ℝ} (hδ : 0 < δ) :
    ∀ y y', 1 ≤ y → 1 ≤ y' → |famComb N χ c y - famComb N χ c y'| ≤ Kd N χ c δ * (max y y') ^ δ * |y - y'| := by
  have key : ∀ y y', 1 ≤ y → y ≤ y' →
      |famComb N χ c y' - famComb N χ c y| ≤ Kd N χ c δ * y' ^ δ * (y' - y) := by
    intro y y' hy hyy
    have h := famComb_lip (N := N) (χ := χ) (c := c) hy hyy
    have hl := one_add_log_le_rpow (hy.trans hyy) hδ
    have hK := KL_nonneg (N := N) (χ := χ) (c := c)
    have hd : 0 ≤ y' - y := by linarith
    calc _ ≤ KL N χ c * (1 + Real.log y') * (y' - y) := h
      _ ≤ KL N χ c * ((1 + 1 / δ) * y' ^ δ) * (y' - y) := by gcongr
      _ ≤ Kd N χ c δ * y' ^ δ * (y' - y) := by
          unfold Kd
          have : 0 ≤ (1 + 1 / δ) * y' ^ δ * (y' - y) :=
            mul_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg (by linarith) _)) hd
          nlinarith [abs_nonneg (Acoef N χ c)]
  intro y y' hy hy'
  rcases le_total y y' with h | h
  · rw [max_eq_right h, abs_sub_comm (famComb N χ c y), abs_sub_comm y y', abs_of_nonneg (by linarith : 0 ≤ y' - y)]
    exact key y y' hy h
  · rw [max_eq_left h, abs_of_nonneg (by linarith : 0 ≤ y - y')]
    exact key y' y hy' h

theorem continuousOn_famComb : ContinuousOn (famComb N χ c) (Ici 1) :=
  (continuous_GintC abs_ccoef_le _ _).continuousOn.congr fun _ hx => (GintC_eq_famComb hx).symm

/-- The midpoint error of `famComb`, in the form `avg_transfer` takes. -/
theorem famComb_approx (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 4) : ∃ A : ℝ, 0 ≤ A ∧ ∀ (m : ℕ) (x : ℝ), 0 < m →
    1 ≤ x → |chebAverage m x (famComb N χ c) - chebInt (famComb N χ c) x|
      ≤ A * x ^ (1 + δ) * (m : ℝ) ^ (2 * δ) * (1 + Real.log m) / m :=
  ⟨20 * Kd N χ c δ, by have := Kd_nonneg (N := N) (χ := χ) (c := c) hδ0; positivity,
    fun m x hm hx => (cheb_approx_gen (famComb N χ c) (Kd_nonneg hδ0) hδ0.le hδ1 continuousOn_famComb
      (famComb_growth hδ0) (famComb_lip_rpow hδ0) hm hx).trans_eq (by ring)⟩

end Lipschitz

/-! ## The door for the Chebyshev-weighted average of the family -/

section W3

variable {ι : Type} [Fintype ι] [DecidableEq ι] {N : ι → ℕ} [∀ i, NeZero (N i)]
  {χ : (i : ι) → DirichletCharacter ℂ (N i)} {c : ι → ℂ}

omit [DecidableEq ι] in
theorem GintC_growth : ∀ y, 1 ≤ y →
    |GintC (ccoef N χ c) 1 (Acoef N χ c) y| ≤ Kd N χ c (1 / 4) * y ^ (5 / 4 : ℝ) := by
  intro y hy
  rw [GintC_eq_famComb hy]
  have := famComb_growth (N := N) (χ := χ) (c := c) (by norm_num : (0 : ℝ) < 1 / 4) y hy
  norm_num at this ⊢; exact this

/-- **The family door for the Chebyshev-weighted average.** Let `χᵢ ≠ 1`, let `Σᵢ cᵢ gChi(χᵢ, x)` be real for `x ≥ 1`, `0 ≤ θ < 1`, and let the
`L(χᵢ)` with `cᵢ ≠ 0` have no real zero in `(θ, 1)`. If for one sign `s₀` and every `ε > 0` there are `C, x₀` such that
every `x ≥ x₀` has some `m > 0` with `m ≥ x^{1−θ−ε}` and `s₀ · chebAverage m x famComb ≤ C x^{θ+ε}`, then `ζ(ρ) ≠ 0` at
every `ρ ≠ 1` with `Re ρ > θ` where the `L(χᵢ, ρ)` with `cᵢ ≠ 0` do not vanish. On the proof path it is the family door
asked only of `m` samples of `famComb`: the samples' average is within `x^{θ+ε}` of the integral average (Lipschitz
bound with constant `O(log x)`), whose transform is `W(s)` times that of `famComb` minus a part holomorphic left of
`3/2`. -/
theorem family_landau_c_w3 (hχ : ∀ i, χ i ≠ 1) (hIm : ∀ x : ℝ, 1 ≤ x → (∑ i, c i * gChi (χ i) x).im = 0)
    (s₀ : ℝ) (hs₀ : s₀ = 1 ∨ s₀ = -1) (θ : ℝ) (hθ0 : 0 ≤ θ) (_hθ1 : θ < 1)
    (hLreal : ∀ i, c i ≠ 0 → ∀ σ : ℝ, θ < σ → σ < 1 → LFunction (χ i) σ ≠ 0)
    (hbound : ∀ ε : ℝ, 0 < ε → ∃ C x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
      ∃ m : ℕ, 0 < m ∧ x ^ (1 - θ - ε) ≤ m ∧ s₀ * chebAverage m x (famComb N χ c) ≤ C * x ^ (θ + ε)) :
    ∀ ρ : ℂ, θ < ρ.re → ρ ≠ 1 → (∀ i, c i ≠ 0 → LFunction (χ i) ρ ≠ 0) → riemannZeta ρ ≠ 0 := by
  intro ρ hρ hρ1 hLρ
  rcases le_or_gt 1 ρ.re with h1 | h1
  · exact riemannZeta_ne_zero_of_one_le_re h1
  have hs0 : (s₀ : ℂ) ≠ 0 := by rcases hs₀ with h | h <;> simp [h]
  have hInt := avg_transfer (famComb N χ c) famComb_approx s₀ hs₀ θ hθ0 hbound
  set e : ℝ := θ + (ρ.re - θ) / 2 with he
  have he0 : 0 < e := by rw [he]; linarith
  have heρ : e < ρ.re := by rw [he]; linarith
  have hθe : θ < e := by rw [he]; linarith
  set f := GintC (ccoef N χ c) 1 (Acoef N χ c) with hf
  have hfc : Continuous f := continuous_GintC abs_ccoef_le _ _
  obtain ⟨C, X0, hC⟩ := hInt ((ρ.re - θ) / 2) (by linarith)
  have hb : ∃ C X0 : ℝ, ∀ x : ℝ, X0 ≤ x → s₀ * chebInt f x ≤ C * x ^ e :=
    ⟨C, max X0 1, fun x hx => by
      rw [chebInt_congr (fun y hy => GintC_eq_famComb hy) (le_trans (le_max_right _ _) hx)]
      exact hC x (le_trans (le_max_left _ _) hx)⟩
  obtain ⟨T, C', hTd, hTrel⟩ := cheb_landau hfc (Kd_nonneg (by norm_num)) GintC_growth (famPc N χ c) (famRc N χ c)
    (differentiable_famPc hχ) (differentiable_famRc hχ) 2 (fun z hz => famPc_mul_tailMellin hχ hIm hz) s₀ hs₀ e he0
    (by linarith) (fun t ht _ => famPc_real_ne_zero hχ he0.le
      (fun i hi σ hσ hσ1 => hLreal i hi σ (by linarith) hσ1) ht) hb
  set U : Set ℂ := {z : ℂ | e < z.re ∧ z.re < 21 / 16} with hU
  have hUo : IsOpen U :=
    (isOpen_lt continuous_const Complex.continuous_re).inter (isOpen_lt Complex.continuous_re continuous_const)
  have hρU : ρ ∈ U := ⟨heρ, by linarith⟩
  have hbne : ∀ z : ℂ, e < z.re → z - e ≠ 0 := by
    intro z hz h0; have := congrArg Complex.re h0; simp at this; linarith
  have hP : prodLc N χ c ρ ≠ 0 := Finset.prod_ne_zero_iff.2 fun i hi => hLρ i (mem_supp.1 hi)
  have hPc : Continuous (prodLc N χ c) := (differentiable_prodLc hχ).continuous
  set X : ℂ → ℂ := fun z => famNc N χ c z + ((Acoef N χ c : ℂ) * z - 1) * prodLc N χ c z with hX
  set q : ℂ → ℂ := fun z => ((s₀ : ℂ) * (z - e) * Wc z * X z
    - (z - 1) * z * prodLc N χ c z * ((C' : ℂ) + (s₀ : ℂ) * (z - e) * Ecor f z - (z - e) * T z))
      / ((s₀ : ℂ) * (z - e) * Wc z * prodLc N χ c z) with hq
  have hTc : ContinuousAt T ρ :=
    (hTd.differentiableAt ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds heρ)).continuousAt
  have hs32 : {z : ℂ | z.re < 3 / 2} ∈ 𝓝 ρ :=
    (isOpen_lt Complex.continuous_re continuous_const).mem_nhds (show ρ.re < 3 / 2 by linarith)
  have hWc : ContinuousAt Wc ρ := (differentiableOn_Wc.differentiableAt hs32).continuousAt
  have hEc : ContinuousAt (Ecor f) ρ :=
    ((differentiableOn_Ecor hfc (Kd_nonneg (by norm_num)) GintC_growth).differentiableAt hs32).continuousAt
  have hXc : ContinuousAt X ρ :=
    ((differentiable_famNc hχ).continuous.continuousAt).add
      (((continuousAt_const.mul continuousAt_id).sub continuousAt_const).mul hPc.continuousAt)
  have hden : (s₀ : ℂ) * (ρ - e) * Wc ρ * prodLc N χ c ρ ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hs0 (hbne ρ heρ)) (Wc_ne_zero (by linarith))) hP
  have hqc : ContinuousAt q ρ := by
    refine ContinuousAt.div ?_ (((continuousAt_const.mul (continuousAt_id.sub continuousAt_const)).mul hWc).mul
      hPc.continuousAt) hden
    exact (((continuousAt_const.mul (continuousAt_id.sub continuousAt_const)).mul hWc).mul hXc).sub
      ((((continuousAt_id.sub continuousAt_const).mul continuousAt_id).mul hPc.continuousAt).mul
        ((continuousAt_const.add ((continuousAt_const.mul (continuousAt_id.sub continuousAt_const)).mul hEc)).sub
          ((continuousAt_id.sub continuousAt_const).mul hTc)))
  have hPev : ∀ᶠ z in 𝓝 ρ, prodLc N χ c z ≠ 0 := hPc.continuousAt.eventually_ne hP
  have hode : ∀ᶠ z in 𝓝 ρ, deriv zetaReg z = q z * zetaReg z := by
    filter_upwards [hUo.mem_nhds hρU, hPev] with z hz hPz
    have he := hTrel z hz.1 hz.2
    have hdz : (s₀ : ℂ) * (z - e) * Wc z * prodLc N χ c z ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero hs0 (hbne z hz.1)) (Wc_ne_zero (by linarith [hz.2]))) hPz
    have hsm := sub_mul_famRc hχ hIm z
    unfold famFc at hsm
    unfold famPc at he
    simp only [hq]
    rw [div_mul_eq_mul_div, eq_div_iff hdz]
    linear_combination ((s₀ : ℂ) * (z - e) * Wc z) * hsm - (z - 1) * he
  intro hzero
  have hz0 : zetaReg ρ = 0 := by rw [zetaReg_of_ne hρ1, hzero, mul_zero]
  have hloc0 := eventually_eq_zero_of_deriv_eq_mul (differentiable_zetaReg.analyticAt ρ) hqc hode hz0
  have hall : Set.EqOn zetaReg 0 (Set.univ : Set ℂ) :=
    (differentiable_zetaReg.differentiableOn.analyticOnNhd isOpen_univ).eqOn_zero_of_preconnected_of_eventuallyEq_zero
      isPreconnected_univ (Set.mem_univ ρ) hloc0
  exact zetaReg_ne_zero_of_one_le_re (s := 2) (by norm_num) (hall (Set.mem_univ 2))

end W3

end RH.FamilyW3

#print axioms RH.FamilyW3.famComb_eq
#print axioms RH.FamilyW3.im_coeff_zero
#print axioms RH.FamilyW3.LSeries_ccoef
#print axioms RH.FamilyW3.famPc_mul_tailMellin
#print axioms RH.FamilyW3.family_landau_c
#print axioms RH.FamilyW3.famComb_lip
#print axioms RH.FamilyW3.famComb_lip_rpow
#print axioms RH.FamilyW3.famComb_growth
#print axioms RH.FamilyW3.famComb_approx
#print axioms RH.FamilyW3.family_landau_c_w3
