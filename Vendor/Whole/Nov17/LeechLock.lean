-- VENDORED from intake/raw/plans_2026-11-17/leech_lock/LeechLock.lean@7ced3b1bb (whole file, sealed as it is; source sha256 8b9a0bd21e4774054d0b94cd0d5106ecc54cec2e06e5252af7d4abc02f2604d2): only the import lines are mapped to the
-- build's modules.
-- Generator: scripts/seal_whole.py. Do not edit; regenerate.
/-
The Leech (691) and Barnes–Wall (3617) locks as a door onto Mathlib's `RiemannHypothesis` (hint H103).

For an even weight `k ≥ 4` and a level-one cusp form `f` of weight `k`, let `c = −2k/B_k` and let `Θ = E_k − c·f`
(Mathlib's normalised `E_k`, `q`-expansion `1 + c Σ σ_{k−1}(n) qⁿ`). Then `Θ` has coefficients `c (σ_{k−1}(n) − a_f(n))`
for `n ≥ 1`, and its `L`-series `Z = L(Θ, ·)` satisfies, on `ℂ ∖ {0, 1, k}`,
  `ζ(s) ζ(s − (k − 1)) = L(f, s) + Z(s)/c`.
At `k = 12`, `f = Δ`: `c = 65520/691`, `Θ = E₁₂ − (65520/691) Δ` is the Leech theta series (the unique level-one
weight-12 form with `q`-expansion `1 + 0·q + …`), `Z` the Leech Epstein zeta `Σ_{v ≠ 0} (|v|²/2)^{−s}`.
At `k = 16`, `f = E₄Δ`: `c = 16320/3617`, `Θ = E₁₆ − (16320/3617) E₄Δ` the theta series of the rootless `BW₃₂`.

Proved here, from Mathlib alone (`E_k`'s `q`-expansion, `Δ`, the `L`-function of a modular form and its
functional-equation pair, Hecke's bound inside `CuspForm.hasSum_L`):
* the coefficient identity, the Dirichlet-series identity for `Re s > k + 1` and its continuation to `ℂ ∖ {0, 1, k}`;
* `ζ(s − (k − 1)) ≠ 0` on `0 < Re s < 1`;
* the functional equation `Λ(f, k − s) = Λ(f, s)` when `4 ∣ k`;
* Lemma A: `L(f, s) ≠ 0` on `0 < Re s < 1`, given `L(f, w) ≠ 0` on `Re w > k − 1` (the Euler product's region);
* the door: `RH ⟺ the level set Z/L(f) = −c of the strip lies on Re s = ½` (given Lemma A's input), and
  `RH ⟺ the zero set of Z + c·L(f) in the strip lies on Re s = ½` (no hypothesis).
Named, not proved: `L(f, w) ≠ 0` for `Re w > k − 1` (Mordell's multiplicativity of the coefficients and the
absolutely convergent Euler product; not in Mathlib). That `Θ` is the theta series of the Leech lattice (of `BW₃₂`)
is the uniqueness theorem below plus the modularity of that lattice's theta series, which is not in Mathlib.
-/
import Mathlib
import Theorems.Thm_RH_riemann_hypothesis_of_zeta_ne_zero
import Theorems.Thm_Thermo47_leech_shells
import Theorems.Thm_RH_LadderRing_qExpansion_leech_first_four
import Theorems.Thm_RH_LadderRing_qExpansion_leech_coeff_values
import Theorems.Thm_RH_LadderRing_qExpansion_discriminant_coeff_tau
import Theorems.Thm_RH_LadderRing_tau_values

namespace RH.LeechLock

open Complex UpperHalfPlane ModularForm Filter Topology
open scoped MatrixGroups ArithmeticFunction.sigma Real

noncomputable section

/-! ## 1. The lock at one point -/

/-- If `z w = L + Z/c` with `c ≠ 0` and `w ≠ 0`, then `z = 0` exactly when `Z + c L = 0`. On the lock route: `z = ζ(s)`,
`w = ζ(s − (k − 1))`, the identity is the theta identity at `s`. -/
theorem zero_iff_lockSum {z w Lv Zv c : ℂ} (hc : c ≠ 0) (hw : w ≠ 0)
    (hid : z * w = Lv + Zv / c) : z = 0 ↔ Zv + c * Lv = 0 := by
  have h' : Zv + c * Lv = c * w * z := by
    rw [mul_assoc, mul_comm w z, hid]
    field_simp
    ring
  rw [h']
  constructor
  · intro h
    rw [h, mul_zero]
  · intro h
    exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero hc hw)

/-- Where `L ≠ 0`, `Z + c L = 0` is the ratio condition `Z/L = −c`. On the lock route: the passage from the lock's sum
form to the thesis's level set, at a point where Lemma A applies. -/
theorem lockSum_iff_ratio {Lv Zv c : ℂ} (hL : Lv ≠ 0) : Zv + c * Lv = 0 ↔ Zv / Lv = -c := by
  rw [div_eq_iff hL]
  constructor <;> intro h <;> linear_combination h

/-- With `c ≠ 0`, the ratio condition `Z/L = −c` gives `Z + c L = 0` with no condition on `L` (in Lean `Z/0 = 0`). On the
lock route: the level set lies inside the lock's zero set, so RH puts it on the line with no input. -/
theorem lockSum_of_ratio {Lv Zv c : ℂ} (hc : c ≠ 0) (h : Zv / Lv = -c) : Zv + c * Lv = 0 := by
  by_cases hL : Lv = 0
  · rw [hL, div_zero] at h
    exact absurd (neg_eq_zero.mp h.symm) hc
  · exact (lockSum_iff_ratio hL).mpr h

/-! ## 2. `ζ(s − (k − 1)) ≠ 0` in the strip -/

/-- For `k ≥ 2` and `0 < Re s < 1`, `ζ(s − (k − 1)) ≠ 0`: by the functional equation it is a nonzero multiple of
`ζ(k − s)` with `Re (k − s) > 1`, and `cos (π (k − s)/2) ≠ 0` because `k − s` has real part strictly between the integers
`k − 1` and `k`. On the lock route: the second factor of the photon product `ζ(s) ζ(s − (k − 1))` never vanishes in the
strip, so the lock's zeros are those of `ζ`. -/
theorem riemannZeta_shift_ne_zero {k : ℕ} (hk : 2 ≤ k) {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 1) :
    riemannZeta (s - ((k : ℂ) - 1)) ≠ 0 := by
  set u : ℂ := (k : ℂ) - s with hu
  have hure : u.re = k - s.re := by simp [hu]
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hu1 : 1 < u.re := by rw [hure]; linarith
  have hsu : s - ((k : ℂ) - 1) = 1 - u := by rw [hu]; ring
  have hneg : ∀ n : ℕ, u ≠ -n := by
    intro n h
    have := congrArg Complex.re h
    simp only [neg_re, natCast_re] at this
    have : (0 : ℝ) ≤ n := n.cast_nonneg
    linarith
  have hone : u ≠ 1 := by
    intro h
    have := congrArg Complex.re h
    simp only [one_re] at this
    linarith
  rw [hsu, riemannZeta_one_sub hneg hone]
  have h2pi : (2 * (π : ℂ)) ≠ 0 := mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)
  refine mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero ?_) ?_) ?_) ?_
  · rw [Ne, cpow_eq_zero_iff]
    exact fun h => h2pi h.1
  · exact Gamma_ne_zero_of_re_pos (by linarith)
  · intro hcos
    obtain ⟨m, hm⟩ := Complex.cos_eq_zero_iff.mp hcos
    have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
    have hmul : (π : ℂ) * (u - (2 * m + 1)) = 0 := by linear_combination 2 * hm
    have hum : u = 2 * m + 1 := by
      have := (mul_eq_zero.mp hmul).resolve_left hpi
      linear_combination this
    have hre : u.re = 2 * m + 1 := by rw [hum]; simp
    have ha : ((k : ℤ) : ℝ) - 1 < ((2 * m + 1 : ℤ) : ℝ) := by
      push_cast
      rw [← hre, hure]
      linarith
    have hb : ((2 * m + 1 : ℤ) : ℝ) < ((k : ℤ) : ℝ) := by
      push_cast
      rw [← hre, hure]
      linarith
    have ha' : (k : ℤ) - 1 < 2 * m + 1 := by exact_mod_cast ha
    have hb' : 2 * m + 1 < (k : ℤ) := by exact_mod_cast hb
    omega
  · exact riemannZeta_ne_zero_of_one_lt_re hu1

/-! ## 3. The weight-`k` objects -/

/-- The Bernoulli constant `−2k/B_k`, the coefficient of `σ_{k−1}(n) qⁿ` in Mathlib's normalised `E_k`
(`65520/691` at `k = 12`, `16320/3617` at `k = 16`). On the lock route: the lock's value, the photon's constant
`2/ζ(1 − k)`. -/
def lockConst (k : ℕ) : ℂ := -(2 * k / bernoulli k : ℂ)

variable {k : ℕ}

/-- `Θ = E_k − c·f`, `c = −2k/B_k`, as a level-one modular form of weight `k`. At `k = 12`, `f = Δ` it is the Leech theta
series; at `k = 16`, `f = E₄Δ` the theta series of `BW₃₂`. On the lock route: the lattice whose Epstein zeta is one side
of the lock. -/
def theta (hk : 3 ≤ k) (f : CuspForm 𝒮ℒ k) : ModularForm 𝒮ℒ k :=
  ModularForm.E hk - lockConst k • ModularFormClass.modularForm f

/-- `L(f, s)`, Mathlib's `L`-function of the cusp form `f` (without its `Γ`-factor). On the lock route: the matter side. -/
def Lf (hk : 3 ≤ k) (f : CuspForm 𝒮ℒ k) : ℂ → ℂ :=
  ModularForm.L (Γ := 𝒮ℒ) (k := k) (by omega) f

/-- `Z(s) = L(Θ, s)`, the `L`-function of `Θ = E_k − c·f`; for `Re s > k + 1` it is `Σ r(n) n^{−s}` with `r(n)` the
coefficients of `Θ` (the lattice's Epstein zeta in the normalisation `Σ_{v ≠ 0} (|v|²/2)^{−s}`). On the lock route:
the lattice side. -/
def Zθ (hk : 3 ≤ k) (f : CuspForm 𝒮ℒ k) : ℂ → ℂ :=
  ModularForm.L (Γ := 𝒮ℒ) (k := k) (by omega) (theta hk f)

/-- The `q`-coefficients of `Θ = E_k − c f`: `1` at `n = 0`, `c (σ_{k−1}(n) − a_f(n))` at `n ≥ 1`. On the lock route: the
coefficient identity `r(n) = c (σ_{k−1}(n) − a_f(n))` (at `k = 12`, `691 r(n) = 65520 (σ₁₁(n) − τ(n))`). -/
theorem theta_coeff (hk : 3 ≤ k) (hk2 : Even k) (f : CuspForm 𝒮ℒ k) (n : ℕ) :
    (qExpansion 1 (theta hk f)).coeff n =
      if n = 0 then 1 else lockConst k * ((σ (k - 1) n : ℂ) - (qExpansion 1 f).coeff n) := by
  have hfun : (⇑(theta hk f) : ℍ → ℂ) = ⇑(ModularForm.E hk) - ⇑(lockConst k • f) := rfl
  rw [hfun, ModularForm.qExpansion_sub one_pos one_mem_strictPeriods_SL (ModularForm.E hk)
    (lockConst k • f)]
  have hsm : (⇑(lockConst k • f) : ℍ → ℂ) = lockConst k • ⇑f := rfl
  rw [hsm, ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL, map_sub,
    PowerSeries.coeff_smul, EisensteinSeries.E_qExpansion_coeff hk hk2, smul_eq_mul]
  split_ifs with hn
  · subst hn
    rw [CuspFormClass.qExpansion_coeff_zero f one_pos one_mem_strictPeriods_SL, mul_zero, sub_zero]
  · unfold lockConst
    ring

/-! ## 4. The Dirichlet series -/

/-- `Σ σ_{k−1}(n) n^{−s} = ζ(s) ζ(s − (k − 1))` for `Re s > k`. On the lock route: the photon product as a
Dirichlet series. -/
theorem LSeriesHasSum_sigma (hk : 2 ≤ k) {s : ℂ} (hs : (k : ℝ) < s.re) :
    LSeriesHasSum (fun n => (σ (k - 1) n : ℂ)) s
      (riemannZeta s * riemannZeta (s - ((k : ℂ) - 1))) := by
  have hk1 : k - 1 ≠ 0 := by omega
  have hkc : ((k - 1 : ℕ) : ℂ) = (k : ℂ) - 1 := by push_cast [Nat.cast_sub (by omega : 1 ≤ k)]; ring
  have hkr : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by push_cast [Nat.cast_sub (by omega : 1 ≤ k)]; ring
  have hs1 : 1 < s.re := by
    have : (2 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hz : LSeriesHasSum (fun n => (ArithmeticFunction.zeta n : ℂ)) s (riemannZeta s) :=
    ArithmeticFunction.LSeriesHasSum_zeta hs1
  have hsum : LSeriesSummable (fun n : ℕ => (n : ℂ) ^ (k - 1)) s := by
    refine LSeriesSummable_of_le_const_mul_rpow (x := k) hs ⟨1, fun n _ => ?_⟩
    rw [one_mul, ← hkr, Real.rpow_natCast]
    simp
  have hpow : LSeries (fun n : ℕ => (n : ℂ) ^ (k - 1)) s = riemannZeta (s - ((k : ℂ) - 1)) := by
    have hs2 : 1 < (s - ((k : ℂ) - 1)).re := by
      simp only [sub_re, natCast_re, one_re]
      linarith
    rw [← LSeries_one_eq_riemannZeta hs2]
    unfold LSeries
    refine tsum_congr (fun n => ?_)
    rcases eq_or_ne n 0 with hn | hn
    · subst hn
      simp [LSeries.term_zero]
    · rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn, Pi.one_apply, ← hkc,
        Complex.cpow_sub _ _ (Nat.cast_ne_zero.mpr hn)]
      have hc : (n : ℂ) ^ ((k - 1 : ℕ) : ℂ) = (n : ℂ) ^ (k - 1) := Complex.cpow_natCast (n : ℂ) (k - 1)
      rw [hc]
      have h3 : (n : ℂ) ^ (k - 1) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hn)
      have h4 : (n : ℂ) ^ s ≠ 0 := by
        rw [Ne, Complex.cpow_eq_zero_iff]
        exact fun h => (Nat.cast_ne_zero.mpr hn) h.1
      field_simp
  have hc : LSeriesHasSum (fun n : ℕ => (n : ℂ) ^ (k - 1)) s (riemannZeta (s - ((k : ℂ) - 1))) := by
    have := hsum.LSeriesHasSum
    rwa [hpow] at this
  have hzc : (fun n => (ArithmeticFunction.zeta n : ℂ))
      = ⇑(↑ArithmeticFunction.zeta : ArithmeticFunction ℂ) := by
    funext n
    simp [ArithmeticFunction.natCoe_apply]
  have hpc : (fun n : ℕ => (n : ℂ) ^ (k - 1))
      = ⇑(↑(ArithmeticFunction.pow (k - 1)) : ArithmeticFunction ℂ) := by
    funext n
    simp [ArithmeticFunction.natCoe_apply, ArithmeticFunction.pow_apply, hk1]
  have hconv : LSeries.convolution (fun n => (ArithmeticFunction.zeta n : ℂ))
        (fun n : ℕ => (n : ℂ) ^ (k - 1)) = (fun n => (σ (k - 1) n : ℂ)) := by
    rw [hzc, hpc, ArithmeticFunction.coe_mul, ← ArithmeticFunction.natCoe_mul,
      ArithmeticFunction.zeta_mul_pow_eq_sigma]
    funext n
    simp [ArithmeticFunction.natCoe_apply]
  rw [← hconv]
  exact hz.convolution hc

/-- The `L`-series of a level-one form as a sum over its `q`-coefficients (strict width `1`), for `Re s > k + 1`. -/
theorem hasSum_L_levelOne (hk : 3 ≤ k) (g : ModularForm 𝒮ℒ k) {s : ℂ} (hs : (k : ℝ) + 1 < s.re) :
    HasSum (fun n : ℕ => (qExpansion 1 g).coeff n / (n : ℂ) ^ s)
      (ModularForm.L (Γ := 𝒮ℒ) (k := k) (by omega) g s) := by
  have hs' : (((k : ℤ) : ℝ)) + 1 < s.re := by push_cast; exact hs
  have h := ModularForm.hasSum_L (Γ := 𝒮ℒ) (k := k) (by omega) g (s := s) hs'
  simpa [Subgroup.strictWidthInfty_SL2Z] using h

/-- `L(f, s) = Σ a_f(n) n^{−s}` for a level-one cusp form, `Re s > k/2 + 1` (Hecke's bound). -/
theorem hasSum_Lf (hk : 3 ≤ k) (f : CuspForm 𝒮ℒ k) {s : ℂ} (hs : (k : ℝ) / 2 + 1 < s.re) :
    HasSum (fun n : ℕ => (qExpansion 1 f).coeff n / (n : ℂ) ^ s) (Lf hk f s) := by
  have hs' : (((k : ℤ) : ℝ)) / 2 + 1 < s.re := by push_cast; exact hs
  have h := CuspForm.hasSum_L (Γ := 𝒮ℒ) (k := k) (by omega) f (s := s) hs'
  unfold Lf
  simpa [Subgroup.strictWidthInfty_SL2Z] using h

/-- **The theta identity, `Re s > k + 1`.** `ζ(s) ζ(s − (k − 1)) = L(f, s) + Z(s)/c`, from the coefficient identity and
the three Dirichlet series. On the lock route: the lock where every series converges. -/
theorem lock_identity_right (hk : 3 ≤ k) (hk2 : Even k) (f : CuspForm 𝒮ℒ k) (hc : lockConst k ≠ 0)
    {s : ℂ} (hs : (k : ℝ) + 1 < s.re) :
    riemannZeta s * riemannZeta (s - ((k : ℂ) - 1)) = Lf hk f s + Zθ hk f s / lockConst k := by
  have hk3 : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hs0 : s ≠ 0 := by
    intro h
    rw [h, zero_re] at hs
    linarith
  have hθ := hasSum_L_levelOne hk (theta hk f) hs
  have hf := hasSum_Lf hk f (s := s) (by linarith)
  have hσ : HasSum (fun n => LSeries.term (fun n => (σ (k - 1) n : ℂ)) s n)
      (riemannZeta s * riemannZeta (s - ((k : ℂ) - 1))) :=
    LSeriesHasSum_sigma (k := k) (by omega) (s := s) (by linarith)
  have hcomb : HasSum (fun n : ℕ => lockConst k *
      (LSeries.term (fun n => (σ (k - 1) n : ℂ)) s n - (qExpansion 1 f).coeff n / (n : ℂ) ^ s))
      (lockConst k * (riemannZeta s * riemannZeta (s - ((k : ℂ) - 1)) - Lf hk f s)) :=
    HasSum.mul_left _ (HasSum.sub hσ hf)
  have hterm : (fun n : ℕ => (qExpansion 1 (theta hk f)).coeff n / (n : ℂ) ^ s) =
      (fun n : ℕ => lockConst k *
      (LSeries.term (fun n => (σ (k - 1) n : ℂ)) s n - (qExpansion 1 f).coeff n / (n : ℂ) ^ s)) := by
    funext n
    rcases eq_or_ne n 0 with hn | hn
    · subst hn
      simp only [Nat.cast_zero, zero_cpow hs0, div_zero, LSeries.term_zero, sub_self, mul_zero]
    · rw [theta_coeff hk hk2 f n, if_neg hn, LSeries.term_of_ne_zero hn]
      ring
  rw [hterm] at hθ
  have hZ : Zθ hk f s = lockConst k * (riemannZeta s * riemannZeta (s - ((k : ℂ) - 1)) - Lf hk f s) :=
    hθ.unique hcomb
  rw [hZ]
  field_simp
  ring

/-! ## 5. The continuation -/

/-- `Z = L(Θ, ·)` is differentiable off `0` and `k` (the poles of the completed `Λ(Θ, ·)`, from the constant term `1`). -/
theorem differentiableAt_Zθ (hk : 3 ≤ k) (f : CuspForm 𝒮ℒ k) {s : ℂ} (hs0 : s ≠ 0) (hsk : s ≠ k) :
    DifferentiableAt ℂ (Zθ hk f) s := by
  have hΛ : DifferentiableAt ℂ (ModularForm.weakFEPair (Γ := 𝒮ℒ) (k := k) (by omega) (theta hk f)).Λ s :=
    WeakFEPair.differentiableAt_Λ _ (Or.inl hs0) (Or.inl (by simpa using hsk))
  have hG : Differentiable ℂ (fun s : ℂ => 2 * (Gammaℂ s)⁻¹) := by fun_prop
  have : Zθ hk f = fun s => (ModularForm.weakFEPair (Γ := 𝒮ℒ) (k := k) (by omega) (theta hk f)).Λ s *
      (2 * (Gammaℂ s)⁻¹) := by
    funext s
    simp only [Zθ, ModularForm.L, ModularForm.Λ, div_eq_mul_inv]
  rw [this]
  exact hΛ.mul (hG s)

/-- **The theta identity on `ℂ ∖ {0, 1, k}`.** `ζ(s) ζ(s − (k − 1)) = L(f, s) + Z(s)/c`, continued from `Re s > k + 1` by
the identity theorem. On the lock route: the lock in the critical strip. -/
theorem lock_identity (hk : 3 ≤ k) (hk2 : Even k) (f : CuspForm 𝒮ℒ k) (hc : lockConst k ≠ 0)
    {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ 1) (hsk : s ≠ k) :
    riemannZeta s * riemannZeta (s - ((k : ℂ) - 1)) = Lf hk f s + Zθ hk f s / lockConst k := by
  set S : Set ℂ := {0, 1, (k : ℂ)} with hS
  have hSf : S.Finite := Set.toFinite _
  have hUo : IsOpen Sᶜ := hSf.isClosed.isOpen_compl
  have hUc : IsPreconnected Sᶜ :=
    (hSf.countable.isPathConnected_compl_of_one_lt_rank
      (by rw [Complex.rank_real_complex]; norm_num)).isConnected.isPreconnected
  have hmem : ∀ z ∈ Sᶜ, z ≠ 0 ∧ z ≠ 1 ∧ z ≠ (k : ℂ) := by
    intro z hz
    simpa [hS, not_or] using hz
  have hF : AnalyticOnNhd ℂ (fun s => riemannZeta s * riemannZeta (s - ((k : ℂ) - 1))) Sᶜ := by
    refine DifferentiableOn.analyticOnNhd (fun z hz => ?_) hUo
    obtain ⟨_, hz1, hzk⟩ := hmem z hz
    have hz' : z - ((k : ℂ) - 1) ≠ 1 := by
      intro h
      apply hzk
      linear_combination h
    exact ((differentiableAt_riemannZeta hz1).mul
      ((differentiableAt_riemannZeta hz').comp z (differentiableAt_id.sub_const _))).differentiableWithinAt
  have hG : AnalyticOnNhd ℂ (fun s => Lf hk f s + Zθ hk f s / lockConst k) Sᶜ := by
    refine DifferentiableOn.analyticOnNhd (fun z hz => ?_) hUo
    obtain ⟨hz0, _, hzk⟩ := hmem z hz
    have hL : DifferentiableAt ℂ (Lf hk f) z :=
      (CuspForm.differentiable_L (Γ := 𝒮ℒ) (k := k) (by omega) f) z
    exact (hL.add ((differentiableAt_Zθ hk f hz0 hzk).div_const _)).differentiableWithinAt
  have hz0 : ((k : ℂ) + 2) ∈ Sᶜ := by
    have hk3 : (3 : ℝ) ≤ k := by exact_mod_cast hk
    simp only [hS, Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
    · have := congrArg Complex.re h
      simp at this
      linarith
    · have := congrArg Complex.re h
      simp at this
      linarith
    · have := congrArg Complex.re h
      simp at this
  have hfreq : ∃ᶠ z in 𝓝[≠] ((k : ℂ) + 2),
      riemannZeta z * riemannZeta (z - ((k : ℂ) - 1)) = Lf hk f z + Zθ hk f z / lockConst k := by
    refine Filter.Eventually.frequently ?_
    have : ∀ᶠ z in 𝓝 ((k : ℂ) + 2), (k : ℝ) + 1 < z.re :=
      (Complex.continuous_re.tendsto _).eventually (lt_mem_nhds (by simp))
    exact Filter.Eventually.filter_mono nhdsWithin_le_nhds
      (this.mono fun z hz => lock_identity_right hk hk2 f hc hz)
  exact hF.eqOn_of_preconnected_of_frequently_eq hG hUc hz0 hfreq
    (show s ∈ Sᶜ by simp [hS, hs0, hs1, hsk])

/-! ## 6. The functional equation and Lemma A -/

/-- `Λ(f, k − s) = Λ(f, s)` for a level-one cusp form of weight `k ≡ 0 mod 4` (`f` is invariant under `S`, and the root
number `i^k` is `1`). On the lock route: the reflection that carries the strip into the Euler product's region. -/
theorem Lambda_reflect (hk : 3 ≤ k) (h4 : 4 ∣ k) (f : CuspForm 𝒮ℒ k) (s : ℂ) :
    ModularForm.Λ (Γ := 𝒮ℒ) (k := k) (by omega) f ((k : ℂ) - s) =
      ModularForm.Λ (Γ := 𝒮ℒ) (k := k) (by omega) f s := by
  set P := ModularForm.weakFEPair (Γ := 𝒮ℒ) (k := k) (by omega) f with hP
  have hFE := P.functional_equation s
  have hk' : ((P.k : ℝ) : ℂ) = (k : ℂ) := by simp [hP]
  have hε : P.ε = 1 := by
    obtain ⟨m, rfl⟩ := h4
    simp only [hP, ModularForm.weakFEPair_ε]
    rw [show ((4 * m : ℕ) : ℤ) = ((4 * m : ℕ) : ℤ) from rfl, zpow_natCast, pow_mul, Complex.I_pow_four,
      one_pow]
  have hstrong := CuspForm.isStrongFEPair (Γ := 𝒮ℒ) (k := k) (by omega) f
  have hsymm : P.symm.Λ = P.Λ := by
    rw [hstrong.symm_Λ_eq, hstrong.Λ_eq]
    congr 1
    funext t
    have hS : Matrix.SpecialLinearGroup.toGL
        ((Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ)) ModularGroup.S) ∈ 𝒮ℒ :=
      ⟨ModularGroup.S, rfl⟩
    simp only [ModularForm.weakFEPair_g, ModularForm.weakFEPair_f, ModularForm.coe_translate]
    rw [SlashInvariantForm.slash_action_eqn f _ hS]
  change P.Λ ((k : ℂ) - s) = P.Λ s
  rw [← hk', hFE, hε, one_smul, hsymm]

/-- `Γ_ℂ(s) ≠ 0` for `Re s > 0`. -/
theorem Gammaℂ_ne_zero_of_re_pos' {s : ℂ} (hs : 0 < s.re) : Gammaℂ s ≠ 0 := by
  rw [Gammaℂ_def]
  refine mul_ne_zero (mul_ne_zero two_ne_zero ?_) (Gamma_ne_zero_of_re_pos hs)
  rw [Ne, cpow_eq_zero_iff]
  exact fun h => (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)) h.1

/-- The input of Lemma A: `L(f, w) ≠ 0` for `Re w > k − 1`. Classical (Mordell's multiplicativity of the eigenform's
coefficients and the absolutely convergent Euler product, `a_f(n) = O(n^{k/2})` by Hecke); not in Mathlib. On the lock
route: the one hypothesis of the ratio form of the door, not RH-strength. -/
def EulerNonvanishing (hk : 3 ≤ k) (f : CuspForm 𝒮ℒ k) : Prop :=
  ∀ w : ℂ, (k : ℝ) - 1 < w.re → Lf hk f w ≠ 0

/-- **Lemma A.** For `4 ∣ k`, `L(f, s) ≠ 0` on `0 < Re s < 1`, given `L(f, w) ≠ 0` on `Re w > k − 1`: the functional
equation sends `s` to `k − s`, `Re (k − s) > k − 1`, and `Γ_ℂ` has no zero or pole at `Re s > 0`. On the lock route: the
matter side never vanishes in the strip, so the lock's sum form and its ratio form agree there. -/
theorem lemmaA (hk : 3 ≤ k) (h4 : 4 ∣ k) (f : CuspForm 𝒮ℒ k) (hE : EulerNonvanishing hk f)
    {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 1) : Lf hk f s ≠ 0 := by
  intro hL
  have hG : Gammaℂ s ≠ 0 := Gammaℂ_ne_zero_of_re_pos' h0
  have hΛ : ModularForm.Λ (Γ := 𝒮ℒ) (k := k) (by omega) f s = 0 := by
    have : ModularForm.Λ (Γ := 𝒮ℒ) (k := k) (by omega) f s * (2 / Gammaℂ s) = 0 := hL
    exact (mul_eq_zero.mp this).resolve_right (div_ne_zero two_ne_zero hG)
  have hw : (k : ℝ) - 1 < ((k : ℂ) - s).re := by
    simp only [sub_re, natCast_re]
    linarith
  apply hE _ hw
  show ModularForm.Λ (Γ := 𝒮ℒ) (k := k) (by omega) f ((k : ℂ) - s) * (2 / Gammaℂ ((k : ℂ) - s)) = 0
  rw [Lambda_reflect hk h4 f s, hΛ, zero_mul]

/-! ## 7. The door (any weight) -/

/-- The lock's zero set `Z + c L(f) = 0` in the strip lies on `Re s = ½`. On the lock route: RH, read on the two
global objects (the lattice's Epstein zeta and the cusp form's `L`-function). -/
def LockSumOnLine (hk : 3 ≤ k) (f : CuspForm 𝒮ℒ k) : Prop :=
  ∀ s : ℂ, 0 < s.re → s.re < 1 → Zθ hk f s + lockConst k * Lf hk f s = 0 → s.re = 1 / 2

/-- The level set `Z/L(f) = −c` in the strip lies on `Re s = ½` (the thesis's form of the lock). -/
def LockOnLine (hk : 3 ≤ k) (f : CuspForm 𝒮ℒ k) : Prop :=
  ∀ s : ℂ, 0 < s.re → s.re < 1 → Zθ hk f s / Lf hk f s = -lockConst k → s.re = 1 / 2

/-- In the strip, `ζ(s) = 0` exactly when `Z(s) + c L(f, s) = 0`. No hypothesis. -/
theorem zeta_eq_zero_iff_lockSum (hk : 3 ≤ k) (hk2 : Even k) (f : CuspForm 𝒮ℒ k) (hc : lockConst k ≠ 0)
    {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 1) :
    riemannZeta s = 0 ↔ Zθ hk f s + lockConst k * Lf hk f s = 0 := by
  have hs0 : s ≠ 0 := fun h => by rw [h, zero_re] at h0; exact lt_irrefl _ h0
  have hs1 : s ≠ 1 := fun h => by rw [h, one_re] at h1; exact lt_irrefl _ h1
  have hsk : s ≠ k := by
    intro h
    have := congrArg Complex.re h
    simp only [natCast_re] at this
    have : (3 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  exact zero_iff_lockSum hc (riemannZeta_shift_ne_zero (by omega) h0 h1)
    (lock_identity hk hk2 f hc hs0 hs1 hsk)

/-- In the strip, `ζ(s) = 0` exactly when `Z(s)/L(f, s) = −c`, given Lemma A's input. -/
theorem zeta_eq_zero_iff_lock (hk : 3 ≤ k) (hk2 : Even k) (h4 : 4 ∣ k) (f : CuspForm 𝒮ℒ k)
    (hc : lockConst k ≠ 0) (hE : EulerNonvanishing hk f) {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 1) :
    riemannZeta s = 0 ↔ Zθ hk f s / Lf hk f s = -lockConst k :=
  (zeta_eq_zero_iff_lockSum hk hk2 f hc h0 h1).trans (lockSum_iff_ratio (lemmaA hk h4 f hE h0 h1))

/-- **The door, sum form.** `RiemannHypothesis ↔ LockSumOnLine`, with no hypothesis; onto the sealed
`RH.riemann_hypothesis_of_zeta_ne_zero`. -/
theorem riemannHypothesis_iff_lockSum (hk : 3 ≤ k) (hk2 : Even k) (f : CuspForm 𝒮ℒ k)
    (hc : lockConst k ≠ 0) : RiemannHypothesis ↔ LockSumOnLine hk f := by
  constructor
  · intro hRH s h0 h1 hlock
    have hz : riemannZeta s = 0 := (zeta_eq_zero_iff_lockSum hk hk2 f hc h0 h1).mpr hlock
    refine hRH s hz ?_ ?_
    · rintro ⟨n, hn⟩
      have := congrArg Complex.re hn
      simp at this
      have : (0 : ℝ) ≤ n := n.cast_nonneg
      linarith
    · intro h
      rw [h, one_re] at h1
      exact lt_irrefl _ h1
  · intro hlock
    refine RH.riemann_hypothesis_of_zeta_ne_zero (fun s hs hz => ?_)
    by_cases h1 : s.re < 1
    · have h0 : 0 < s.re := by linarith
      have := hlock s h0 h1 ((zeta_eq_zero_iff_lockSum hk hk2 f hc h0 h1).mp hz)
      linarith
    · exact riemannZeta_ne_zero_of_one_le_re (not_lt.mp h1) hz

/-- **The door, ratio form, one direction with no hypothesis.** RH puts the level set `Z/L(f) = −c` of the strip on the
line. -/
theorem lock_of_riemannHypothesis (hk : 3 ≤ k) (hk2 : Even k) (f : CuspForm 𝒮ℒ k)
    (hc : lockConst k ≠ 0) (hRH : RiemannHypothesis) : LockOnLine hk f :=
  fun s h0 h1 h => (riemannHypothesis_iff_lockSum hk hk2 f hc).mp hRH s h0 h1 (lockSum_of_ratio hc h)

/-- **The door, ratio form.** Given Lemma A's input, the level set `Z/L(f) = −c` of the strip on the line gives RH. -/
theorem riemannHypothesis_of_lock (hk : 3 ≤ k) (hk2 : Even k) (h4 : 4 ∣ k) (f : CuspForm 𝒮ℒ k)
    (hc : lockConst k ≠ 0) (hE : EulerNonvanishing hk f) (hlock : LockOnLine hk f) : RiemannHypothesis :=
  (riemannHypothesis_iff_lockSum hk hk2 f hc).mpr fun s h0 h1 h =>
    hlock s h0 h1 ((lockSum_iff_ratio (lemmaA hk h4 f hE h0 h1)).mp h)

/-- **The door, ratio form, both directions** (given Lemma A's input). -/
theorem riemannHypothesis_iff_lock (hk : 3 ≤ k) (hk2 : Even k) (h4 : 4 ∣ k) (f : CuspForm 𝒮ℒ k)
    (hc : lockConst k ≠ 0) (hE : EulerNonvanishing hk f) : RiemannHypothesis ↔ LockOnLine hk f :=
  ⟨lock_of_riemannHypothesis hk hk2 f hc, riemannHypothesis_of_lock hk hk2 h4 f hc hE⟩

/-! ## 8. Uniqueness: `Θ` is the only form `1 + 0·q + …` -/

/-- A level-one modular form of weight `k < 24` whose `q⁰` and `q¹` coefficients vanish is zero: it is `Δ` times a form
of weight `k − 12 < 12` whose constant term is its `q¹` coefficient, hence a cusp form of weight below 12, hence zero.
On the lock route: what makes `Θ` the lattice's theta series (an even unimodular rootless lattice in dimension 24 or 32
has a theta series `1 + 0·q + …` of weight 12 or 16). -/
theorem eq_zero_of_coeff_zero_one {j : ℤ} (hj : j < 24) (g : ModularForm 𝒮ℒ j)
    (h0 : (qExpansion 1 g).coeff 0 = 0) (h1 : (qExpansion 1 g).coeff 1 = 0) : g = 0 := by
  set h := CuspForm.discriminantEquiv (toCuspForm g h0) with hh
  have hq := qExpansion_eq_qExpansion_discriminant_mul g h0
  have hΔ0 : (qExpansion 1 ModularForm.discriminant).coeff 0 = 0 :=
    CuspFormClass.qExpansion_coeff_zero CuspForm.discriminant one_pos one_mem_strictPeriods_SL
  have hh0 : (qExpansion 1 h).coeff 0 = 0 := by
    rw [hq, PowerSeries.coeff_mul, Finset.Nat.antidiagonal_succ] at h1
    simpa [hΔ0, discriminant_qExpansion_coeff_one] using h1
  have hzero : toCuspForm h hh0 = 0 :=
    (rank_zero_iff_forall_zero.mp (CuspForm.rank_eq_zero_of_weight_lt_twelve (by omega))) _
  have hfun : ∀ z, h z = 0 := fun z => by
    have := congrArg (fun F : CuspForm 𝒮ℒ (j - 12) => F z) hzero
    simpa using this
  ext z
  have := discriminant_mul_discriminantEquiv_apply (toCuspForm g h0) z
  rw [← hh, hfun z, mul_zero] at this
  simpa using this.symm

/-- For a cusp form `f` with `a_f(1) = 1` and `k < 24`, `Θ = E_k − c f` is the only level-one modular form of weight `k`
with `q`-expansion `1 + 0·q + …`. -/
theorem eq_theta_of_coeff (hk : 3 ≤ k) (hk2 : Even k) (hk24 : k < 24) (f : CuspForm 𝒮ℒ k)
    (hf1 : (qExpansion 1 f).coeff 1 = 1) (Θ : ModularForm 𝒮ℒ k)
    (h0 : (qExpansion 1 Θ).coeff 0 = 1) (h1 : (qExpansion 1 Θ).coeff 1 = 0) : Θ = theta hk f := by
  have hsub : qExpansion 1 ⇑(Θ - theta hk f) = qExpansion 1 Θ - qExpansion 1 (theta hk f) := by
    rw [show (⇑(Θ - theta hk f) : ℍ → ℂ) = ⇑Θ - ⇑(theta hk f) from rfl]
    exact ModularForm.qExpansion_sub one_pos one_mem_strictPeriods_SL Θ (theta hk f)
  have hσ1 : (σ (k - 1) 1 : ℂ) = 1 := by simp [ArithmeticFunction.sigma_apply]
  have hg := eq_zero_of_coeff_zero_one (j := k) (by omega) (Θ - theta hk f)
    (by rw [hsub, map_sub, h0, theta_coeff hk hk2 f 0, if_pos rfl, sub_self])
    (by rw [hsub, map_sub, h1, theta_coeff hk hk2 f 1, if_neg one_ne_zero, hσ1, hf1]; ring)
  exact sub_eq_zero.mp hg

/-! ## 9. Weight 12: the Leech lattice, `691` -/

/-- Ramanujan's `τ(n)`: the `n`-th `q`-coefficient of Mathlib's `Δ`. -/
def tau (n : ℕ) : ℂ := (qExpansion 1 CuspForm.discriminant).coeff n

theorem tau_one : tau 1 = 1 := discriminant_qExpansion_coeff_one

/-- `τ(n)` is the record's `tauc n` (from `σ₃` and `σ₅`) for `n < 12`: the sealed
`RH.LadderRing.qExpansion_discriminant_coeff_tau`. -/
theorem tau_eq_tauc {n : ℕ} (hn : n < 12) : tau n = (RH.LadderRing.tauc n : ℂ) :=
  RH.LadderRing.qExpansion_discriminant_coeff_tau n hn

theorem tauc_value (n : ℕ) (hn : n < 12) :
    RH.LadderRing.tauc n = ([0, 1, -24, 252, -1472, 4830, -6048, -16744, 84480, -113643, -115920,
      534612] : List ℤ).getD n 0 := by
  rw [← RH.LadderRing.tau_values]
  simp [RH.LadderRing.lst, List.getD_eq_getElem?_getD, hn]

theorem tau_two : tau 2 = -24 := by
  rw [tau_eq_tauc (by norm_num), tauc_value 2 (by norm_num)]
  norm_num

theorem tau_three : tau 3 = 252 := by
  rw [tau_eq_tauc (by norm_num), tauc_value 3 (by norm_num)]
  norm_num

theorem tau_four : tau 4 = -1472 := by
  rw [tau_eq_tauc (by norm_num), tauc_value 4 (by norm_num)]
  norm_num

theorem bernoulli_twelve : bernoulli 12 = -691 / 2730 := by decide +kernel

theorem lockConst_twelve : lockConst 12 = 65520 / 691 := by
  unfold lockConst
  rw [bernoulli_twelve]
  push_cast
  norm_num

/-- The Leech theta series `Θ_Λ = E₁₂ − (65520/691) Δ`. -/
abbrev ThetaLeech : ModularForm 𝒮ℒ 12 := theta (k := 12) (by norm_num) CuspForm.discriminant

/-- `L(s, Δ)`. -/
abbrev LDelta : ℂ → ℂ := Lf (k := 12) (by norm_num) CuspForm.discriminant

/-- `Z_Λ(s) = L(Θ_Λ, s)`, for `Re s > 13` equal to `Σ r_Λ(n) n^{−s}`, `r_Λ(n) = #{v ∈ Λ : |v|² = 2n}` once `Θ_Λ` is the
Leech theta series. -/
abbrev ZLeech : ℂ → ℂ := Zθ (k := 12) (by norm_num) CuspForm.discriminant

/-- `r_Λ(n) = (65520/691)(σ₁₁(n) − τ(n))` for `n ≥ 1`: the coefficient identity of the 691-lock. -/
theorem leech_coeff {n : ℕ} (hn : n ≠ 0) :
    (qExpansion 1 ThetaLeech).coeff n = 65520 / 691 * ((σ 11 n : ℂ) - tau n) := by
  rw [theta_coeff (by norm_num) (by decide) _ n, if_neg hn, lockConst_twelve]
  rfl

theorem leech_coeff_zero : (qExpansion 1 ThetaLeech).coeff 0 = 1 := by
  rw [theta_coeff (by norm_num) (by decide) _ 0, if_pos rfl]

/-- `r_Λ(1) = 0`: no roots. -/
theorem leech_coeff_one : (qExpansion 1 ThetaLeech).coeff 1 = 0 := by
  rw [leech_coeff one_ne_zero, tau_one]
  simp [ArithmeticFunction.sigma_apply]

/-- Thermo47's `sig` is `σ`. -/
theorem thermo47_sig_eq (j n : ℕ) : (Thermo47.sig j n : ℂ) = (σ j n : ℂ) := by
  rw [ArithmeticFunction.sigma_apply]
  rfl

/-- **The frozen Leech shells are the coefficients of `Θ_Λ`.** With Mathlib's `τ(2) = −24`, `τ(3) = 252`,
`τ(4) = −1472` (from `Δ = (E₄³ − E₆²)/1728`), the frozen `Thermo47.leech_shells` (`65520 (σ₁₁(n) − τ(n)) = 691 r_n`)
says that the `q¹ … q⁴` coefficients of `E₁₂ − (65520/691) Δ` are the Leech shell counts `0, 196560, 16773120,
398034000`. On the lock route: the coefficient identity joined to the sealed shell statement. -/
theorem leech_coeff_thermo47 :
    (qExpansion 1 ThetaLeech).coeff 1 = 0 ∧ (qExpansion 1 ThetaLeech).coeff 2 = 196560 ∧
      (qExpansion 1 ThetaLeech).coeff 3 = 16773120 ∧ (qExpansion 1 ThetaLeech).coeff 4 = 398034000 := by
  obtain ⟨_, h2, h3, h4⟩ := Thermo47.leech_shells
  have c2 : (65520 : ℂ) * ((σ 11 2 : ℂ) + 24) = 196560 * 691 := by
    rw [← thermo47_sig_eq]
    generalize Thermo47.sig 11 2 = a at h2 ⊢
    exact_mod_cast h2
  have c3 : (65520 : ℂ) * ((σ 11 3 : ℂ) - 252) = 16773120 * 691 := by
    rw [← thermo47_sig_eq]
    generalize Thermo47.sig 11 3 = a at h3 ⊢
    exact_mod_cast h3
  have c4 : (65520 : ℂ) * ((σ 11 4 : ℂ) + 1472) = 398034000 * 691 := by
    rw [← thermo47_sig_eq]
    generalize Thermo47.sig 11 4 = a at h4 ⊢
    exact_mod_cast h4
  refine ⟨leech_coeff_one, ?_, ?_, ?_⟩
  · rw [leech_coeff (by norm_num), tau_two]
    linear_combination c2 / 691
  · rw [leech_coeff (by norm_num), tau_three]
    linear_combination c3 / 691
  · rw [leech_coeff (by norm_num), tau_four]
    linear_combination c4 / 691

/-- Every level-one weight-12 modular form with `q`-expansion `1 + 0·q + …` is `Θ_Λ` (so the theta series of an even
unimodular rootless lattice in dimension 24, modular of weight 12, is `Θ_Λ`, and its Epstein zeta is `Z_Λ`). -/
theorem leech_theta_unique (Θ : ModularForm 𝒮ℒ 12) (h0 : (qExpansion 1 Θ).coeff 0 = 1)
    (h1 : (qExpansion 1 Θ).coeff 1 = 0) : Θ = ThetaLeech :=
  eq_theta_of_coeff (k := 12) (by norm_num) (by decide) (by norm_num) CuspForm.discriminant
    tau_one Θ h0 h1

/-- **The sealed Leech form is the lock's `Θ_Λ`.** `RH.LadderRing.leechForm = Θ_{E₈}³ − 720 Δ` (sealed, with
`q`-expansion `1 + 0·q + …`, `RH.LadderRing.qExpansion_leech_first_four`) equals `E₁₂ − (65520/691) Δ`. On the lock route:
the lattice side of the door is the record's Leech form, and `Z_Λ` its `L`-series. -/
theorem leechForm_eq_thetaLeech : RH.LadderRing.leechForm = ThetaLeech := by
  obtain ⟨h0, h1, _, _⟩ := RH.LadderRing.qExpansion_leech_first_four
  exact leech_theta_unique _ h0 h1

/-- `Z_Λ = L(leechForm, ·)`, the `L`-series of the sealed Leech form. -/
theorem ZLeech_eq_L_leechForm :
    ZLeech = ModularForm.L (Γ := 𝒮ℒ) (k := 12) (by norm_num) RH.LadderRing.leechForm := by
  rw [leechForm_eq_thetaLeech]
  rfl

/-- For `n < 12` the coefficients of `Θ_Λ` are the record's `leechc n` (sealed
`RH.LadderRing.qExpansion_leech_coeff_values`): `1, 0, 196560, 16773120, 398034000, …`. -/
theorem leech_coeff_leechc {n : ℕ} (hn : n < 12) :
    (qExpansion 1 ThetaLeech).coeff n = (RH.LadderRing.leechc n : ℂ) := by
  rw [← leechForm_eq_thetaLeech]
  exact RH.LadderRing.qExpansion_leech_coeff_values n hn

/-- Shell counts `r(n)` that are the `q`-coefficients of a level-one weight-12 modular form with `r(0) = 1`, `r(1) = 0`
are `(65520/691)(σ₁₁(n) − τ(n))`, and that form's `L`-series is `Z_Λ`. -/
theorem leech_shells (r : ℕ → ℂ) (Θ : ModularForm 𝒮ℒ 12) (hΘ : ∀ n, (qExpansion 1 Θ).coeff n = r n)
    (h0 : r 0 = 1) (h1 : r 1 = 0) :
    (∀ n, n ≠ 0 → r n = 65520 / 691 * ((σ 11 n : ℂ) - tau n)) ∧
      ModularForm.L (Γ := 𝒮ℒ) (k := 12) (by norm_num) Θ = ZLeech := by
  have hU := leech_theta_unique Θ (by rw [hΘ, h0]) (by rw [hΘ, h1])
  refine ⟨fun n hn => ?_, by rw [hU]; rfl⟩
  rw [← hΘ, hU, leech_coeff hn]

/-- `Λ(Δ, 12 − s) = Λ(Δ, s)`. -/
theorem LambdaDelta_reflect (s : ℂ) :
    ModularForm.Λ (Γ := 𝒮ℒ) (k := 12) (by norm_num) CuspForm.discriminant (12 - s) =
      ModularForm.Λ (Γ := 𝒮ℒ) (k := 12) (by norm_num) CuspForm.discriminant s := by
  have := Lambda_reflect (k := 12) (by norm_num) (by norm_num) CuspForm.discriminant s
  simpa using this

/-- **The 691-lock.** `ζ(s) ζ(s − 11) = L(s, Δ) + (691/65520) Z_Λ(s)` on `ℂ ∖ {0, 1, 12}`. -/
theorem leech_identity {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ 1) (hs12 : s ≠ 12) :
    riemannZeta s * riemannZeta (s - 11) = LDelta s + 691 / 65520 * ZLeech s := by
  have h := lock_identity (k := 12) (by norm_num) (by decide) CuspForm.discriminant
    (by rw [lockConst_twelve]; norm_num) hs0 hs1 (by exact_mod_cast hs12)
  rw [lockConst_twelve] at h
  have h11 : (((12 : ℕ) : ℂ) - 1) = 11 := by norm_num
  rw [h11] at h
  rw [h]
  ring

/-- Lemma A's input at weight 12: `L(w, Δ) ≠ 0` for `Re w > 11` (Mordell's multiplicativity of `τ` and the
Euler product `∏ (1 − τ(p) p^{−w} + p^{11 − 2w})^{−1}`, absolutely convergent there by Hecke's `τ(n) = O(n⁶)`). Not in
Mathlib; not RH-strength. -/
def DeltaEulerNonvanishing : Prop := ∀ w : ℂ, 11 < w.re → LDelta w ≠ 0

theorem eulerNonvanishing_twelve (hE : DeltaEulerNonvanishing) :
    EulerNonvanishing (k := 12) (by norm_num) CuspForm.discriminant :=
  fun w hw => hE w (by norm_num at hw; linarith)

/-- **Lemma A (thesis).** `L(s, Δ) ≠ 0` on `0 < Re s < 1`, given `L(w, Δ) ≠ 0` on `Re w > 11`. -/
theorem lemmaA_leech (hE : DeltaEulerNonvanishing) {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 1) :
    LDelta s ≠ 0 :=
  lemmaA (k := 12) (by norm_num) (by norm_num) CuspForm.discriminant (eulerNonvanishing_twelve hE) h0 h1

/-- The lock's zero set in the strip lies on the line: `Z_Λ(s) + (65520/691) L(s, Δ) = 0`, `0 < Re s < 1` ⇒
`Re s = ½`. -/
def LeechLockSumOnLine : Prop :=
  ∀ s : ℂ, 0 < s.re → s.re < 1 → ZLeech s + 65520 / 691 * LDelta s = 0 → s.re = 1 / 2

/-- The thesis's level set: `Z_Λ(s)/L(s, Δ) = −65520/691`, `0 < Re s < 1` ⇒ `Re s = ½`. -/
def LeechLockOnLine : Prop :=
  ∀ s : ℂ, 0 < s.re → s.re < 1 → ZLeech s / LDelta s = -(65520 / 691) → s.re = 1 / 2

theorem leechLockSumOnLine_iff :
    LeechLockSumOnLine ↔ LockSumOnLine (k := 12) (by norm_num) CuspForm.discriminant := by
  unfold LeechLockSumOnLine LockSumOnLine
  rw [lockConst_twelve]

theorem leechLockOnLine_iff :
    LeechLockOnLine ↔ LockOnLine (k := 12) (by norm_num) CuspForm.discriminant := by
  unfold LeechLockOnLine LockOnLine
  rw [lockConst_twelve]

/-- In the strip, `ζ(s) = 0 ⟺ Z_Λ(s)/L(s, Δ) = −65520/691`, given Lemma A's input. -/
theorem zeta_eq_zero_iff_leechLock (hE : DeltaEulerNonvanishing) {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 1) :
    riemannZeta s = 0 ↔ ZLeech s / LDelta s = -(65520 / 691) := by
  have := zeta_eq_zero_iff_lock (k := 12) (by norm_num) (by decide) (by norm_num) CuspForm.discriminant
    (by rw [lockConst_twelve]; norm_num) (eulerNonvanishing_twelve hE) h0 h1
  rwa [lockConst_twelve] at this

/-- **The Leech door, sum form, no hypothesis.** `RiemannHypothesis ↔ LeechLockSumOnLine`. -/
theorem riemannHypothesis_iff_leechLockSum : RiemannHypothesis ↔ LeechLockSumOnLine :=
  (riemannHypothesis_iff_lockSum (k := 12) (by norm_num) (by decide) CuspForm.discriminant
    (by rw [lockConst_twelve]; norm_num)).trans leechLockSumOnLine_iff.symm

/-- RH puts the 691 level set of the strip on the line. No hypothesis. -/
theorem leechLock_of_riemannHypothesis (hRH : RiemannHypothesis) : LeechLockOnLine :=
  leechLockOnLine_iff.mpr (lock_of_riemannHypothesis (k := 12) (by norm_num) (by decide)
    CuspForm.discriminant (by rw [lockConst_twelve]; norm_num) hRH)

/-- **The Leech door.** Given `L(w, Δ) ≠ 0` on `Re w > 11`, the 691 level set `Z_Λ/L(Δ) = −65520/691` of the strip on
the line gives RH. -/
theorem riemannHypothesis_of_leechLock (hE : DeltaEulerNonvanishing) (hlock : LeechLockOnLine) :
    RiemannHypothesis :=
  riemannHypothesis_of_lock (k := 12) (by norm_num) (by decide) (by norm_num) CuspForm.discriminant
    (by rw [lockConst_twelve]; norm_num) (eulerNonvanishing_twelve hE) (leechLockOnLine_iff.mp hlock)

/-- **The Leech door, both directions** (given `L(w, Δ) ≠ 0` on `Re w > 11`). -/
theorem riemannHypothesis_iff_leechLock (hE : DeltaEulerNonvanishing) :
    RiemannHypothesis ↔ LeechLockOnLine :=
  ⟨leechLock_of_riemannHypothesis, riemannHypothesis_of_leechLock hE⟩

/-! ## 10. Weight 16: the Barnes–Wall lattice `BW₃₂`, `3617` -/

/-- `f₁₆ = E₄ Δ`, the normalised cusp form of weight 16 and level one. -/
abbrev f16 : CuspForm 𝒮ℒ 16 := CuspForm.ofMulDiscriminant (k := 16) E₄

/-- `a_{f₁₆}(1) = 1`. -/
theorem f16_coeff_one : (qExpansion 1 f16).coeff 1 = 1 := by
  have hfun : (⇑f16 : ℍ → ℂ) = ⇑CuspForm.discriminant * ⇑(E₄ : ModularForm 𝒮ℒ (16 - 12)) := by
    funext z
    rfl
  have hΔ0 : (qExpansion 1 ModularForm.discriminant).coeff 0 = 0 :=
    CuspFormClass.qExpansion_coeff_zero CuspForm.discriminant one_pos one_mem_strictPeriods_SL
  have hE0 : (qExpansion 1 E₄).coeff 0 = 1 := EisensteinSeries.E_qExpansion_coeff_zero _ ⟨2, rfl⟩
  rw [hfun, ModularForm.qExpansion_mul_coe one_pos one_mem_strictPeriods_SL, PowerSeries.coeff_mul,
    Finset.Nat.antidiagonal_succ]
  simp [hΔ0, hE0, CuspForm.coe_discriminant, discriminant_qExpansion_coeff_one]

theorem bernoulli_sixteen : bernoulli 16 = -3617 / 510 := by decide +kernel

theorem lockConst_sixteen : lockConst 16 = 16320 / 3617 := by
  unfold lockConst
  rw [bernoulli_sixteen]
  push_cast
  norm_num

/-- The theta series of `BW₃₂`: `E₁₆ − (16320/3617) E₄Δ`. -/
abbrev ThetaBW : ModularForm 𝒮ℒ 16 := theta (k := 16) (by norm_num) f16

/-- `L(s, E₄Δ)`. -/
abbrev LF16 : ℂ → ℂ := Lf (k := 16) (by norm_num) f16

/-- `Z_BW(s) = L(Θ_BW, s)`, for `Re s > 17` equal to `Σ r_BW(n) n^{−s}`. -/
abbrev ZBW : ℂ → ℂ := Zθ (k := 16) (by norm_num) f16

/-- `r_BW(n) = (16320/3617)(σ₁₅(n) − a_{f₁₆}(n))` for `n ≥ 1`: the coefficient identity of the 3617-lock. -/
theorem bw_coeff {n : ℕ} (hn : n ≠ 0) :
    (qExpansion 1 ThetaBW).coeff n = 16320 / 3617 * ((σ 15 n : ℂ) - (qExpansion 1 f16).coeff n) := by
  rw [theta_coeff (by norm_num) (by decide) _ n, if_neg hn, lockConst_sixteen]

/-- `r_BW(1) = 0`: `BW₃₂` has no roots. -/
theorem bw_coeff_one : (qExpansion 1 ThetaBW).coeff 1 = 0 := by
  rw [bw_coeff one_ne_zero, f16_coeff_one]
  simp [ArithmeticFunction.sigma_apply]

/-- Every level-one weight-16 modular form with `q`-expansion `1 + 0·q + …` is `Θ_BW` (so the theta series of an even
unimodular rootless lattice in dimension 32 is `Θ_BW`). -/
theorem bw_theta_unique (Θ : ModularForm 𝒮ℒ 16) (h0 : (qExpansion 1 Θ).coeff 0 = 1)
    (h1 : (qExpansion 1 Θ).coeff 1 = 0) : Θ = ThetaBW :=
  eq_theta_of_coeff (k := 16) (by norm_num) (by decide) (by norm_num) f16 f16_coeff_one Θ h0 h1

/-- **The 3617-lock.** `ζ(s) ζ(s − 15) = L(s, E₄Δ) + (3617/16320) Z_BW(s)` on `ℂ ∖ {0, 1, 16}`. -/
theorem bw_identity {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ 1) (hs16 : s ≠ 16) :
    riemannZeta s * riemannZeta (s - 15) = LF16 s + 3617 / 16320 * ZBW s := by
  have h := lock_identity (k := 16) (by norm_num) (by decide) f16
    (by rw [lockConst_sixteen]; norm_num) hs0 hs1 (by exact_mod_cast hs16)
  rw [lockConst_sixteen] at h
  have h15 : (((16 : ℕ) : ℂ) - 1) = 15 := by norm_num
  rw [h15] at h
  rw [h]
  ring

/-- Lemma A's input at weight 16: `L(w, E₄Δ) ≠ 0` for `Re w > 15` (the Euler product of the Hecke eigenform `E₄Δ`).
Not in Mathlib; not RH-strength. -/
def F16EulerNonvanishing : Prop := ∀ w : ℂ, 15 < w.re → LF16 w ≠ 0

theorem eulerNonvanishing_sixteen (hE : F16EulerNonvanishing) :
    EulerNonvanishing (k := 16) (by norm_num) f16 :=
  fun w hw => hE w (by norm_num at hw; linarith)

/-- `L(s, E₄Δ) ≠ 0` on `0 < Re s < 1`, given `L(w, E₄Δ) ≠ 0` on `Re w > 15`. -/
theorem lemmaA_bw (hE : F16EulerNonvanishing) {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 1) : LF16 s ≠ 0 :=
  lemmaA (k := 16) (by norm_num) (by norm_num) f16 (eulerNonvanishing_sixteen hE) h0 h1

/-- The 3617 lock's zero set in the strip on the line. -/
def BWLockSumOnLine : Prop :=
  ∀ s : ℂ, 0 < s.re → s.re < 1 → ZBW s + 16320 / 3617 * LF16 s = 0 → s.re = 1 / 2

/-- The 3617 level set `Z_BW/L(E₄Δ) = −16320/3617` of the strip on the line. -/
def BWLockOnLine : Prop :=
  ∀ s : ℂ, 0 < s.re → s.re < 1 → ZBW s / LF16 s = -(16320 / 3617) → s.re = 1 / 2

theorem bwLockSumOnLine_iff : BWLockSumOnLine ↔ LockSumOnLine (k := 16) (by norm_num) f16 := by
  unfold BWLockSumOnLine LockSumOnLine
  rw [lockConst_sixteen]

theorem bwLockOnLine_iff : BWLockOnLine ↔ LockOnLine (k := 16) (by norm_num) f16 := by
  unfold BWLockOnLine LockOnLine
  rw [lockConst_sixteen]

/-- **The BW₃₂ door, sum form, no hypothesis.** -/
theorem riemannHypothesis_iff_bwLockSum : RiemannHypothesis ↔ BWLockSumOnLine :=
  (riemannHypothesis_iff_lockSum (k := 16) (by norm_num) (by decide) f16
    (by rw [lockConst_sixteen]; norm_num)).trans bwLockSumOnLine_iff.symm

/-- **The BW₃₂ door** (given `L(w, E₄Δ) ≠ 0` on `Re w > 15`). -/
theorem riemannHypothesis_iff_bwLock (hE : F16EulerNonvanishing) : RiemannHypothesis ↔ BWLockOnLine :=
  (riemannHypothesis_iff_lock (k := 16) (by norm_num) (by decide) (by norm_num) f16
    (by rw [lockConst_sixteen]; norm_num) (eulerNonvanishing_sixteen hE)).trans bwLockOnLine_iff.symm

end

end RH.LeechLock

#print axioms RH.LeechLock.zero_iff_lockSum
#print axioms RH.LeechLock.lockSum_iff_ratio
#print axioms RH.LeechLock.lockSum_of_ratio
#print axioms RH.LeechLock.riemannZeta_shift_ne_zero
#print axioms RH.LeechLock.theta_coeff
#print axioms RH.LeechLock.LSeriesHasSum_sigma
#print axioms RH.LeechLock.hasSum_L_levelOne
#print axioms RH.LeechLock.hasSum_Lf
#print axioms RH.LeechLock.lock_identity_right
#print axioms RH.LeechLock.differentiableAt_Zθ
#print axioms RH.LeechLock.lock_identity
#print axioms RH.LeechLock.Lambda_reflect
#print axioms RH.LeechLock.Gammaℂ_ne_zero_of_re_pos'
#print axioms RH.LeechLock.lemmaA
#print axioms RH.LeechLock.zeta_eq_zero_iff_lockSum
#print axioms RH.LeechLock.zeta_eq_zero_iff_lock
#print axioms RH.LeechLock.riemannHypothesis_iff_lockSum
#print axioms RH.LeechLock.lock_of_riemannHypothesis
#print axioms RH.LeechLock.riemannHypothesis_of_lock
#print axioms RH.LeechLock.riemannHypothesis_iff_lock
#print axioms RH.LeechLock.eq_zero_of_coeff_zero_one
#print axioms RH.LeechLock.eq_theta_of_coeff
#print axioms RH.LeechLock.tau_one
#print axioms RH.LeechLock.tau_eq_tauc
#print axioms RH.LeechLock.tauc_value
#print axioms RH.LeechLock.tau_two
#print axioms RH.LeechLock.tau_three
#print axioms RH.LeechLock.tau_four
#print axioms RH.LeechLock.bernoulli_twelve
#print axioms RH.LeechLock.lockConst_twelve
#print axioms RH.LeechLock.leech_coeff
#print axioms RH.LeechLock.leech_coeff_zero
#print axioms RH.LeechLock.leech_coeff_one
#print axioms RH.LeechLock.thermo47_sig_eq
#print axioms RH.LeechLock.leech_coeff_thermo47
#print axioms RH.LeechLock.leech_theta_unique
#print axioms RH.LeechLock.leechForm_eq_thetaLeech
#print axioms RH.LeechLock.ZLeech_eq_L_leechForm
#print axioms RH.LeechLock.leech_coeff_leechc
#print axioms RH.LeechLock.leech_shells
#print axioms RH.LeechLock.LambdaDelta_reflect
#print axioms RH.LeechLock.leech_identity
#print axioms RH.LeechLock.eulerNonvanishing_twelve
#print axioms RH.LeechLock.lemmaA_leech
#print axioms RH.LeechLock.leechLockSumOnLine_iff
#print axioms RH.LeechLock.leechLockOnLine_iff
#print axioms RH.LeechLock.zeta_eq_zero_iff_leechLock
#print axioms RH.LeechLock.riemannHypothesis_iff_leechLockSum
#print axioms RH.LeechLock.leechLock_of_riemannHypothesis
#print axioms RH.LeechLock.riemannHypothesis_of_leechLock
#print axioms RH.LeechLock.riemannHypothesis_iff_leechLock
#print axioms RH.LeechLock.f16_coeff_one
#print axioms RH.LeechLock.bernoulli_sixteen
#print axioms RH.LeechLock.lockConst_sixteen
#print axioms RH.LeechLock.bw_coeff
#print axioms RH.LeechLock.bw_coeff_one
#print axioms RH.LeechLock.bw_theta_unique
#print axioms RH.LeechLock.bw_identity
#print axioms RH.LeechLock.eulerNonvanishing_sixteen
#print axioms RH.LeechLock.lemmaA_bw
#print axioms RH.LeechLock.bwLockSumOnLine_iff
#print axioms RH.LeechLock.bwLockOnLine_iff
#print axioms RH.LeechLock.riemannHypothesis_iff_bwLockSum
#print axioms RH.LeechLock.riemannHypothesis_iff_bwLock
