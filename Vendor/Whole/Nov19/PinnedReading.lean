-- VENDORED from intake/raw/plans_2026-11-19/heat_step/PinnedReading.lean@74791e3a9 (whole file, sealed as it is; source sha256 057b0858ebd86b0c6ff3bdfade772fc3a30d155b8d3412a0eced90785e06646c): only the import lines are mapped to the
-- build's modules.
-- Generator: scripts/seal_whole.py. Do not edit; regenerate.
import Mathlib
import Vendor.Whole.Nov19.PinnedLatch
import Vendor.Whole.Nov11.BornFloor
import Theorems.Thm_RH_BrandtTower_T_photon
import Theorems.Thm_RH_BrandtTower_ip_self_eq_re
import Theorems.Thm_RH_BrandtTower_ip_self_im
import Theorems.Thm_RH_BrandtTower_ip_self_re_nonneg
import Theorems.Thm_RH_BrandtTower_ip_eq_inner
import Theorems.Thm_RH_BrandtTower_ip_photon_mulVec_cusp
import Theorems.Thm_RH_BrandtTower_cusp_norm_bound
import Theorems.Thm_RH_BrandtTower_ip_mulVec_left
import Theorems.Thm_RH_BrandtTower_ip_smul_left
import Theorems.Thm_RH_BrandtTower_ip_smul_right
import Theorems.Thm_RH_BrandtTower_ip_sub_right
import Theorems.Thm_RH_BrandtTower_ip_photon_photon
import Theorems.Thm_RH_BrandtTower_mass_pos

/-!
# The finite side of the one-prime door, in Lean

Two statements the record had as a quick test and as an argument by hand.

**Stein.** On a Brandt tower, at a prime `q` prime to the level, a function `G` on the cusp space that is bounded by a
multiple of the norm and whose `T_q`-deficit `4q · G(x) − G(T_q x)` is at least `c > 0` times the norm is nonnegative
(`stein_cusp_nonneg`): the finite counterpart of `RamanujanAt q ⇒ RH`, proved the same way, by iterating the Hecke step.

**The Satake reading.** A pinned map sends each Hecke eigenfunction `cos(τ ·)` to a cusp eigenvector of `T_q` with
eigenvalue `2√q cos(τ log q)` or to zero (`pinned_reads_satake`): it sees `τ` only where that number is a cusp eigenvalue
`μ`, at `τ log q = ±θ + 2πk` with `θ` the record's `RH.BornFloor.satakeAngle q μ` (`pinned_reads_at_satakeAngle`). It sends the pole's eigenfunction `cosh(·/2)` (eigenvalue `q + 1`) into the photon line
(`pinned_reads_pole`). In the zero's coordinate `ρ = ½ + i z` the eigenvalue is the pair `q^ρ + q^{1−ρ}`
(`heckePair_line`): a real value within the Ramanujan bound puts `ρ` on the line (`satake_on_line`), and the photon's value
`q + 1` at a real `ρ` puts it at the pole, `ρ = 0` or `1` (`photon_point_iff`).
-/

set_option autoImplicit false
noncomputable section

namespace RH.PinnedReading

open Matrix RH.BrandtTower RH.PinnedLatch RH.BoundGivesHeat

/-! ### Norms on the cusp space -/

lemma ip_self_re_eq_norm_sq {p : ℕ} (B : RH.BrandtTower p) (x : Fin B.H → ℂ) :
    (B.ip x x).re = ‖B.toE x‖ ^ 2 := by
  rw [B.ip_eq_inner, ← inner_self_eq_norm_sq (𝕜 := ℂ)]
  rfl

lemma T_cusp_sq_le {p : ℕ} (B : RH.BrandtTower p) {q : ℕ} (hq : q.Prime) (hcop : Nat.Coprime q p)
    (x : Fin B.H → ℂ) (hx : B.ip (photon B.H) x = 0) :
    (B.ip (B.T q *ᵥ x) (B.T q *ᵥ x)).re ≤ 4 * q * (B.ip x x).re := by
  have h := B.cusp_norm_bound q hq.pos hcop x hx
  rw [Nat.Prime.divisors hq, Finset.card_pair hq.one_lt.ne] at h
  rw [ip_self_re_eq_norm_sq, ip_self_re_eq_norm_sq]
  have h0 : 0 ≤ ‖B.toE (B.T q *ᵥ x)‖ := norm_nonneg _
  have hs : Real.sqrt q ^ 2 = q := Real.sq_sqrt (Nat.cast_nonneg q)
  have := pow_le_pow_left₀ h0 h 2
  calc ‖B.toE (B.T q *ᵥ x)‖ ^ 2 ≤ ((2 : ℕ) * Real.sqrt q * ‖B.toE x‖) ^ 2 := this
    _ = 4 * q * ‖B.toE x‖ ^ 2 := by push_cast; rw [mul_pow, mul_pow, hs]; ring

lemma T_pow_cusp {p : ℕ} (B : RH.BrandtTower p) {q : ℕ} (hcop : Nat.Coprime q p)
    (w : Fin B.H → ℂ) (hw : B.ip (photon B.H) w = 0) (j : ℕ) :
    B.ip (photon B.H) ((B.T q ^ j) *ᵥ w) = 0 := by
  induction j with
  | zero => simpa using hw
  | succ j ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec]
    exact B.ip_photon_mulVec_cusp q hcop _ ih

/-! ### Stein -/

/-- **The Stein lemma on a Brandt tower.** At a prime `q` prime to the level, let `G` be a real function on vectors with
`|G x| ≤ K · ‖x‖²` and `c · ‖x‖² ≤ 4q · G(x) − G(T_q x)` on the cusp space, `c > 0`. Then `G ≥ 0` on the cusp space.
Proof path: the finite counterpart of the one-prime door; with Ramanujan, a positive `T_q`-deficit forces positivity off
the photon (the Hodge shape), by iterating `T_q` and summing the deficits. -/
theorem stein_cusp_nonneg {p : ℕ} (B : RH.BrandtTower p) {q : ℕ} (hq : q.Prime) (hcop : Nat.Coprime q p)
    (G : (Fin B.H → ℂ) → ℝ) {c K : ℝ} (hc : 0 < c)
    (hdef : ∀ x, B.ip (photon B.H) x = 0 → c * (B.ip x x).re ≤ 4 * q * G x - G (B.T q *ᵥ x))
    (hK : ∀ x, B.ip (photon B.H) x = 0 → |G x| ≤ K * (B.ip x x).re)
    (w : Fin B.H → ℂ) (hw : B.ip (photon B.H) w = 0) : 0 ≤ G w := by
  set r : ℝ := 4 * q with hr
  have hr0 : 0 < r := by rw [hr]; have := hq.pos; positivity
  set x : ℕ → Fin B.H → ℂ := fun j => (B.T q ^ j) *ᵥ w with hx
  have hxc : ∀ j, B.ip (photon B.H) (x j) = 0 := fun j => T_pow_cusp B hcop w hw j
  have hxs : ∀ j, x (j + 1) = B.T q *ᵥ x j := fun j => by
    simp only [hx]; rw [pow_succ', ← Matrix.mulVec_mulVec]
  set N : ℕ → ℝ := fun j => (B.ip (x j) (x j)).re with hN
  have hN0 : ∀ j, 0 ≤ N j := fun j => B.ip_self_re_nonneg _
  set a : ℕ → ℝ := fun j => N j / r ^ j with ha
  have ha0 : ∀ j, 0 ≤ a j := fun j => div_nonneg (hN0 j) (pow_nonneg hr0.le j)
  have hanti : Antitone a := by
    refine antitone_nat_of_succ_le fun j => ?_
    have h1 : N (j + 1) ≤ r * N j := by
      simp only [hN]; rw [hxs]; exact T_cusp_sq_le B hq hcop _ (hxc j)
    simp only [ha]
    rw [div_le_div_iff₀ (pow_pos hr0 _) (pow_pos hr0 _), pow_succ]
    nlinarith [pow_pos hr0 j]
  -- the iterated deficit
  have hiter : ∀ k, G (x k) / r ^ k + c / r * ∑ j ∈ Finset.range k, a j ≤ G w := by
    intro k
    induction k with
    | zero => simp [hx]
    | succ k ih =>
      have hd := hdef (x k) (hxc k)
      rw [← hxs] at hd
      rw [Finset.sum_range_succ]
      have hpk : 0 < r ^ k := pow_pos hr0 k
      have e : G (x (k + 1)) / r ^ (k + 1) + c / r * a k ≤ G (x k) / r ^ k := by
        simp only [ha]
        have : G (x (k + 1)) + c * N k ≤ r * G (x k) := by simp only [hN]; linarith
        have e1 : G (x (k + 1)) / r ^ (k + 1) + c / r * (N k / r ^ k)
            = (G (x (k + 1)) + c * N k) / (r ^ k * r) := by
          rw [pow_succ]; field_simp
        rw [e1, div_le_div_iff₀ (by positivity) hpk]
        nlinarith [mul_le_mul_of_nonneg_right this hpk.le]
      nlinarith
  -- a step count past K r / c
  set k := ⌈K * r / c⌉₊ with hk
  have h1 := hiter k
  have hGk : -(K * a k) ≤ G (x k) / r ^ k := by
    have := hK (x k) (hxc k)
    have hb : -(K * N k) ≤ G (x k) := by have := neg_abs_le (G (x k)); linarith
    simp only [ha]
    rw [le_div_iff₀ (pow_pos hr0 k)]
    have e : -(K * (N k / r ^ k)) * r ^ k = -(K * N k) := by field_simp
    linarith
  have hsum : (k : ℝ) * a k ≤ ∑ j ∈ Finset.range k, a j := by
    have := Finset.card_nsmul_le_sum (Finset.range k) a (a k) fun j hj => hanti (Finset.mem_range.mp hj).le
    simpa [nsmul_eq_mul] using this
  have hkK : K ≤ c / r * k := by
    have := Nat.le_ceil (K * r / c)
    rw [← hk] at this
    rw [div_mul_eq_mul_div, le_div_iff₀ hr0]
    have := mul_le_mul_of_nonneg_left this hc.le
    rw [mul_div_cancel₀ _ hc.ne'] at this
    linarith
  have hfin : 0 ≤ a k * (c / r * k - K) := mul_nonneg (ha0 k) (by linarith)
  nlinarith [mul_le_mul_of_nonneg_left hsum (by positivity : (0 : ℝ) ≤ c / r)]

/-! ### The Hecke eigenfunctions -/

/-- `T_q cos(τ ·) = 2√q cos(τ log q) · cos(τ ·)`. -/
lemma heckeL_cos (q : ℕ) (τ : ℝ) :
    heckeL q (fun w => Real.cos (τ * w)) = (2 * Real.sqrt q * Real.cos (τ * Real.log q)) • fun w => Real.cos (τ * w) := by
  funext w
  show Real.sqrt q * (Real.cos (τ * (w + Real.log q)) + Real.cos (τ * (w - Real.log q))) = _
  rw [show τ * (w + Real.log q) = τ * w + τ * Real.log q by ring,
    show τ * (w - Real.log q) = τ * w - τ * Real.log q by ring, Real.cos_add, Real.cos_sub, Pi.smul_apply, smul_eq_mul]
  ring

lemma exp_half_log {q : ℕ} (hq : 0 < q) : Real.exp (Real.log q / 2) = Real.sqrt q := by
  rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (by exact_mod_cast hq)]
  ring_nf

/-- `T_q cosh(·/2) = (q + 1) · cosh(·/2)`: the pole's eigenfunction has the photon's eigenvalue. -/
lemma heckeL_cosh_half {q : ℕ} (hq : 0 < q) :
    heckeL q (fun w => Real.cosh (w / 2)) = ((q : ℝ) + 1) • fun w => Real.cosh (w / 2) := by
  have hs := exp_half_log hq
  have hs0 : 0 < Real.sqrt q := Real.sqrt_pos.mpr (by exact_mod_cast hq)
  have hss : Real.sqrt q * Real.sqrt q = q := Real.mul_self_sqrt (Nat.cast_nonneg q)
  have hch : 2 * Real.cosh (Real.log q / 2) = Real.sqrt q + 1 / Real.sqrt q := by
    rw [Real.cosh_eq, Real.exp_neg, hs]; field_simp
  funext w
  show Real.sqrt q * (Real.cosh ((w + Real.log q) / 2) + Real.cosh ((w - Real.log q) / 2)) = _
  rw [add_div, sub_div, Real.cosh_add, Real.cosh_sub, Pi.smul_apply, smul_eq_mul]
  have : Real.sqrt q * (2 * Real.cosh (Real.log q / 2)) = q + 1 := by
    rw [hch, mul_add, hss, mul_one_div_cancel hs0.ne']
  linear_combination Real.cosh (w / 2) * this

/-! ### The Satake reading -/

/-- A pinned map sends an eigenfunction of the Hecke step to an eigenvector of `T q` with the same eigenvalue. -/
lemma pinned_eigen {p : ℕ} {B : RH.BrandtTower p} {q : ℕ} (P : Pinned B q) (f : ℝ → ℝ) (μ : ℝ)
    (hf : heckeL q f = μ • f) : B.T q *ᵥ P.Φ f = (μ : ℂ) • P.Φ f := by
  rw [← P.intertwine, hf, map_smul]
  funext i
  simp [Complex.real_smul]

/-- An eigenvector of `T q` whose eigenvalue is not the photon's `q + 1` is a cusp vector. -/
lemma eigen_cusp {p : ℕ} (B : RH.BrandtTower p) {q : ℕ} (hq : q.Prime) (hcop : Nat.Coprime q p)
    (y : Fin B.H → ℂ) (μ : ℂ) (hy : B.T q *ᵥ y = μ • y) (hμ : μ ≠ (q : ℂ) + 1) :
    B.ip (photon B.H) y = 0 := by
  have h1 : B.ip (photon B.H) (B.T q *ᵥ y) = ((q : ℂ) + 1) * B.ip (photon B.H) y := by
    rw [← B.ip_mulVec_left, B.T_photon q hq hcop, B.ip_smul_left]
    simp
  rw [hy, B.ip_smul_right] at h1
  have h2 : (μ - ((q : ℂ) + 1)) * B.ip (photon B.H) y = 0 := by rw [sub_mul, h1, sub_self]
  exact (mul_eq_zero.mp h2).resolve_left (sub_ne_zero.mpr hμ)

/-- A nonzero cusp eigenvector of `T q` with a real eigenvalue `μ` has `|μ| ≤ 2√q`: the tower's Ramanujan field. -/
lemma eigen_le {p : ℕ} (B : RH.BrandtTower p) {q : ℕ} (hq : q.Prime) (hcop : Nat.Coprime q p)
    (y : Fin B.H → ℂ) (hy0 : y ≠ 0) (hc : B.ip (photon B.H) y = 0) (μ : ℝ) (hy : B.T q *ᵥ y = (μ : ℂ) • y) :
    |μ| ≤ 2 * Real.sqrt q := by
  have hram := B.ramanujan q hq hcop y hc
  have hip : B.ip y y = ((B.ip y y).re : ℂ) := Complex.ext (by simp) (by simp [B.ip_self_im])
  have hpos : 0 < (B.ip y y).re := by
    rw [B.ip_self_eq_re, Complex.ofReal_re]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hy0
    refine lt_of_lt_of_le ?_ (Finset.single_le_sum (fun j _ => by
      have := (B.weight_pos j).le; positivity) (Finset.mem_univ i))
    have := B.weight_pos i
    have : 0 < ‖y i‖ := norm_pos_iff.mpr hi
    positivity
  have e : RH.BrandtTower.eip B.weight y (B.T q *ᵥ y) = (μ : ℂ) * B.ip y y := by
    rw [hy]; exact B.ip_smul_right _ _ _
  rw [e, norm_mul, hip, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos hpos] at hram
  change |μ| * (B.ip y y).re ≤ 2 * Real.sqrt q * (B.ip y y).re at hram
  exact le_of_mul_le_mul_right hram hpos

lemma two_sqrt_lt_succ {q : ℕ} (hq : q.Prime) : 2 * Real.sqrt q < (q : ℝ) + 1 := by
  have hs := Real.sq_sqrt (Nat.cast_nonneg q : (0 : ℝ) ≤ q)
  have h1 : Real.sqrt q ≠ 1 := by
    intro h; rw [h] at hs; have : (q : ℝ) = 1 := by linarith
    exact hq.one_lt.ne' (by exact_mod_cast this)
  nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr h1)]

/-- **The Satake reading.** A pinned map sends `cos(τ ·)` to a cusp eigenvector of `T q` with eigenvalue
`2√q cos(τ log q)` (or to zero): it reads `τ` only where that number is a cusp eigenvalue of the tower, a Satake point. -/
theorem pinned_reads_satake {p : ℕ} {B : RH.BrandtTower p} {q : ℕ} (hq : q.Prime) (hcop : Nat.Coprime q p)
    (P : Pinned B q) (τ : ℝ) :
    B.ip (photon B.H) (P.Φ fun w => Real.cos (τ * w)) = 0 ∧
      B.T q *ᵥ P.Φ (fun w => Real.cos (τ * w))
        = ((2 * Real.sqrt q * Real.cos (τ * Real.log q) : ℝ) : ℂ) • P.Φ (fun w => Real.cos (τ * w)) := by
  have he := pinned_eigen P _ _ (heckeL_cos q τ)
  refine ⟨eigen_cusp B hq hcop _ _ he ?_, he⟩
  intro h
  have h' : 2 * Real.sqrt q * Real.cos (τ * Real.log q) = (q : ℝ) + 1 := by exact_mod_cast h
  have hc := Real.cos_le_one (τ * Real.log q)
  have hs := Real.sqrt_nonneg (q : ℝ)
  nlinarith [two_sqrt_lt_succ hq]

/-- If a pinned map does not vanish at `cos(τ ·)`, then `2√q cos(τ log q)` is an eigenvalue of `T q` on the cusp space. -/
theorem satake_point_of_pinned_ne_zero {p : ℕ} {B : RH.BrandtTower p} {q : ℕ} (hq : q.Prime)
    (hcop : Nat.Coprime q p) (P : Pinned B q) (τ : ℝ) (hne : P.Φ (fun w => Real.cos (τ * w)) ≠ 0) :
    ∃ y : Fin B.H → ℂ, y ≠ 0 ∧ B.ip (photon B.H) y = 0 ∧
      B.T q *ᵥ y = ((2 * Real.sqrt q * Real.cos (τ * Real.log q) : ℝ) : ℂ) • y :=
  ⟨_, hne, pinned_reads_satake hq hcop P τ⟩

/-- **The reading at the record's Satake angle.** If a pinned map does not vanish at `cos(τ ·)`, there is a cusp eigenvalue
`μ` of `T q` with `τ log q = ±satakeAngle q μ + 2πk` for an integer `k`: the map reads `τ` only at the Satake points
`(±θ + 2πk)/log q`, `θ = arccos(μ / 2√q)` the record's `RH.BornFloor.satakeAngle`. -/
theorem pinned_reads_at_satakeAngle {p : ℕ} {B : RH.BrandtTower p} {q : ℕ} (hq : q.Prime) (hcop : Nat.Coprime q p)
    (P : Pinned B q) (τ : ℝ) (hne : P.Φ (fun w => Real.cos (τ * w)) ≠ 0) :
    ∃ μ : ℝ, (∃ y : Fin B.H → ℂ, y ≠ 0 ∧ B.ip (photon B.H) y = 0 ∧ B.T q *ᵥ y = (μ : ℂ) • y) ∧
      ∃ k : ℤ, τ * Real.log q = 2 * k * Real.pi + RH.BornFloor.satakeAngle q μ ∨
        τ * Real.log q = 2 * k * Real.pi - RH.BornFloor.satakeAngle q μ := by
  set μ := 2 * Real.sqrt q * Real.cos (τ * Real.log q) with hμ
  refine ⟨μ, satake_point_of_pinned_ne_zero hq hcop P τ hne, ?_⟩
  have hs0 : 0 < Real.sqrt q := Real.sqrt_pos.mpr (by exact_mod_cast hq.pos)
  have hc : Real.cos (RH.BornFloor.satakeAngle q μ) = Real.cos (τ * Real.log q) := by
    unfold RH.BornFloor.satakeAngle
    have e : μ / (2 * Real.sqrt q) = Real.cos (τ * Real.log q) := by rw [hμ]; field_simp
    rw [e, Real.cos_arccos (Real.neg_one_le_cos _) (Real.cos_le_one _)]
  exact Real.cos_eq_cos_iff.mp hc

/-- **The pole is read by the photon.** A pinned map sends `cosh(·/2)` into the photon line. -/
theorem pinned_reads_pole {p : ℕ} {B : RH.BrandtTower p} {q : ℕ} (hq : q.Prime) (hcop : Nat.Coprime q p)
    (P : Pinned B q) : ∃ c : ℂ, P.Φ (fun w => Real.cosh (w / 2)) = c • photon B.H := by
  set y := P.Φ fun w => Real.cosh (w / 2) with hydef
  have he : B.T q *ᵥ y = (((q : ℝ) + 1 : ℝ) : ℂ) • y := pinned_eigen P _ _ (heckeL_cosh_half hq.pos)
  by_cases hH : 0 < B.H
  · have hm := B.mass_pos hH
    set c : ℂ := B.ip (photon B.H) y / (B.mass : ℂ) with hc
    refine ⟨c, ?_⟩
    set z := y - c • photon B.H with hz
    have hzc : B.ip (photon B.H) z = 0 := by
      rw [hz, B.ip_sub_right, B.ip_smul_right, B.ip_photon_photon, hc,
        div_mul_cancel₀ _ (by exact_mod_cast hm.ne'), sub_self]
    have hTz : B.T q *ᵥ z = (((q : ℝ) + 1 : ℝ) : ℂ) • z := by
      rw [hz, Matrix.mulVec_sub, Matrix.mulVec_smul, he, B.T_photon q hq hcop, smul_sub, smul_comm]
      push_cast; rfl
    by_contra hne
    have hz0 : z ≠ 0 := fun h0 => hne (sub_eq_zero.mp h0)
    have hb := eigen_le B hq hcop z hz0 hzc _ hTz
    rw [abs_of_pos (by positivity)] at hb
    linarith [two_sqrt_lt_succ hq]
  · refine ⟨0, ?_⟩
    funext i
    exact absurd i.pos hH

/-! ### Where the points sit -/

/-- In the zero's coordinate `ρ = ½ + i z` the eigenvalue is the pair: `q^ρ + q^{1−ρ} = 2√q cos(z log q)`. -/
lemma heckePair_line {q : ℕ} (hq : 0 < q) (z : ℂ) :
    RH.BoundGivesHeat.heckePair q (1 / 2 + Complex.I * z) = 2 * Real.sqrt q * Complex.cos (z * Real.log q) := by
  unfold RH.BoundGivesHeat.heckePair
  rw [cpow_nat_eq_exp hq, cpow_nat_eq_exp hq, Complex.cos, ← exp_half_log hq, Complex.ofReal_exp]
  have e1 : (1 / 2 + Complex.I * z) * (Real.log q : ℂ) = (Real.log q : ℂ) / 2 + z * (Real.log q : ℂ) * Complex.I := by ring
  have e2 : (1 - (1 / 2 + Complex.I * z)) * (Real.log q : ℂ)
      = (Real.log q : ℂ) / 2 + -(z * (Real.log q : ℂ)) * Complex.I := by ring
  rw [e1, e2, Complex.exp_add, Complex.exp_add]
  push_cast
  ring

/-- `Im (q^ρ + q^{1−ρ}) = 2√q sinh((Re ρ − ½) log q) sin(Im ρ · log q)`. -/
lemma im_heckePair {q : ℕ} (hq : 0 < q) (ρ : ℂ) :
    (RH.BoundGivesHeat.heckePair q ρ).im
      = 2 * Real.sqrt q * Real.sinh ((ρ.re - 1 / 2) * Real.log q) * Real.sin (ρ.im * Real.log q) := by
  unfold RH.BoundGivesHeat.heckePair
  rw [cpow_nat_eq_exp hq, cpow_nat_eq_exp hq]
  set L := Real.log q with hL
  simp only [Complex.add_im, Complex.exp_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, mul_zero, sub_zero, zero_sub, neg_mul]
  simp only [zero_add, Real.sin_neg]
  have hA : Real.exp (ρ.re * L) = Real.exp (L / 2) * Real.exp ((ρ.re - 1 / 2) * L) := by
    rw [← Real.exp_add]; congr 1; ring
  have hB : Real.exp ((1 - ρ.re) * L) = Real.exp (L / 2) * Real.exp (-((ρ.re - 1 / 2) * L)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hA, hB, Real.sinh_eq, ← exp_half_log hq]
  ring

/-- **The Satake points are on the line.** If the pair `q^ρ + q^{1−ρ}` is a real number within the Ramanujan bound,
`|μ| ≤ 2√q`, then `Re ρ = ½`. -/
theorem satake_on_line {q : ℕ} (hq : q.Prime) (ρ : ℂ) (μ : ℝ) (hμ : |μ| ≤ 2 * Real.sqrt q)
    (h : RH.BoundGivesHeat.heckePair q ρ = μ) : ρ.re = 1 / 2 := by
  have hq0 := hq.pos
  have hL : 0 < Real.log q := Real.log_pos (by exact_mod_cast hq.one_lt)
  have hs0 : 0 < Real.sqrt q := Real.sqrt_pos.mpr (by exact_mod_cast hq0)
  by_contra hne
  have hδ : (ρ.re - 1 / 2) * Real.log q ≠ 0 := mul_ne_zero (sub_ne_zero.mpr hne) hL.ne'
  have hsh : Real.sinh ((ρ.re - 1 / 2) * Real.log q) ≠ 0 := by
    rwa [Ne, Real.sinh_eq_zero]
  have him := im_heckePair hq0 ρ
  rw [h, Complex.ofReal_im] at him
  have hsin : Real.sin (ρ.im * Real.log q) = 0 := by
    have : 2 * Real.sqrt q * Real.sinh ((ρ.re - 1 / 2) * Real.log q) ≠ 0 := by positivity
    exact (mul_eq_zero.mp him.symm).resolve_left this
  have hcos : Real.cos (ρ.im * Real.log q) ^ 2 = 1 := by
    have := Real.sin_sq_add_cos_sq (ρ.im * Real.log q); rw [hsin] at this; linarith
  have hn := normSq_heckePair hq0 ρ
  rw [h, Complex.normSq_ofReal, hcos] at hn
  have hsq : Real.sqrt q ^ 2 = q := Real.sq_sqrt (Nat.cast_nonneg q)
  have hμ2 : μ * μ ≤ 4 * q := by
    have := mul_self_le_mul_self (abs_nonneg μ) hμ
    rw [abs_mul_abs_self] at this; nlinarith
  have hsh2 : 0 < Real.sinh ((ρ.re - 1 / 2) * Real.log q) ^ 2 := by positivity
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq0
  nlinarith

/-- **The photon's point is the pole.** For real `β`, `q^β + q^{1−β} = q + 1` exactly when `β = 0` or `β = 1`. -/
theorem photon_point_iff {q : ℕ} (hq : q.Prime) (β : ℝ) :
    (q : ℝ) ^ β + (q : ℝ) ^ (1 - β) = q + 1 ↔ β = 0 ∨ β = 1 := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq.pos
  have hq1 : (q : ℝ) ≠ 1 := by exact_mod_cast hq.one_lt.ne'
  have ht : 0 < (q : ℝ) ^ β := Real.rpow_pos_of_pos hq0 β
  have hmul : (q : ℝ) ^ β * (q : ℝ) ^ (1 - β) = q := by rw [← Real.rpow_add hq0]; simp
  have hlog : Real.log q ≠ 0 := (Real.log_pos (by exact_mod_cast hq.one_lt)).ne'
  have inj : ∀ a b : ℝ, (q : ℝ) ^ a = (q : ℝ) ^ b → a = b := fun a b h => by
    have := congrArg Real.log h
    rw [Real.log_rpow hq0, Real.log_rpow hq0] at this
    exact mul_right_cancel₀ hlog this
  constructor
  · intro h
    have key : ((q : ℝ) ^ β - 1) * ((q : ℝ) ^ β - q) = 0 := by nlinarith
    rcases mul_eq_zero.mp key with h1 | h1
    · left
      have : (q : ℝ) ^ β = (q : ℝ) ^ (0 : ℝ) := by rw [Real.rpow_zero]; linarith
      exact inj _ _ this
    · right
      have : (q : ℝ) ^ β = (q : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]; linarith
      exact inj _ _ this
  · rintro (rfl | rfl) <;> simp [add_comm]

end RH.PinnedReading

#print axioms RH.PinnedReading.stein_cusp_nonneg
#print axioms RH.PinnedReading.pinned_reads_satake
#print axioms RH.PinnedReading.satake_point_of_pinned_ne_zero
#print axioms RH.PinnedReading.pinned_reads_pole
#print axioms RH.PinnedReading.pinned_reads_at_satakeAngle
#print axioms RH.PinnedReading.heckePair_line
#print axioms RH.PinnedReading.satake_on_line
#print axioms RH.PinnedReading.photon_point_iff
