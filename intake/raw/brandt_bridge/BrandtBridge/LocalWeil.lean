import Mathlib
import BrandtBridge.PencilGaps

/-!
# The pencil form is the local Weil form (2026-10-24)

Port of `openai-math/lean/OAI/Bridge/LocalWeil.lean` to the Mathlib-only tree (2026-10-25). OpenAI's `Character η`
is replaced by the clean `Target T` (`StripTarget T` where `etaCoeff` is needed); `RowFamily B η` by `RowFamily B T`,
whose `photon_free` takes `r ≠ F.principal` in place of OpenAI's `(rowChar r).residue ≠ 1`. In the docstring below,
`L(η)` reads as the target's `T.L`.

At one prime `ℓ ∤ p`, the pencil form of the Brandt tower `B` (level `p`),
`pen ℓ u v = 4ℓ ⟪u, v⟫ − ⟪T ℓ u, T ℓ v⟫`, is a **local Weil form**: on the Hecke orbit `T(ℓ^j) v` of a vector it is the
Chebyshev (Hecke-relation) form in the row coefficients `⟪v, T(ℓ^m) v⟫`, and every structural feature of Weil positivity
has an exact local counterpart at the finite level:

* **one ghost = the photon = the pole.** The only direction where `pen ℓ` is negative is the photon `𝟙`
  (`pen ℓ 𝟙 𝟙 = −(ℓ−1)² ⟪𝟙, 𝟙⟫`); it is the local image of the pole terms `h(±i/2)` of the Weil distribution.
* **pole-paid positivity** (`pen_add_photon_nonneg`): `pen ℓ u u + (ℓ−1)² |⟪𝟙, u⟫|² / ⟪𝟙, 𝟙⟫ ≥ 0` for every `u`: once
  the pole's contribution is paid, the form is nonnegative (Deligne at `ℓ` on the cusp part).
* **κ = 0 on the Fricke-odd sector** (`pen_frickeOdd_nonneg`): the photon is Fricke-even (`T p 𝟙 = 𝟙`), so a
  Fricke-odd vector has no photon component and `pen ℓ ≥ 0` there with no pole payment (the odd Weil sector has no pole).
* **κ = 0 on photon-free rows** (`pen_photonFree_nonneg`, `pen_row_nonneg`): a nonprincipal row sees no photon
  (Gross), so `pen ℓ ≥ 0` on it and on its whole Hecke orbit.
* **the pencil Gram of a Hecke orbit is an explicit local Weil (Chebyshev) form** (`pen_orbit_eq`): from the Hecke
  relation `T(ℓ^j) T(ℓ^k) = Σ_{i ≤ min(j,k)} ℓ^i T(ℓ^{j+k−2i})` (`T_pow_mul_T_pow`, `ℓ ∤ p`), the Gram entries are
  `Σ_i ℓ^i (3ℓ ⟪v, T(ℓ^{j+k−2i}) v⟫ − ⟪v, T(ℓ²) T(ℓ^{j+k−2i}) v⟫)`.
* **the Gram matrix of the orbit** `(pen ℓ (T(ℓ^j) v) (T(ℓ^k) v))_{j,k<m}` is positive semidefinite for photon-free `v`
  (`orbitGram_posSemidef_of_photonFree`) and has at most one negative eigenvalue for every `v`
  (`orbitGram_card_negEigen_le_one`).

**What is proved:** these five items, exactly, at every Brandt level `p` and every prime `ℓ ∤ p`; standard axioms; the
only inputs are the tower's fields (Ramanujan at primes, Deligne, enters through `pen_cusp_nonneg`).

**What is not proved:** any global transfer. Nothing here says that the Weil window form of `L(η)` is such a Gram form.
`FrickeParityGram` is that statement for one prime and the Fricke-odd sector, as a *definition only*; its consequence
`oddSectorPositive_windows_of_frickeParityGram` is conditional on it. The recipe is untested; the gap sweep expects it
false for the W1 reason; it is the only untested recipe respecting the shared Fricke symmetry.
-/

namespace BrandtBridge

noncomputable section
open scoped BigOperators
open Complex Matrix
open scoped ComplexOrder

namespace Bridge.LocalWeil
open Bridge.BrandtTower Bridge.PencilGaps Bridge.WeilWindow Bridge.WeilParity Bridge.BrandtProbe Bridge.CMStrip

variable {p : ℕ} (B : BrandtTower p)

/-! ### 0. Small inner-product lemmas -/

lemma ip_neg_right (u v : Fin B.H → ℂ) : B.ip u (-v) = - B.ip u v := by
  rw [← neg_one_smul ℂ v, ip_smul_right]; ring

lemma ip_sum_smul_right {m : ℕ} (u : Fin B.H → ℂ) (a : Fin m → ℂ) (w : Fin m → (Fin B.H → ℂ)) :
    B.ip u (∑ i, a i • w i) = ∑ i, a i * B.ip u (w i) := by
  classical
  induction (Finset.univ : Finset (Fin m)) using Finset.induction_on with
  | empty => simp [ip_def]
  | insert j s hj ih => rw [Finset.sum_insert hj, Finset.sum_insert hj, ip_add_right, ip_smul_right, ih]

lemma ip_sum_right {ι : Type*} (s : Finset ι) (u : Fin B.H → ℂ) (w : ι → (Fin B.H → ℂ)) :
    B.ip u (∑ i ∈ s, w i) = ∑ i ∈ s, B.ip u (w i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ip_def]
  | insert j s hj ih => rw [Finset.sum_insert hj, Finset.sum_insert hj, ip_add_right, ih]

/-- The cross terms between the cusp space and the photon vanish for `pen ℓ`. -/
lemma pen_cusp_photon (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓp : Nat.Coprime ℓ p) (w : Fin B.H → ℂ)
    (hw : B.ip w (photon B.H) = 0) : B.pen ℓ w (photon B.H) = 0 := by
  have h2 : B.ip (B.T ℓ *ᵥ w) (photon B.H) = 0 := by
    rw [ip_mulVec_left, B.T_photon ℓ hℓ hℓp, ip_smul_right, hw, mul_zero]
  simp [pen, B.T_photon ℓ hℓ hℓp, ip_smul_right, hw, h2]

lemma pen_photon_cusp (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓp : Nat.Coprime ℓ p) (w : Fin B.H → ℂ)
    (hw : B.ip (photon B.H) w = 0) : B.pen ℓ (photon B.H) w = 0 := by
  have h : B.ip w (photon B.H) = 0 := by rw [← ip_conj, hw, map_zero]
  rw [← pen_conj, pen_cusp_photon B ℓ hℓ hℓp w h, map_zero]

/-! ### 1. Pole-paid positivity -/

/-- **Pole-paid positivity at the level.** For every `u`, the pencil form plus the pole payment
`(ℓ−1)² |⟪𝟙, u⟫|² / ⟪𝟙, 𝟙⟫` is nonnegative. -/
theorem pen_add_photon_nonneg (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓp : Nat.Coprime ℓ p) (hH : 0 < B.H)
    (u : Fin B.H → ℂ) :
    0 ≤ (B.pen ℓ u u).re + ((ℓ : ℝ) - 1) ^ 2 * ‖B.ip (photon B.H) u‖ ^ 2 / B.mass := by
  have hm : (0 : ℝ) < B.mass := B.mass_pos hH
  set a := B.photonCoeff u with ha
  set c := B.cusp u with hcdef
  have hu : u = c + a • photon B.H := B.cusp_add_photon u
  have hc : B.ip (photon B.H) c = 0 := B.ip_photon_cusp hH u
  have hc' : B.ip c (photon B.H) = 0 := B.ip_cusp_photon hH u
  have h1 := B.pen_cusp_nonneg ℓ hℓ hℓp c hc
  have hexp : B.pen ℓ u u = B.pen ℓ c c +
      (starRingEnd ℂ) a * a * B.pen ℓ (photon B.H) (photon B.H) := by
    calc B.pen ℓ u u = B.pen ℓ (c + a • photon B.H) (c + a • photon B.H) := by rw [← hu]
      _ = _ := by
        simp only [pen_add_left, pen_add_right, pen_smul_left, pen_smul_right,
          pen_cusp_photon B ℓ hℓ hℓp c hc', pen_photon_cusp B ℓ hℓ hℓp c hc]
        ring
  have hP := B.pen_photon ℓ hℓ hℓp
  have hPc := B.pen_self_re ℓ (photon B.H)
  have hna : Complex.normSq a = ‖B.ip (photon B.H) u‖ ^ 2 / B.mass ^ 2 := by
    rw [ha, photonCoeff, Complex.normSq_div, Complex.normSq_ofReal, Complex.normSq_eq_norm_sq]
    ring
  have hre : ((starRingEnd ℂ) a * a * B.pen ℓ (photon B.H) (photon B.H)).re =
      Complex.normSq a * (-((ℓ : ℝ) - 1) ^ 2 * B.mass) := by
    rw [← Complex.normSq_eq_conj_mul_self, hPc, ← Complex.ofReal_mul, Complex.ofReal_re, hP]
  rw [hexp, Complex.add_re, hre, hna]
  have e : ‖B.ip (photon B.H) u‖ ^ 2 / B.mass ^ 2 * (-((ℓ : ℝ) - 1) ^ 2 * B.mass) =
      -(((ℓ : ℝ) - 1) ^ 2 * ‖B.ip (photon B.H) u‖ ^ 2 / B.mass) := by
    field_simp
  rw [e]
  linarith

/-! ### 2. The Fricke-odd sector and photon-free vectors -/

/-- **κ = 0 on photon-free vectors:** `pen_cusp_nonneg` restated. -/
theorem pen_photonFree_nonneg (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓp : Nat.Coprime ℓ p) (u : Fin B.H → ℂ)
    (hu : B.ip (photon B.H) u = 0) : 0 ≤ (B.pen ℓ u u).re :=
  B.pen_cusp_nonneg ℓ hℓ hℓp u hu

/-- A Fricke-odd vector has no photon component. -/
lemma ip_photon_frickeOdd (u : Fin B.H → ℂ) (hu : B.T p *ᵥ u = -u) : B.ip (photon B.H) u = 0 := by
  have h : B.ip (photon B.H) (B.T p *ᵥ u) = B.ip (photon B.H) u := by
    rw [← ip_mulVec_left, B.photon_level]
  rw [hu, ip_neg_right] at h
  linear_combination (-1 / 2 : ℂ) * h

/-- **The Fricke-odd sector has no ghost.** -/
theorem pen_frickeOdd_nonneg (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓp : Nat.Coprime ℓ p) (u : Fin B.H → ℂ)
    (hu : B.T p *ᵥ u = -u) : 0 ≤ (B.pen ℓ u u).re :=
  B.pen_cusp_nonneg ℓ hℓ hℓp u (ip_photon_frickeOdd B u hu)

/-- A nonprincipal row of a `RowFamily` has `pen ℓ ≥ 0`: κ = 0 on photon-free rows. -/
theorem pen_row_nonneg {T : Target} (F : RowFamily B T) (ℓ : ℕ) (hℓ : ℓ.Prime)
    (hℓp : Nat.Coprime ℓ p) (r : F.R) (hr : r ≠ F.principal) :
    0 ≤ (B.pen ℓ (F.rowVec r) (F.rowVec r)).re :=
  B.pen_cusp_nonneg ℓ hℓ hℓp _ (F.photon_free r hr)

/-- The Hecke translates `T n (row)` of a nonprincipal row are photon-free, hence `pen ℓ ≥ 0` on them. -/
theorem pen_row_hecke_nonneg {T : Target} (F : RowFamily B T) (ℓ : ℕ) (hℓ : ℓ.Prime)
    (hℓp : Nat.Coprime ℓ p) (r : F.R) (hr : r ≠ F.principal) (n : ℕ) (hn : Nat.Coprime n p) :
    0 ≤ (B.pen ℓ (B.T n *ᵥ F.rowVec r) (B.T n *ᵥ F.rowVec r)).re :=
  B.pen_cusp_nonneg ℓ hℓ hℓp _ (B.ip_photon_mulVec_cusp n hn _ (F.photon_free r hr))

/-! ### 3. The Hecke relation at a prime `ℓ ∤ p` -/

section Hecke
variable {ℓ : ℕ}

lemma T_pow_zero : B.T (ℓ ^ 0) = 1 := by simp [B.T_one]

lemma T_pow_one : B.T (ℓ ^ 1) = B.T ℓ := by simp

/-- `T_rec` with the scalar as a natural-number cast. -/
lemma T_rec' (hℓ : ℓ.Prime) (hℓp : Nat.Coprime ℓ p) (k : ℕ) :
    B.T (ℓ ^ (k + 2)) = B.T ℓ * B.T (ℓ ^ (k + 1)) - (ℓ : ℂ) • B.T (ℓ ^ k) := by
  have := B.T_rec ℓ k hℓ hℓp
  simpa using this

/-- **`T ℓ² = T(ℓ²) + ℓ`.** -/
theorem T_sq_eq (hℓ : ℓ.Prime) (hℓp : Nat.Coprime ℓ p) :
    B.T ℓ * B.T ℓ = B.T (ℓ ^ 2) + (ℓ : ℂ) • (1 : Matrix (Fin B.H) (Fin B.H) ℂ) := by
  have := T_rec' B hℓ hℓp 0
  rw [T_pow_zero, T_pow_one] at this
  rw [this]; abel

/-- `T ℓ · T(ℓ^{m+1}) = T(ℓ^{m+2}) + ℓ T(ℓ^m)`. -/
lemma T_mul_T_succ (hℓ : ℓ.Prime) (hℓp : Nat.Coprime ℓ p) (m : ℕ) :
    B.T ℓ * B.T (ℓ ^ (m + 1)) = B.T (ℓ ^ (m + 2)) + (ℓ : ℂ) • B.T (ℓ ^ m) := by
  rw [T_rec' B hℓ hℓp m]; abel

lemma commute_T_T_pow (hℓ : ℓ.Prime) (hℓp : Nat.Coprime ℓ p) (k : ℕ) :
    Commute (B.T ℓ) (B.T (ℓ ^ k)) := by
  have key : ∀ k, Commute (B.T ℓ) (B.T (ℓ ^ k)) ∧ Commute (B.T ℓ) (B.T (ℓ ^ (k + 1))) := by
    intro k
    induction k with
    | zero => exact ⟨by rw [T_pow_zero]; exact Commute.one_right _, by rw [T_pow_one]⟩
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      rw [T_rec' B hℓ hℓp k]
      exact ((Commute.refl _).mul_right ih.2).sub_right (ih.1.smul_right _)
  exact (key k).1

/-- All the `T(ℓ^j)` commute with each other. -/
lemma commute_T_pow_T_pow (hℓ : ℓ.Prime) (hℓp : Nat.Coprime ℓ p) (j k : ℕ) :
    Commute (B.T (ℓ ^ j)) (B.T (ℓ ^ k)) := by
  have key : ∀ j, Commute (B.T (ℓ ^ j)) (B.T (ℓ ^ k)) ∧ Commute (B.T (ℓ ^ (j + 1))) (B.T (ℓ ^ k)) := by
    intro j
    induction j with
    | zero => exact ⟨by rw [T_pow_zero]; exact Commute.one_left _, by rw [T_pow_one]; exact commute_T_T_pow B hℓ hℓp k⟩
    | succ j ih =>
      refine ⟨ih.2, ?_⟩
      rw [T_rec' B hℓ hℓp j]
      exact ((commute_T_T_pow B hℓ hℓp k).mul_left ih.2).sub_left (ih.1.smul_left _)
  exact (key j).1

/-- The Hecke relation in antidiagonal form, for `j ≤ k = j + d`. -/
lemma T_pow_mul_antidiag (hℓ : ℓ.Prime) (hℓp : Nat.Coprime ℓ p) (j d : ℕ) :
    B.T (ℓ ^ j) * B.T (ℓ ^ (j + d)) =
      ∑ x ∈ Finset.HasAntidiagonal.antidiagonal j, (ℓ : ℂ) ^ x.1 • B.T (ℓ ^ (d + 2 * x.2)) := by
  have key : ∀ j, (∀ d, B.T (ℓ ^ j) * B.T (ℓ ^ (j + d)) =
      ∑ x ∈ Finset.HasAntidiagonal.antidiagonal j, (ℓ : ℂ) ^ x.1 • B.T (ℓ ^ (d + 2 * x.2))) ∧
      (∀ d, B.T (ℓ ^ (j + 1)) * B.T (ℓ ^ (j + 1 + d)) =
      ∑ x ∈ Finset.HasAntidiagonal.antidiagonal (j + 1), (ℓ : ℂ) ^ x.1 • B.T (ℓ ^ (d + 2 * x.2))) := by
    intro j
    induction j with
    | zero =>
      refine ⟨fun d => by simp [B.T_one], fun d => ?_⟩
      have := T_mul_T_succ B hℓ hℓp d
      have e : 0 + 1 + d = d + 1 := by omega
      rw [Finset.Nat.sum_antidiagonal_succ', Finset.Nat.antidiagonal_zero, Finset.sum_singleton, e,
        zero_add, pow_one]
      simp only [pow_zero, one_smul, mul_zero, add_zero, pow_one]
      rw [this]
      have e5 : d + 2 * (0 + 1) = d + 2 := rfl
      rw [e5]
      abel
    | succ j ih =>
      refine ⟨ih.2, fun d => ?_⟩
      -- j+2 step
      have e1 : j + 1 + 1 + d = (j + 1) + (d + 1) := by omega
      have e2 : j + 1 + 1 + d = j + (d + 2) := by omega
      have hrec : B.T (ℓ ^ (j + 1 + 1)) = B.T ℓ * B.T (ℓ ^ (j + 1)) - (ℓ : ℂ) • B.T (ℓ ^ j) :=
        T_rec' B hℓ hℓp j
      have hstep : B.T (ℓ ^ (j + 1 + 1)) * B.T (ℓ ^ (j + 1 + 1 + d)) =
          B.T ℓ * (B.T (ℓ ^ (j + 1)) * B.T (ℓ ^ ((j + 1) + (d + 1)))) -
            (ℓ : ℂ) • (B.T (ℓ ^ j) * B.T (ℓ ^ (j + (d + 2)))) := by
        rw [hrec, ← e1, ← e2, sub_mul, smul_mul_assoc, mul_assoc]
      rw [hstep, ih.2 (d + 1), ih.1 (d + 2)]
      have hL : B.T ℓ * ∑ x ∈ Finset.HasAntidiagonal.antidiagonal (j + 1), (ℓ : ℂ) ^ x.1 • B.T (ℓ ^ (d + 1 + 2 * x.2)) =
          ∑ x ∈ Finset.HasAntidiagonal.antidiagonal (j + 1), (ℓ : ℂ) ^ x.1 • B.T (ℓ ^ (d + 2 + 2 * x.2)) +
          ∑ x ∈ Finset.HasAntidiagonal.antidiagonal (j + 1), (ℓ : ℂ) ^ (x.1 + 1) • B.T (ℓ ^ (d + 2 * x.2)) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [mul_smul_comm]
        have := T_mul_T_succ B hℓ hℓp (d + 2 * x.2)
        have e3 : d + 1 + 2 * x.2 = d + 2 * x.2 + 1 := by omega
        have e4 : d + 2 + 2 * x.2 = d + 2 * x.2 + 2 := by omega
        rw [e3, e4, this, smul_add, smul_smul, ← pow_succ]
      have hR : ∑ x ∈ Finset.HasAntidiagonal.antidiagonal (j + 1), (ℓ : ℂ) ^ (x.1 + 1) • B.T (ℓ ^ (d + 2 * x.2)) =
          (ℓ : ℂ) ^ (j + 2) • B.T (ℓ ^ d) +
          ∑ x ∈ Finset.HasAntidiagonal.antidiagonal j, (ℓ : ℂ) ^ (x.1 + 1) • B.T (ℓ ^ (d + 2 + 2 * x.2)) := by
        rw [Finset.Nat.sum_antidiagonal_succ']
        simp only [mul_zero, add_zero]
        congr 1
        refine Finset.sum_congr rfl fun x _ => ?_
        congr 3
        ring
      have hT : ∑ x ∈ Finset.HasAntidiagonal.antidiagonal (j + 1 + 1), (ℓ : ℂ) ^ x.1 • B.T (ℓ ^ (d + 2 * x.2)) =
          (ℓ : ℂ) ^ (j + 2) • B.T (ℓ ^ d) +
          ∑ x ∈ Finset.HasAntidiagonal.antidiagonal (j + 1), (ℓ : ℂ) ^ x.1 • B.T (ℓ ^ (d + 2 + 2 * x.2)) := by
        rw [Finset.Nat.sum_antidiagonal_succ']
        simp only [mul_zero, add_zero]
        congr 1
        refine Finset.sum_congr rfl fun x _ => ?_
        congr 3
        ring
      have hS : (ℓ : ℂ) • ∑ x ∈ Finset.HasAntidiagonal.antidiagonal j, (ℓ : ℂ) ^ x.1 • B.T (ℓ ^ (d + 2 + 2 * x.2)) =
          ∑ x ∈ Finset.HasAntidiagonal.antidiagonal j, (ℓ : ℂ) ^ (x.1 + 1) • B.T (ℓ ^ (d + 2 + 2 * x.2)) := by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [smul_smul, ← pow_succ']
      rw [hL, hR, hT, hS]
      abel
  exact (key j).1 d

/-- **The Hecke relation for `ℓ ∤ p`:** `T(ℓ^j) T(ℓ^k) = Σ_{i=0}^{min(j,k)} ℓ^i T(ℓ^{j+k−2i})`. -/
theorem T_pow_mul_T_pow (hℓ : ℓ.Prime) (hℓp : Nat.Coprime ℓ p) (j k : ℕ) :
    B.T (ℓ ^ j) * B.T (ℓ ^ k) =
      ∑ i ∈ Finset.range (min j k + 1), (ℓ : ℂ) ^ i • B.T (ℓ ^ (j + k - 2 * i)) := by
  have main : ∀ j d : ℕ, B.T (ℓ ^ j) * B.T (ℓ ^ (j + d)) =
      ∑ i ∈ Finset.range (min j (j + d) + 1), (ℓ : ℂ) ^ i • B.T (ℓ ^ (j + (j + d) - 2 * i)) := by
    intro j d
    rw [T_pow_mul_antidiag B hℓ hℓp j d, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      min_eq_left (by omega)]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i < j + 1 := Finset.mem_range.1 hi
    congr 3
    simp only
    omega
  rcases le_total j k with h | h
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    exact main j d
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [(commute_T_pow_T_pow B hℓ hℓp (k + d) k).eq, main k d, min_comm (k + d) k]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 3
    omega

end Hecke

/-! ### 3b. The pencil Gram of a Hecke orbit is a local Weil (Chebyshev) form -/

section Orbit
variable {ℓ : ℕ}

/-- The pencil Gram entry of two Hecke translates as one Eichler pairing against `v`:
`pen ℓ (T(ℓ^j) v) (T(ℓ^k) v) = ⟪v, (3ℓ − T(ℓ²)) T(ℓ^j) T(ℓ^k) v⟫`. -/
lemma pen_orbit_matrix (hℓ : ℓ.Prime) (hℓp : Nat.Coprime ℓ p) (v : Fin B.H → ℂ) (j k : ℕ) :
    B.pen ℓ (B.T (ℓ ^ j) *ᵥ v) (B.T (ℓ ^ k) *ᵥ v) =
      B.ip v ((((3 * (ℓ : ℂ)) • (1 : Matrix (Fin B.H) (Fin B.H) ℂ) - B.T (ℓ ^ 2)) *
        (B.T (ℓ ^ j) * B.T (ℓ ^ k))) *ᵥ v) := by
  have hmat : (4 * (ℓ : ℂ)) • (B.T (ℓ ^ j) * B.T (ℓ ^ k)) -
      B.T (ℓ ^ j) * (B.T ℓ * (B.T ℓ * B.T (ℓ ^ k))) =
      ((3 * (ℓ : ℂ)) • (1 : Matrix (Fin B.H) (Fin B.H) ℂ) - B.T (ℓ ^ 2)) *
        (B.T (ℓ ^ j) * B.T (ℓ ^ k)) := by
    have h2 : B.T ℓ * (B.T ℓ * B.T (ℓ ^ k)) =
        (B.T (ℓ ^ 2) + (ℓ : ℂ) • (1 : Matrix (Fin B.H) (Fin B.H) ℂ)) * B.T (ℓ ^ k) := by
      rw [← mul_assoc, T_sq_eq B hℓ hℓp]
    have hc : B.T (ℓ ^ j) * B.T (ℓ ^ 2) = B.T (ℓ ^ 2) * B.T (ℓ ^ j) :=
      (commute_T_pow_T_pow B hℓ hℓp j 2).eq
    rw [h2, add_mul, smul_mul_assoc, one_mul, mul_add, ← mul_assoc (B.T (ℓ ^ j)) (B.T (ℓ ^ 2)), hc,
      mul_assoc (B.T (ℓ ^ 2)) (B.T (ℓ ^ j)), mul_smul_comm, sub_mul, smul_mul_assoc, one_mul]
    module
  have e1 : B.ip (B.T (ℓ ^ j) *ᵥ v) (B.T (ℓ ^ k) *ᵥ v) = B.ip v (B.T (ℓ ^ j) *ᵥ (B.T (ℓ ^ k) *ᵥ v)) :=
    ip_mulVec_left B _ _ _
  have e2 : B.ip (B.T ℓ *ᵥ (B.T (ℓ ^ j) *ᵥ v)) (B.T ℓ *ᵥ (B.T (ℓ ^ k) *ᵥ v)) =
      B.ip v (B.T (ℓ ^ j) *ᵥ (B.T ℓ *ᵥ (B.T ℓ *ᵥ (B.T (ℓ ^ k) *ᵥ v)))) := by
    rw [ip_mulVec_left, ip_mulVec_left]
  rw [← hmat]
  simp only [pen, e1, e2, Matrix.sub_mulVec, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, ip_sub_right,
    ip_smul_right]

/-- **The pencil Gram of the `ℓ`-power Hecke orbit is an explicit local Weil (Chebyshev) form** in the row
coefficients. The identity is as stated in the work package; checked on paper:
`pen ℓ (T_j v) (T_k v) = ⟪v, [4ℓ T_j T_k − T_j T_ℓ² T_k] v⟫`, `T_ℓ² = T(ℓ²) + ℓ`, so the bracket is
`(3ℓ − T(ℓ²)) T_j T_k`, and `T_j T_k = Σ_{i ≤ min(j,k)} ℓ^i T(ℓ^{j+k−2i})` (`T_pow_mul_T_pow`). The constant `3ℓ` and
the index set `range (min j k + 1)` are correct. -/
theorem pen_orbit_eq (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓp : Nat.Coprime ℓ p) (v : Fin B.H → ℂ) (j k : ℕ) :
    B.pen ℓ (B.T (ℓ ^ j) *ᵥ v) (B.T (ℓ ^ k) *ᵥ v) =
      ∑ i ∈ Finset.range (min j k + 1), (ℓ : ℂ) ^ i *
        (3 * ℓ * B.ip v (B.T (ℓ ^ (j + k - 2 * i)) *ᵥ v) -
          B.ip v (B.T (ℓ ^ 2) *ᵥ (B.T (ℓ ^ (j + k - 2 * i)) *ᵥ v))) := by
  rw [pen_orbit_matrix B hℓ hℓp v j k, T_pow_mul_T_pow B hℓ hℓp j k, Finset.mul_sum, Matrix.sum_mulVec,
    ip_sum_right]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_smul_comm, Matrix.smul_mulVec, ip_smul_right, sub_mul, Matrix.sub_mulVec, ip_sub_right,
    smul_mul_assoc, one_mul, Matrix.smul_mulVec, ip_smul_right, ← Matrix.mulVec_mulVec]

/-! ### 4. Positivity of the orbit Gram matrix -/

/-- The cusp space is `T`-stable: `⟪𝟙, v⟫ = 0 ⟹ ⟪𝟙, T n v⟫ = 0` for `n` prime to the level (the photon eigenvalue is
`σ₁(n)`). -/
lemma ip_photon_T_cusp (n : ℕ) (hn : Nat.Coprime n p) (v : Fin B.H → ℂ) (hv : B.ip (photon B.H) v = 0) :
    B.ip (photon B.H) (B.T n *ᵥ v) = 0 :=
  B.ip_photon_mulVec_cusp n hn v hv

/-- Every `T(ℓ^j) v` of a photon-free `v` is photon-free. -/
lemma ip_photon_orbit (ℓ : ℕ) (hℓp : Nat.Coprime ℓ p) (v : Fin B.H → ℂ) (hv : B.ip (photon B.H) v = 0)
    (j : ℕ) : B.ip (photon B.H) (B.T (ℓ ^ j) *ᵥ v) = 0 :=
  ip_photon_T_cusp B _ (Nat.Coprime.pow_left j hℓp) v hv

/-- **The orbit Gram matrix of a photon-free vector is positive semidefinite** (η rows: `⟪𝟙, v⟫ = 0`). The matrix is
`(pen ℓ (T(ℓ^j) v) (T(ℓ^k) v))_{j,k<m}`. -/
theorem orbitGram_posSemidef_of_photonFree (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓp : Nat.Coprime ℓ p)
    (v : Fin B.H → ℂ) (hv : B.ip (photon B.H) v = 0) (m : ℕ) :
    (Matrix.of fun j k : Fin m => B.pen ℓ (B.T (ℓ ^ (j : ℕ)) *ᵥ v) (B.T (ℓ ^ (k : ℕ)) *ᵥ v)).PosSemidef := by
  set M : Matrix (Fin m) (Fin m) ℂ :=
    Matrix.of fun j k : Fin m => B.pen ℓ (B.T (ℓ ^ (j : ℕ)) *ᵥ v) (B.T (ℓ ^ (k : ℕ)) *ᵥ v) with hMdef
  have hH : M.IsHermitian := by
    ext i j
    simp [hMdef, Matrix.conjTranspose_apply, B.pen_conj]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hH fun a => ?_
  have hform : star a ⬝ᵥ (M *ᵥ a) =
      B.pen ℓ (∑ i, a i • (B.T (ℓ ^ (i : ℕ)) *ᵥ v)) (∑ i, a i • (B.T (ℓ ^ (i : ℕ)) *ᵥ v)) := by
    have := gramForm_pen_eq_matForm B ℓ (fun i : Fin m => B.T (ℓ ^ (i : ℕ)) *ᵥ v) a a
    rw [matForm] at this
    exact this.symm
  rw [hform]
  set w : Fin B.H → ℂ := ∑ i, a i • (B.T (ℓ ^ (i : ℕ)) *ᵥ v) with hw
  have hwp : B.ip (photon B.H) w = 0 := by
    rw [hw, ip_sum_smul_right]
    exact Finset.sum_eq_zero fun i _ => by rw [ip_photon_orbit B ℓ hℓp v hv, mul_zero]
  have h1 := B.pen_cusp_nonneg ℓ hℓ hℓp w hwp
  rw [Complex.nonneg_iff]
  exact ⟨h1, (B.pen_self_im ℓ w).symm⟩

/-- **For every `v`, the orbit Gram matrix is Hermitian with at most one negative eigenvalue** (the ghost is the
photon component of `v`). -/
theorem orbitGram_card_negEigen_le_one (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓp : Nat.Coprime ℓ p) (hH : 0 < B.H)
    (v : Fin B.H → ℂ) (m : ℕ) :
    ∃ hQ : (Matrix.of fun j k : Fin m => B.pen ℓ (B.T (ℓ ^ (j : ℕ)) *ᵥ v) (B.T (ℓ ^ (k : ℕ)) *ᵥ v)).IsHermitian,
      (Finset.univ.filter fun i => hQ.eigenvalues i < 0).card ≤ 1 :=
  pencilGram_card_negEigen_le_one B ℓ hℓ hℓp hH (fun j : Fin m => B.T (ℓ ^ (j : ℕ)) *ᵥ v)

/-! ### 5. The named recipe: Fricke-parity Gram (a definition, not a theorem) -/

/-- Odd-sector window positivity of the pole-free Weil form `weilOf a a' k`: nonnegative (real) on convolution squares
of odd test functions supported in `|u| < (log N)/2`. -/
def OddWindowPositive (a a' : ArithmeticFunction ℂ) (k : ℝ → ℝ) (N : ℕ) : Prop :=
  ∀ g : ℝ → ℝ, IsTest g → (∀ u, g (-u) = -g u) → (∀ u, Real.log N / 2 ≤ |u| → g u = 0) →
    0 ≤ (weilOf a a' k (conv g g)).re ∧ (weilOf a a' k (conv g g)).im = 0

/-- The Hecke-orbit combination `Σ_{j<M} coef j · T(ℓ^j) v`. -/
def orbitVec (B : BrandtTower p) (ℓ M : ℕ) (coef : ℕ → ℂ) (v : Fin B.H → ℂ) : Fin B.H → ℂ :=
  ∑ j ∈ Finset.range M, coef j • (B.T (ℓ ^ j) *ᵥ v)

/-- **The Fricke-parity Gram recipe (UNTESTED; a definition only).** For the row family `F` of the target `T`
(`weilOf (etaCoeff T) a' k` is the pole-free Weil form of `T.L`), the prime `ℓ` and the window `N`: there are a
Fricke-odd row `r` (`T p (rowVec r) = −rowVec r`), a positive scalar `c`, a number `M` of Hecke frequencies
`j log ℓ = log (ℓ^j)`, `j < M`, all inside the window (`ℓ^j < N`), and coefficient maps `coef g : ℕ → ℂ` such that the
odd-sector window form of `L(η)` on odd test functions equals, up to `c`, the pencil Gram of the Fricke-odd row's
Hecke orbit:
`weilOf (etaCoeff T) a' k (conv g h) = c · pen ℓ (Σ_j coef g j · T(ℓ^j) P_r) (Σ_j coef h j · T(ℓ^j) P_r)`.
The coefficient map `g ↦ coef g` (the test function's data at the frequencies `log ℓ^j`) is left as existential data:
choosing it correctly is exactly what the recipe has to supply; no formula for it is claimed. This is the only
untested recipe respecting the shared Fricke symmetry; the gap sweep expects it false for the W1 reason. -/
def FrickeParityGram {T : StripTarget} (a' : ArithmeticFunction ℂ) (k : ℝ → ℝ) (F : RowFamily B T.toTarget)
    (ℓ N : ℕ) : Prop :=
  ∃ (r : F.R) (c : ℝ) (M : ℕ) (coef : (ℝ → ℝ) → ℕ → ℂ),
    0 < c ∧ B.T p *ᵥ F.rowVec r = -F.rowVec r ∧ (∀ j, j < M → ℓ ^ j < N) ∧
    ∀ g h : ℝ → ℝ, IsTest g → IsTest h →
      (∀ u, g (-u) = -g u) → (∀ u, h (-u) = -h u) →
      (∀ u, Real.log N / 2 ≤ |u| → g u = 0) → (∀ u, Real.log N / 2 ≤ |u| → h u = 0) →
      weilOf (etaCoeff T) a' k (conv g h) =
        (c : ℂ) * B.pen ℓ (orbitVec B ℓ M (coef g) (F.rowVec r)) (orbitVec B ℓ M (coef h) (F.rowVec r))

/-- The Hecke orbit of a Fricke-odd vector is Fricke-odd (`T p` commutes with every `T n`). -/
lemma orbitVec_frickeOdd (ℓ M : ℕ) (coef : ℕ → ℂ) (v : Fin B.H → ℂ) (hv : B.T p *ᵥ v = -v) :
    B.T p *ᵥ orbitVec B ℓ M coef v = -orbitVec B ℓ M coef v := by
  unfold orbitVec
  rw [Matrix.mulVec_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, B.T_level_comm, ← Matrix.mulVec_mulVec, hv,
    Matrix.mulVec_neg, smul_neg]

/-- **The recipe implies odd-sector window positivity** (conditional on `FrickeParityGram`): the odd-sector window form
of `L(η)` is `c` times the pencil form of a Fricke-odd vector, which is `≥ 0` since the Fricke-odd sector has no ghost
(`pen_frickeOdd_nonneg`). -/
theorem oddSectorPositive_windows_of_frickeParityGram {T : StripTarget} (a' : ArithmeticFunction ℂ) (k : ℝ → ℝ)
    (F : RowFamily B T.toTarget) (ℓ N : ℕ) (hℓ : ℓ.Prime) (hℓp : Nat.Coprime ℓ p)
    (h : FrickeParityGram B a' k F ℓ N) : OddWindowPositive (etaCoeff T) a' k N := by
  intro g hg ho hs
  obtain ⟨r, c, M, coef, hc, hr, -, hG⟩ := h
  rw [hG g g hg hg ho ho hs hs]
  set w := orbitVec B ℓ M (coef g) (F.rowVec r) with hw
  have hodd : B.T p *ᵥ w = -w := orbitVec_frickeOdd B ℓ M (coef g) _ hr
  have h1 := pen_frickeOdd_nonneg B ℓ hℓ hℓp w hodd
  have h2 := B.pen_self_im ℓ w
  constructor
  · rw [Complex.re_ofReal_mul]; exact mul_nonneg hc.le h1
  · rw [Complex.im_ofReal_mul, h2, mul_zero]

end Orbit

end Bridge.LocalWeil

end

end BrandtBridge

#print axioms BrandtBridge.Bridge.LocalWeil.pen_add_photon_nonneg
#print axioms BrandtBridge.Bridge.LocalWeil.pen_frickeOdd_nonneg
#print axioms BrandtBridge.Bridge.LocalWeil.pen_photonFree_nonneg
#print axioms BrandtBridge.Bridge.LocalWeil.pen_row_nonneg
#print axioms BrandtBridge.Bridge.LocalWeil.pen_row_hecke_nonneg
#print axioms BrandtBridge.Bridge.LocalWeil.T_sq_eq
#print axioms BrandtBridge.Bridge.LocalWeil.T_pow_mul_T_pow
#print axioms BrandtBridge.Bridge.LocalWeil.pen_orbit_eq
#print axioms BrandtBridge.Bridge.LocalWeil.orbitGram_posSemidef_of_photonFree
#print axioms BrandtBridge.Bridge.LocalWeil.orbitGram_card_negEigen_le_one
#print axioms BrandtBridge.Bridge.LocalWeil.oddSectorPositive_windows_of_frickeParityGram
