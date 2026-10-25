import Mathlib
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.InnerProductSpace.Spectrum

/-!
# The Brandt tower in the Bridge: Eichler metric, photon line, exact split, Ramanujan stated correctly (2026-10-24)

The thesis's Brandt object (`lean_rh_final/RHClose/HeckeLOperator.lean`, `InvoluteQToP.lean`,
`BrandtVPhotonSplit.lean`) is brought into the Bridge in its own matrix form, so that the level data the Bridge
uses (`CMWindow.Level`: weights `w_f ≥ 0` and eigenvalues `λ_f(n)`, with Deligne as a field) has a concrete source.

* `BrandtTower p`: Hecke matrices `T n` on `Fin H` (integral entries, real here), `T 1 = 1`, multiplicative on
  coprime indices, the Hecke recursion at primes `ℓ ≠ p`, Eichler weights `w_i > 0` with the Eichler relation
  `T n i j · w_j = T n j i · w_i`, and the photon law `T n 𝟙 = σ₁(n) 𝟙` for `n` coprime to `p`.
* **Ramanujan, stated correctly.** The thesis's `RHProof.GraphRH.deligne_bound` has hypothesis `hcusp : True`
  and bounds every real number; it proves `False` (`ThesisAxiomCheck.deligne_bound_inconsistent`). The form the
  thesis's split modules actually use (`MovingBrandtVariance`, `RicciPhotonProjection`) is on the cusp space, the
  Eichler-orthogonal complement of the photon: `⟪w, 𝟙⟫ = 0 → ‖⟪w, T ℓ w⟫‖ ≤ 2√ℓ ⟪w, w⟫`. That is the field
  `ramanujan` here. It is Deligne (1974) for weight 2 at the prime `ℓ`, an input, consistent, and proved in the
  thesis at `(p, ℓ) = (167, 2)` by certificate (`SharpRamanujan167`).
* Proved (standard axioms): the Eichler inner product `⟪u, v⟫ = Σ conj(u_i) v_i / w_i` makes every `T n`
  self-adjoint (`ip_mulVec_left`); the photon is an eigenvector with real eigenvalue `σ₁(n)`; the **exact
  photon/cusp split** of every pairing (`ip_mulVec_split`, the thesis's `trace_mul_eq_photon_add_complement` in
  vector form):
  `⟪v, T n v⟫ = σ₁(n) ‖⟪𝟙, v⟫‖² / ⟪𝟙, 𝟙⟫ + ⟪v^c, T n v^c⟫`, `v^c = v − (⟪𝟙, v⟫/⟪𝟙, 𝟙⟫) 𝟙`;
  and the **pairing bound at a prime** (`pairing_bound_prime`): the cusp part of `⟪v, T ℓ v⟫` is at most
  `2√ℓ ⟪v^c, v^c⟫`.
* Proved (`cusp_bound_all_pos`, `cusp_norm_bound`): Ramanujan at the primes gives `‖⟪w, T n w⟫‖ ≤ d(n)√n ⟪w, w⟫`
  on the cusp space for every index `n ≥ 1` coprime to `p`, through the Hecke recursion and multiplicativity (Hecke;
  the eigenvalue of `T(ℓ^k)` is `ℓ^{k/2} U_k(cos θ_ℓ)`; Mathlib's symmetric-operator eigenbasis and Chebyshev `U`).
  This is the step from the thesis's prime-by-prime Ramanujan to the Bridge's `Level.deligne`. The index `n = 0`
  (reachable only at `p = 1`) is a named sorry, `cusp_bound_zero_index`, and is false in general.

What this does not do: construct a `BrandtTower` (the supersingular module at `p`), which needs the quaternion
order or the FLT repository's `SSLevelDatum`; nor connect a CM vector's pairing to `L(η, s)` (Deuring's window,
`CMWindow.LevelOf.cm_window`, measured exactly in `TWISTED_CM_RESULTS.md`). Both stay inputs.
-/

namespace BrandtBridge

noncomputable section
open scoped BigOperators
open Complex Matrix

namespace Bridge.BrandtTower

/-- The Eichler inner product with weights `wt`: `Σ conj(u_i) v_i / w_i`. -/
def eip {H : ℕ} (wt : Fin H → ℝ) (u v : Fin H → ℂ) : ℂ :=
  ∑ i, (starRingEnd ℂ) (u i) * v i * (((wt i)⁻¹ : ℝ) : ℂ)

/-- The photon: the all-ones vector. -/
def photon (H : ℕ) : Fin H → ℂ := fun _ => 1

/-- **The Brandt tower at level `p`**, in the thesis's form. -/
structure _root_.BrandtBridge.Bridge.BrandtTower (p : ℕ) where
  H : ℕ
  T : ℕ → Matrix (Fin H) (Fin H) ℂ
  T_one : T 1 = 1
  T_star : ∀ n i j, (starRingEnd ℂ) (T n i j) = T n i j
  T_mul : ∀ m n, Nat.Coprime m n → T (m * n) = T m * T n
  T_rec : ∀ ℓ k, ℓ.Prime → Nat.Coprime ℓ p →
    T (ℓ ^ (k + 2)) = T ℓ * T (ℓ ^ (k + 1)) - ((ℓ : ℝ) : ℂ) • T (ℓ ^ k)
  weight : Fin H → ℝ
  weight_pos : ∀ i, 0 < weight i
  /-- Eichler's relation: `T n` is self-adjoint for the weighted inner product. -/
  eichler : ∀ n i j, T n i j * ((weight j : ℝ) : ℂ) = T n j i * ((weight i : ℝ) : ℂ)
  /-- The photon law: row sums `σ₁(n)` away from the level. -/
  photon_eigen : ∀ n, Nat.Coprime n p →
    T n *ᵥ photon H = (((ArithmeticFunction.sigma 1 n : ℕ) : ℝ) : ℂ) • photon H
  /-- **Ramanujan at the primes, on the cusp space (Deligne 1974, input).** -/
  ramanujan : ∀ ℓ, ℓ.Prime → Nat.Coprime ℓ p → ∀ w : Fin H → ℂ, eip weight (photon H) w = 0 →
    ‖eip weight w (T ℓ *ᵥ w)‖ ≤ 2 * Real.sqrt ℓ * (eip weight w w).re
  /-- **The level (Tom, 2026-10-24).** The level is a prime and `T p` is the Atkin–Lehner / Frobenius involution on the
  supersingular cells: an involution, commuting with every `T n`, multiplicative at the level (`T (p m) = T p · T m`), and
  fixing the photon. -/
  level_prime : p.Prime
  T_level_sq : T p * T p = 1
  T_level_comm : ∀ n, T p * T n = T n * T p
  T_level_mul : ∀ m, T (p * m) = T p * T m
  photon_level : T p *ᵥ photon H = photon H

variable {p : ℕ} (B : BrandtTower p)

/-! ### The Eichler inner product -/

/-- The tower's inner product. -/
def ip (u v : Fin B.H → ℂ) : ℂ := eip B.weight u v

lemma ip_def (u v : Fin B.H → ℂ) :
    B.ip u v = ∑ i, (starRingEnd ℂ) (u i) * v i * (((B.weight i)⁻¹ : ℝ) : ℂ) := rfl

lemma ip_add_right (u v w : Fin B.H → ℂ) : B.ip u (v + w) = B.ip u v + B.ip u w := by
  simp only [ip_def, Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib]

lemma ip_sub_right (u v w : Fin B.H → ℂ) : B.ip u (v - w) = B.ip u v - B.ip u w := by
  simp only [ip_def, Pi.sub_apply, mul_sub, sub_mul, Finset.sum_sub_distrib]

lemma ip_smul_right (a : ℂ) (u v : Fin B.H → ℂ) : B.ip u (a • v) = a * B.ip u v := by
  simp only [ip_def, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => by ring

lemma ip_add_left (u v w : Fin B.H → ℂ) : B.ip (u + v) w = B.ip u w + B.ip v w := by
  simp only [ip_def, Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]

lemma ip_sub_left (u v w : Fin B.H → ℂ) : B.ip (u - v) w = B.ip u w - B.ip v w := by
  simp only [ip_def, Pi.sub_apply, map_sub, sub_mul, Finset.sum_sub_distrib]

lemma ip_smul_left (a : ℂ) (u v : Fin B.H → ℂ) :
    B.ip (a • u) v = (starRingEnd ℂ) a * B.ip u v := by
  simp only [ip_def, Pi.smul_apply, smul_eq_mul, map_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => by ring

lemma ip_conj (u v : Fin B.H → ℂ) : (starRingEnd ℂ) (B.ip u v) = B.ip v u := by
  simp only [ip_def, map_sum, map_mul, Complex.conj_conj, Complex.conj_ofReal]
  refine Finset.sum_congr rfl fun i _ => by ring

/-- `⟪v, v⟫` is a nonnegative real. -/
lemma ip_self_eq_re (v : Fin B.H → ℂ) :
    B.ip v v = (((∑ i, ‖v i‖ ^ 2 * (B.weight i)⁻¹ : ℝ)) : ℂ) := by
  simp only [ip_def]
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.conj_mul']

lemma ip_self_re_nonneg (v : Fin B.H → ℂ) : 0 ≤ (B.ip v v).re := by
  rw [ip_self_eq_re, Complex.ofReal_re]
  exact Finset.sum_nonneg fun i _ => mul_nonneg (sq_nonneg _) (inv_nonneg.2 (B.weight_pos i).le)

lemma ip_self_im (v : Fin B.H → ℂ) : (B.ip v v).im = 0 := by
  rw [ip_self_eq_re, Complex.ofReal_im]

/-! ### Self-adjointness and the photon -/

/-- **Eichler: every `T n` is self-adjoint.** -/
theorem ip_mulVec_left (n : ℕ) (u v : Fin B.H → ℂ) :
    B.ip (B.T n *ᵥ u) v = B.ip u (B.T n *ᵥ v) := by
  simp only [ip_def, Matrix.mulVec, dotProduct, map_sum, map_mul, B.T_star, Finset.sum_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  -- need `T n j i * w_j⁻¹ = T n i j * w_i⁻¹` (over ℂ)
  have hwi : ((B.weight i : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (B.weight_pos i).ne'
  have hwj : ((B.weight j : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (B.weight_pos j).ne'
  have he := B.eichler n i j
  have key : B.T n j i * (((B.weight j)⁻¹ : ℝ) : ℂ) = B.T n i j * (((B.weight i)⁻¹ : ℝ) : ℂ) := by
    push_cast
    have h1 : B.T n j i = B.T n i j * ((B.weight j : ℝ) : ℂ) * ((B.weight i : ℝ) : ℂ)⁻¹ := by
      rw [he]; field_simp
    rw [h1]; field_simp
  linear_combination ((starRingEnd ℂ) (u i) * v j) * key

/-- The photon mass `⟪𝟙, 𝟙⟫ = Σ 1/w_i`, as a real. -/
def mass : ℝ := ∑ i : Fin B.H, (B.weight i)⁻¹

lemma ip_photon_photon : B.ip (photon B.H) (photon B.H) = (B.mass : ℂ) := by
  simp [ip_def, photon, mass]

lemma mass_pos (hH : 0 < B.H) : 0 < B.mass :=
  Finset.sum_pos (fun i _ => inv_pos.2 (B.weight_pos i)) ⟨⟨0, hH⟩, Finset.mem_univ _⟩

/-- The photon eigenvalue is real: `σ₁(n)`. -/
def sigma (n : ℕ) : ℝ := ((ArithmeticFunction.sigma 1 n : ℕ) : ℝ)

lemma ip_photon_mulVec (n : ℕ) (hn : Nat.Coprime n p) (v : Fin B.H → ℂ) :
    B.ip (photon B.H) (B.T n *ᵥ v) = (sigma n : ℂ) * B.ip (photon B.H) v := by
  rw [← ip_mulVec_left, B.photon_eigen n hn, ip_smul_left, Complex.conj_ofReal]
  rfl

lemma ip_mulVec_photon (n : ℕ) (hn : Nat.Coprime n p) (v : Fin B.H → ℂ) :
    B.ip v (B.T n *ᵥ photon B.H) = (sigma n : ℂ) * B.ip v (photon B.H) := by
  rw [B.photon_eigen n hn, ip_smul_right]
  rfl

/-! ### The exact photon/cusp split -/

/-- The photon coefficient of `v`: `⟪𝟙, v⟫ / ⟪𝟙, 𝟙⟫`. -/
def photonCoeff (v : Fin B.H → ℂ) : ℂ := B.ip (photon B.H) v / (B.mass : ℂ)

/-- The cusp part of `v`: `v` minus its photon component. -/
def cusp (v : Fin B.H → ℂ) : Fin B.H → ℂ := v - B.photonCoeff v • photon B.H

lemma ip_photon_cusp (hH : 0 < B.H) (v : Fin B.H → ℂ) : B.ip (photon B.H) (B.cusp v) = 0 := by
  have hm : (B.mass : ℂ) ≠ 0 := by exact_mod_cast (B.mass_pos hH).ne'
  simp only [cusp, ip_sub_right, ip_smul_right, ip_photon_photon, photonCoeff]
  rw [div_mul_cancel₀ _ hm, sub_self]

lemma ip_cusp_photon (hH : 0 < B.H) (v : Fin B.H → ℂ) : B.ip (B.cusp v) (photon B.H) = 0 := by
  rw [← ip_conj, ip_photon_cusp B hH, map_zero]

lemma cusp_add_photon (v : Fin B.H → ℂ) : v = B.cusp v + B.photonCoeff v • photon B.H := by
  simp [cusp]

/-- **The exact split** (the thesis's `trace_mul_eq_photon_add_complement`, on one vector):
`⟪v, T n v⟫ = σ₁(n) ‖⟪𝟙, v⟫‖² / ⟪𝟙, 𝟙⟫ + ⟪v^c, T n v^c⟫`. -/
theorem ip_mulVec_split (hH : 0 < B.H) (n : ℕ) (hn : Nat.Coprime n p) (v : Fin B.H → ℂ) :
    B.ip v (B.T n *ᵥ v) =
      ((sigma n * ‖B.ip (photon B.H) v‖ ^ 2 / B.mass : ℝ) : ℂ) +
        B.ip (B.cusp v) (B.T n *ᵥ B.cusp v) := by
  have hm : (B.mass : ℂ) ≠ 0 := by exact_mod_cast (B.mass_pos hH).ne'
  set a := B.photonCoeff v with ha
  set c := B.cusp v with hc
  have hv : v = c + a • photon B.H := B.cusp_add_photon v
  have hTv : B.T n *ᵥ v = B.T n *ᵥ c + a • (B.T n *ᵥ photon B.H) := by
    rw [hv, Matrix.mulVec_add, Matrix.mulVec_smul]
  have h1 : B.ip c (photon B.H) = 0 := B.ip_cusp_photon hH v
  have h2 : B.ip (photon B.H) c = 0 := B.ip_photon_cusp hH v
  calc B.ip v (B.T n *ᵥ v)
      = B.ip (c + a • photon B.H) (B.T n *ᵥ c + a • (B.T n *ᵥ photon B.H)) := by rw [← hTv, ← hv]
    _ = B.ip c (B.T n *ᵥ c) + a * B.ip c (B.T n *ᵥ photon B.H)
          + (starRingEnd ℂ) a * B.ip (photon B.H) (B.T n *ᵥ c)
          + (starRingEnd ℂ) a * (a * B.ip (photon B.H) (B.T n *ᵥ photon B.H)) := by
        simp only [ip_add_left, ip_add_right, ip_smul_left, ip_smul_right]
        ring
    _ = B.ip c (B.T n *ᵥ c) + (starRingEnd ℂ) a * a * (sigma n : ℂ) * (B.mass : ℂ) := by
        rw [ip_mulVec_photon B n hn, ip_photon_mulVec B n hn, ip_photon_mulVec B n hn, h1, h2,
          ip_photon_photon]
        ring
    _ = ((sigma n * ‖B.ip (photon B.H) v‖ ^ 2 / B.mass : ℝ) : ℂ) + B.ip c (B.T n *ᵥ c) := by
        have : (starRingEnd ℂ) a * a = ((‖B.ip (photon B.H) v‖ ^ 2 / B.mass ^ 2 : ℝ) : ℂ) := by
          rw [ha, photonCoeff, Complex.conj_mul']
          push_cast
          rw [Complex.norm_div, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos (B.mass_pos hH)]
          push_cast
          ring
        rw [this]
        push_cast
        field_simp
        ring

/-- **Ramanujan at a prime, for every vector:** the cusp part of the pairing is at most `2√ℓ ⟪v^c, v^c⟫`. -/
theorem pairing_bound_prime (hH : 0 < B.H) {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓp : Nat.Coprime ℓ p)
    (v : Fin B.H → ℂ) :
    ‖B.ip v (B.T ℓ *ᵥ v) - ((sigma ℓ * ‖B.ip (photon B.H) v‖ ^ 2 / B.mass : ℝ) : ℂ)‖ ≤
      2 * Real.sqrt ℓ * (B.ip (B.cusp v) (B.cusp v)).re := by
  rw [B.ip_mulVec_split hH ℓ hℓp v, add_sub_cancel_left]
  exact B.ramanujan ℓ hℓ hℓp (B.cusp v) (B.ip_photon_cusp hH v)


/-! ### The Chebyshev bound for a symmetric operator (real-variable and spectral parts) -/

lemma abs_T_le (x : ℝ) (hx : |x| ≤ 1) (m : ℕ) : |(Polynomial.Chebyshev.T ℝ (m : ℤ)).eval x| ≤ 1 := by
  have h1 : -1 ≤ x := (abs_le.1 hx).1
  have h2 : x ≤ 1 := (abs_le.1 hx).2
  have := Polynomial.Chebyshev.T_real_cos (Real.arccos x) (m : ℤ)
  rw [Real.cos_arccos h1 h2] at this
  rw [this]
  exact Real.abs_cos_le_one _

lemma abs_U_le (x : ℝ) (hx : |x| ≤ 1) (n : ℕ) : |(Polynomial.Chebyshev.U ℝ (n : ℤ)).eval x| ≤ n + 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have := Polynomial.Chebyshev.U_eq_X_mul_U_add_T (R := ℝ) (n : ℤ)
    push_cast
    rw [this]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X]
    calc |x * (Polynomial.Chebyshev.U ℝ (n : ℤ)).eval x + (Polynomial.Chebyshev.T ℝ ((n : ℤ) + 1)).eval x|
        ≤ |x * (Polynomial.Chebyshev.U ℝ (n : ℤ)).eval x| + |(Polynomial.Chebyshev.T ℝ ((n : ℤ) + 1)).eval x| := abs_add_le _ _
      _ ≤ (n + 1) + 1 := by
        gcongr
        · rw [abs_mul]
          calc |x| * |(Polynomial.Chebyshev.U ℝ (n : ℤ)).eval x| ≤ 1 * (n + 1) := by gcongr
            _ = n + 1 := one_mul _
        · exact_mod_cast abs_T_le x hx (n + 1)

lemma seq_eq (c lam x : ℝ) (hlam : lam = 2 * c * x) (y : ℕ → ℂ)
    (h1 : y 1 = lam * y 0) (h2 : ∀ k, y (k + 2) = lam * y (k + 1) - ((c ^ 2 : ℝ) : ℂ) * y k) :
    ∀ k, y k = y 0 * ((c ^ k * (Polynomial.Chebyshev.U ℝ (k : ℤ)).eval x : ℝ) : ℂ) := by
  have key : ∀ k, y k = y 0 * ((c ^ k * (Polynomial.Chebyshev.U ℝ (k : ℤ)).eval x : ℝ) : ℂ) ∧
      y (k + 1) = y 0 * ((c ^ (k + 1) * (Polynomial.Chebyshev.U ℝ ((k + 1 : ℕ) : ℤ)).eval x : ℝ) : ℂ) := by
    intro k
    induction k with
    | zero =>
      refine ⟨by simp, ?_⟩
      rw [h1, hlam]
      simp [Polynomial.Chebyshev.U_one]
      ring
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      rw [h2 k, ih.1, ih.2]
      have hU := Polynomial.Chebyshev.U_add_two (R := ℝ) (k : ℤ)
      have e : ((k + 1 + 1 : ℕ) : ℤ) = (k : ℤ) + 2 := by push_cast; ring
      have e2 : (((k + 1 : ℕ) : ℤ)) = (k : ℤ) + 1 := by push_cast; ring
      rw [e, hU, e2]
      simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_ofNat]
      generalize (Polynomial.Chebyshev.U ℝ ((k : ℤ) + 1)).eval x = A
      generalize (Polynomial.Chebyshev.U ℝ (k : ℤ)).eval x = B
      rw [hlam]
      push_cast
      ring
  exact fun k => (key k).1

lemma chebyshev_vec_bound {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [FiniteDimensional ℂ F]
    (A : F →ₗ[ℂ] F) (hA : A.IsSymmetric) (c : ℝ) (hc : 0 < c)
    (hbd : ∀ v : F, ‖inner ℂ v (A v)‖ ≤ 2 * c * ‖v‖ ^ 2)
    (x : ℕ → F) (h1 : x 1 = A (x 0))
    (h2 : ∀ k, x (k + 2) = A (x (k + 1)) - ((c ^ 2 : ℝ) : ℂ) • x k) (k : ℕ) :
    ‖x k‖ ≤ (k + 1) * c ^ k * ‖x 0‖ := by
  set b := hA.eigenvectorBasis rfl with hb
  set lam := hA.eigenvalues rfl with hlam
  have hAb : ∀ i, A (b i) = (lam i : ℂ) • b i := fun i => hA.apply_eigenvectorBasis rfl i
  have hlam_le : ∀ i, |lam i| ≤ 2 * c := by
    intro i
    have := hbd (b i)
    rw [hAb, inner_smul_right, b.orthonormal.1 i] at this
    simpa using this
  have hcoord : ∀ i, ∀ j, inner ℂ (b i) (x j) =
      inner ℂ (b i) (x 0) * ((c ^ j * (Polynomial.Chebyshev.U ℝ (j : ℤ)).eval (lam i / (2 * c)) : ℝ) : ℂ) := by
    intro i
    have hx : lam i = 2 * c * (lam i / (2 * c)) := by field_simp
    refine seq_eq c (lam i) (lam i / (2 * c)) hx (fun j => inner ℂ (b i) (x j)) ?_ ?_
    · show inner ℂ (b i) (x 1) = _
      rw [h1, ← hA (b i) (x 0), hAb, inner_smul_left]
      simp
    · intro j
      show inner ℂ (b i) (x (j + 2)) = _
      rw [h2, inner_sub_right, inner_smul_right, ← hA (b i) (x (j + 1)), hAb, inner_smul_left]
      simp
  have hrbd : ∀ i, |c ^ k * (Polynomial.Chebyshev.U ℝ (k : ℤ)).eval (lam i / (2 * c))| ≤
      c ^ k * (k + 1) := by
    intro i
    have hx : |lam i / (2 * c)| ≤ 1 := by
      rw [abs_div, abs_of_pos (by positivity : (0:ℝ) < 2 * c), div_le_one (by positivity)]
      exact hlam_le i
    rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < c ^ k)]
    gcongr
    exact abs_U_le _ hx k
  have hsq : ‖x k‖ ^ 2 ≤ (c ^ k * (k + 1) * ‖x 0‖) ^ 2 := by
    rw [← b.sum_sq_norm_inner_right (x k), mul_pow, ← b.sum_sq_norm_inner_right (x 0),
      Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [hcoord i k, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, mul_comm]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hrbd i) 2) (sq_nonneg _)
  have := abs_le_of_sq_le_sq' hsq (by positivity)
  calc ‖x k‖ ≤ c ^ k * (k + 1) * ‖x 0‖ := this.2
    _ = (k + 1) * c ^ k * ‖x 0‖ := by ring

/-! ### Transport to Mathlib's Euclidean space -/

/-- `√w_i`. -/
def sq (i : Fin B.H) : ℝ := Real.sqrt (B.weight i)

lemma sq_pos (i : Fin B.H) : 0 < B.sq i := Real.sqrt_pos.2 (B.weight_pos i)

lemma sq_mul_sq (i : Fin B.H) : B.sq i * B.sq i = B.weight i :=
  Real.mul_self_sqrt (B.weight_pos i).le

/-- `v ↦ (v_i / √w_i)`: the Eichler inner product becomes the standard one. -/
def toE : (Fin B.H → ℂ) →ₗ[ℂ] EuclideanSpace ℂ (Fin B.H) where
  toFun v := WithLp.toLp 2 (fun i => v i / (B.sq i : ℂ))
  map_add' u v := by ext i; simp [add_div]
  map_smul' a v := by ext i; simp [mul_div_assoc]

/-- The inverse of `toE`: `x ↦ (√w_i x_i)`. -/
def fromE : EuclideanSpace ℂ (Fin B.H) →ₗ[ℂ] (Fin B.H → ℂ) where
  toFun x := fun i => (B.sq i : ℂ) * x i
  map_add' u v := by ext i; simp [mul_add]
  map_smul' a v := by ext i; simp; ring

lemma toE_apply (v : Fin B.H → ℂ) (i : Fin B.H) : B.toE v i = v i / (B.sq i : ℂ) := rfl

lemma fromE_apply (x : EuclideanSpace ℂ (Fin B.H)) (i : Fin B.H) :
    B.fromE x i = (B.sq i : ℂ) * x i := rfl

lemma toE_fromE (x : EuclideanSpace ℂ (Fin B.H)) : B.toE (B.fromE x) = x := by
  ext i
  have : (B.sq i : ℂ) ≠ 0 := by exact_mod_cast (B.sq_pos i).ne'
  simp only [toE_apply, fromE_apply]
  field_simp

lemma fromE_toE (v : Fin B.H → ℂ) : B.fromE (B.toE v) = v := by
  ext i
  have : (B.sq i : ℂ) ≠ 0 := by exact_mod_cast (B.sq_pos i).ne'
  simp only [toE_apply, fromE_apply]
  field_simp

lemma ip_eq_inner (u v : Fin B.H → ℂ) : B.ip u v = inner ℂ (B.toE u) (B.toE v) := by
  rw [ip_def, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct, toE_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hs : (B.sq i : ℂ) ≠ 0 := by exact_mod_cast (B.sq_pos i).ne'
  have hw : ((B.weight i : ℝ) : ℂ) = (B.sq i : ℂ) * (B.sq i : ℂ) := by
    rw [← Complex.ofReal_mul, B.sq_mul_sq]
  change (starRingEnd ℂ) (u i) * v i * (((B.weight i)⁻¹ : ℝ) : ℂ) =
    v i / (B.sq i : ℂ) * star (u i / (B.sq i : ℂ))
  simp only [Complex.star_def, map_div₀, Complex.conj_ofReal]
  push_cast
  rw [hw]
  field_simp


lemma ip_self_re_eq (v : Fin B.H → ℂ) : (B.ip v v).re = ‖B.toE v‖ ^ 2 := by
  rw [ip_eq_inner, inner_self_eq_norm_sq_to_K]
  norm_cast

/-- `T n` in the Euclidean model: `toE ∘ T n ∘ fromE`. -/
def Op (n : ℕ) : EuclideanSpace ℂ (Fin B.H) →ₗ[ℂ] EuclideanSpace ℂ (Fin B.H) :=
  B.toE ∘ₗ Matrix.mulVecLin (B.T n) ∘ₗ B.fromE

lemma Op_toE (n : ℕ) (v : Fin B.H → ℂ) : B.Op n (B.toE v) = B.toE (B.T n *ᵥ v) := by
  simp [Op, fromE_toE]

/-- Eichler self-adjointness, in Mathlib's `IsSymmetric` form. -/
lemma Op_isSymmetric (n : ℕ) : (B.Op n).IsSymmetric := by
  intro x y
  have := B.ip_mulVec_left n (B.fromE x) (B.fromE y)
  rw [ip_eq_inner, ip_eq_inner, toE_fromE] at this
  have hx : B.Op n x = B.toE (B.T n *ᵥ B.fromE x) := rfl
  have hy : B.Op n y = B.toE (B.T n *ᵥ B.fromE y) := rfl
  rw [hx, hy]
  rw [toE_fromE] at this
  exact this

/-- The cusp space in the Euclidean model: the orthogonal complement of the photon. -/
def K : Submodule ℂ (EuclideanSpace ℂ (Fin B.H)) := (ℂ ∙ B.toE (photon B.H))ᗮ

lemma mem_K {x : EuclideanSpace ℂ (Fin B.H)} : x ∈ B.K ↔ B.ip (photon B.H) (B.fromE x) = 0 := by
  rw [K, Submodule.mem_orthogonal_singleton_iff_inner_right, ip_eq_inner, toE_fromE]

lemma mem_K_toE {w : Fin B.H → ℂ} : B.toE w ∈ B.K ↔ B.ip (photon B.H) w = 0 := by
  rw [mem_K, fromE_toE]

/-- The cusp space is invariant under every `T n`, `n` coprime to the level. -/
lemma ip_photon_mulVec_cusp (n : ℕ) (hn : Nat.Coprime n p) (w : Fin B.H → ℂ)
    (hw : B.ip (photon B.H) w = 0) : B.ip (photon B.H) (B.T n *ᵥ w) = 0 := by
  rw [ip_photon_mulVec B n hn, hw, mul_zero]

lemma Op_mapsTo_K (n : ℕ) (hn : Nat.Coprime n p) : Set.MapsTo (B.Op n) B.K B.K := by
  intro x hx
  rw [SetLike.mem_coe, mem_K] at hx ⊢
  have : B.Op n x = B.toE (B.T n *ᵥ B.fromE x) := rfl
  rw [this, fromE_toE]
  exact B.ip_photon_mulVec_cusp n hn _ hx

/-- **Operator-norm bound on the cusp space at a prime power** (Hecke/Chebyshev): for `ℓ` prime to the level and
`w` in the cusp space, `‖T(ℓ^k) w‖ ≤ (k+1) ℓ^{k/2} ‖w‖` in the Eichler norm. -/
theorem prime_pow_norm_bound {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓp : Nat.Coprime ℓ p) (w : Fin B.H → ℂ)
    (hw : B.ip (photon B.H) w = 0) (k : ℕ) :
    ‖B.toE (B.T (ℓ ^ k) *ᵥ w)‖ ≤ (k + 1) * Real.sqrt ℓ ^ k * ‖B.toE w‖ := by
  have hc : 0 < Real.sqrt ℓ := Real.sqrt_pos.2 (by exact_mod_cast hℓ.pos)
  have hc2 : Real.sqrt ℓ ^ 2 = (ℓ : ℝ) := Real.sq_sqrt (by positivity)
  have hmem : ∀ k : ℕ, B.toE (B.T (ℓ ^ k) *ᵥ w) ∈ B.K := fun k =>
    (B.mem_K_toE).2 (B.ip_photon_mulVec_cusp _ (Nat.Coprime.pow_left k hℓp) w hw)
  have hmapsto := B.Op_mapsTo_K ℓ hℓp
  let A : B.K →ₗ[ℂ] B.K := (B.Op ℓ).restrict hmapsto
  have hAsymm := (B.Op_isSymmetric ℓ).restrict_invariant hmapsto
  have hAcoe : ∀ y : B.K, ((A y : B.K) : EuclideanSpace ℂ (Fin B.H)) = B.Op ℓ y := fun y => rfl
  let xs : ℕ → B.K := fun k => ⟨B.toE (B.T (ℓ ^ k) *ᵥ w), hmem k⟩
  have h0 : ((xs 0 : B.K) : EuclideanSpace ℂ (Fin B.H)) = B.toE w := by
    simp [xs, B.T_one]
  have h1 : xs 1 = A (xs 0) := by
    apply Subtype.ext
    rw [hAcoe]
    show B.toE (B.T (ℓ ^ 1) *ᵥ w) = B.Op ℓ (B.toE (B.T (ℓ ^ 0) *ᵥ w))
    rw [Op_toE]
    simp [B.T_one]
  have h2 : ∀ k, xs (k + 2) = A (xs (k + 1)) - ((Real.sqrt ℓ ^ 2 : ℝ) : ℂ) • xs k := by
    intro k
    apply Subtype.ext
    rw [Submodule.coe_sub, Submodule.coe_smul, hAcoe]
    show B.toE (B.T (ℓ ^ (k + 2)) *ᵥ w) = B.Op ℓ (B.toE (B.T (ℓ ^ (k + 1)) *ᵥ w)) -
      ((Real.sqrt ℓ ^ 2 : ℝ) : ℂ) • B.toE (B.T (ℓ ^ k) *ᵥ w)
    rw [Op_toE, hc2, B.T_rec ℓ k hℓ hℓp, Matrix.sub_mulVec, Matrix.mulVec_mulVec,
      Matrix.smul_mulVec, map_sub, map_smul]
  have hbd : ∀ v : B.K, ‖inner ℂ v (A v)‖ ≤ 2 * Real.sqrt ℓ * ‖v‖ ^ 2 := by
    intro v
    obtain ⟨v, hv⟩ := v
    have hu : B.ip (photon B.H) (B.fromE v) = 0 := (B.mem_K).1 hv
    have hvE : B.toE (B.fromE v) = v := toE_fromE B v
    have := B.ramanujan ℓ hℓ hℓp (B.fromE v) hu
    have e1 : inner ℂ v (B.Op ℓ v) = B.ip (B.fromE v) (B.T ℓ *ᵥ B.fromE v) := by
      rw [ip_eq_inner, ← Op_toE, hvE]
    have e2 : ‖v‖ ^ 2 = (B.ip (B.fromE v) (B.fromE v)).re := by rw [ip_self_re_eq, hvE]
    show ‖inner ℂ v (B.Op ℓ v)‖ ≤ 2 * Real.sqrt ℓ * ‖v‖ ^ 2
    rw [e1, e2]
    exact this
  have := chebyshev_vec_bound A hAsymm (Real.sqrt ℓ) hc hbd xs h1 h2 k
  have e : ‖xs k‖ = ‖B.toE (B.T (ℓ ^ k) *ᵥ w)‖ := rfl
  have e0 : ‖xs 0‖ = ‖B.toE w‖ := by rw [← h0]; rfl
  rw [e, e0] at this
  exact this


lemma sqrt_natCast_pow (ℓ k : ℕ) : Real.sqrt ((ℓ ^ k : ℕ) : ℝ) = Real.sqrt ℓ ^ k := by
  rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity), ← mul_pow,
    Real.mul_self_sqrt (by positivity)]
  push_cast
  rfl

/-- **Operator-norm Deligne bound on the cusp space, every positive index prime to the level**:
`‖T n w‖ ≤ d(n) √n ‖w‖` in the Eichler norm. Prime powers by `prime_pow_norm_bound`; general `n` by `T_mul` and
the multiplicativity of `d` and `√·`. -/
theorem cusp_norm_bound (n : ℕ) (hn0 : 0 < n) (hn : Nat.Coprime n p) (w : Fin B.H → ℂ)
    (hw : B.ip (photon B.H) w = 0) :
    ‖B.toE (B.T n *ᵥ w)‖ ≤ (n.divisors.card : ℝ) * Real.sqrt n * ‖B.toE w‖ := by
  induction n using Nat.recOnPosPrimePosCoprime generalizing w with
  | prime_pow ℓ k hℓ hk =>
    have hℓp : Nat.Coprime ℓ p := Nat.Coprime.coprime_dvd_left (dvd_pow_self ℓ hk.ne') hn
    have := B.prime_pow_norm_bound hℓ hℓp w hw k
    have hd : (ℓ ^ k).divisors.card = k + 1 := by
      rw [← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow hℓ]
    rw [hd, sqrt_natCast_pow]
    exact_mod_cast this
  | zero => exact absurd hn0 (lt_irrefl 0)
  | one =>
    simp [B.T_one]
  | coprime a b ha hb hab iha ihb =>
    have hap : Nat.Coprime a p := Nat.Coprime.coprime_mul_right hn
    have hbp : Nat.Coprime b p := Nat.Coprime.coprime_mul_left hn
    have h1 := ihb (by omega) hbp w hw
    have hw' : B.ip (photon B.H) (B.T b *ᵥ w) = 0 := B.ip_photon_mulVec_cusp b hbp w hw
    have h2 := iha (by omega) hap (B.T b *ᵥ w) hw'
    rw [B.T_mul a b hab, ← Matrix.mulVec_mulVec]
    rw [Nat.Coprime.card_divisors_mul hab, Nat.cast_mul, Nat.cast_mul, Real.sqrt_mul (by positivity)]
    calc ‖B.toE (B.T a *ᵥ (B.T b *ᵥ w))‖
        ≤ (a.divisors.card : ℝ) * Real.sqrt a * ‖B.toE (B.T b *ᵥ w)‖ := h2
      _ ≤ (a.divisors.card : ℝ) * Real.sqrt a * ((b.divisors.card : ℝ) * Real.sqrt b * ‖B.toE w‖) := by
          gcongr
      _ = _ := by ring

/-- The cusp bound for every **positive** index prime to the level, fully proved. -/
theorem cusp_bound_all_pos (n : ℕ) (hn0 : 0 < n) (hn : Nat.Coprime n p) (w : Fin B.H → ℂ)
    (hw : B.ip (photon B.H) w = 0) :
    ‖B.ip w (B.T n *ᵥ w)‖ ≤ (n.divisors.card : ℝ) * Real.sqrt n * (B.ip w w).re := by
  have h := B.cusp_norm_bound n hn0 hn w hw
  rw [ip_eq_inner, ip_self_re_eq]
  calc ‖inner ℂ (B.toE w) (B.toE (B.T n *ᵥ w))‖ ≤ ‖B.toE w‖ * ‖B.toE (B.T n *ᵥ w)‖ :=
        norm_inner_le_norm _ _
    _ ≤ ‖B.toE w‖ * ((n.divisors.card : ℝ) * Real.sqrt n * ‖B.toE w‖) := by gcongr
    _ = _ := by ring

/-- **Deligne at every index from Ramanujan at the primes.** On the cusp space,
`‖⟪w, T n w⟫‖ ≤ d(n) √n ⟪w, w⟫` for every `n` coprime to `p`. Classical (Hecke), proved here for every `n ≥ 1`
(`cusp_bound_all_pos`): in the Euclidean model (`toE`) the cusp space is the orthogonal complement of the photon,
`T ℓ` restricts to a symmetric operator on it with numerical radius `≤ 2√ℓ` (the `ramanujan` field), and by `T_rec`
the orbit `k ↦ T(ℓ^k) w` is the Chebyshev recursion `ℓ^{k/2} U_k(T ℓ / 2√ℓ) w`; the eigenbasis of the symmetric
operator and `|U_k| ≤ k + 1` on `[-1, 1]` give `‖T(ℓ^k) w‖ ≤ (k+1) ℓ^{k/2} ‖w‖` (`prime_pow_norm_bound`), and
`T_mul` with the multiplicativity of `d` and `√·` extends it to all `n` (`cusp_norm_bound`). The one case not covered
is the degenerate index `n = 0` (only when `p = 1`), which the structure fields do not constrain
(`cusp_bound_zero_index`, a named sorry whose statement is false in general: the fix is a hypothesis `0 < n`). -/
theorem cusp_bound_all (n : ℕ) (hn0 : 0 < n) (hn : Nat.Coprime n p) (w : Fin B.H → ℂ)
    (hw : B.ip (photon B.H) w = 0) :
    ‖B.ip w (B.T n *ᵥ w)‖ ≤ (n.divisors.card : ℝ) * Real.sqrt n * (B.ip w w).re :=
  B.cusp_bound_all_pos n hn0 hn w hw

/-- **The coefficient bound of a pairing**, as `CMWindow.Level.norm_coeff_le_deligne` states it in spectral form:
photon term plus `d(n)√n` times the cusp mass. -/
theorem pairing_bound (hH : 0 < B.H) (n : ℕ) (hn0 : 0 < n) (hn : Nat.Coprime n p) (v : Fin B.H → ℂ) :
    ‖B.ip v (B.T n *ᵥ v)‖ ≤
      sigma n * ‖B.ip (photon B.H) v‖ ^ 2 / B.mass
        + (n.divisors.card : ℝ) * Real.sqrt n * (B.ip (B.cusp v) (B.cusp v)).re := by
  rw [B.ip_mulVec_split hH n hn v]
  refine (norm_add_le _ _).trans (add_le_add ?_ (B.cusp_bound_all n hn0 hn _ (B.ip_photon_cusp hH v)))
  rw [Complex.norm_real, Real.norm_eq_abs]
  apply le_of_eq
  apply abs_of_nonneg
  have : 0 ≤ sigma n := by unfold sigma; positivity
  have := B.mass_pos hH
  positivity

end Bridge.BrandtTower

end

end BrandtBridge

#print axioms BrandtBridge.Bridge.BrandtTower.ip_mulVec_left
#print axioms BrandtBridge.Bridge.BrandtTower.ip_mulVec_split
#print axioms BrandtBridge.Bridge.BrandtTower.pairing_bound_prime
#print axioms BrandtBridge.Bridge.BrandtTower.pairing_bound
#print axioms BrandtBridge.Bridge.BrandtTower.cusp_bound_all_pos
