-- VENDORED from intake/raw/plans_2026-11-08/connes_quadratic/Toeplitz.lean@bd42e16f (whole file, sealed as it is; source sha256 5a2015a0b27e989cf9ade3bef2c80d5a161f7e50db92aace38925bc7f52916ca): only the import lines are mapped to the
-- build's modules.
-- Generator: scripts/seal_whole.py. Do not edit; regenerate.
import Mathlib
import Theorems.Thm_RH_ConnectLeeYang_rh_of_leeYang_approximants

/-!
# Toeplitz: the kernel polynomial of a positive semidefinite Toeplitz matrix has its zeros on the unit circle

Tom: "okkay formalize and see how they compare to the sealed and intake", "we have the lean mcp".

Source: Connes–van Suijlekom, *Quadratic forms, real zeros and echoes of the spectral action*, arXiv:2511.23257v1
(`literature/papers/connes2025quadraticforms.pdf`), Corollary 1.1 (p. 2) = Proposition 2.2 (p. 4), the Carathéodory–Fejér
corollary: a Hermitian positive semidefinite Toeplitz matrix `T ∈ M_{n+1}(ℂ)` of rank `n`, `ξ ∈ ker T`, then every zero of
`P(z) = Σ ξ_j z^j` lies on the unit circle. "Rank `n`" is stated here as: the kernel is the line through `ξ ≠ 0`.

Proof (not the paper's, which goes through the GNS representation of `C[X, X⁻¹]/(P)`): write `P = (z - z₀) R`, so
`ξ = sh r - z₀ r` with `r` the coefficients of `R` and `sh` the forward shift. A Toeplitz form is shift invariant
(`form_sh`), so with `A = ⟨r, T r⟩`, `B = ⟨r, T sh r⟩`, the two equations `⟨r, T ξ⟩ = 0`, `⟨sh r, T ξ⟩ = 0` read
`B = z₀ A`, `A = z₀ conj B`, hence `(1 - |z₀|²) A = 0`; `A ≠ 0` because `r ∉ ker T` (`last_ne_zero`: the last coordinate of
`ξ` is nonzero, while that of `r` is zero).

Intake (not built). Compile from the repository root: `lake env lean intake/raw/plans_2026-11-08/connes_quadratic/Toeplitz.lean`.
-/

open Matrix Polynomial
open scoped ComplexOrder

namespace RH.ConnesVSQuad

/-- The `(n+1) × (n+1)` Toeplitz matrix with symbol `c`: entry `(i, j)` is `c (j - i)`. -/
def toep (n : ℕ) (c : ℤ → ℂ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  fun i j => c ((j : ℤ) - (i : ℤ))

/-- The forward shift of a vector of length `n + 1`: `(sh u)₀ = 0`, `(sh u)_{i+1} = u_i`. -/
def sh {n : ℕ} (u : Fin (n + 1) → ℂ) : Fin (n + 1) → ℂ :=
  Fin.cons (0 : ℂ) (fun i : Fin n => u i.castSucc)

/-- The kernel polynomial `P(z) = Σ_j ξ_j z^j`. -/
noncomputable def kpoly {n : ℕ} (ξ : Fin (n + 1) → ℂ) : ℂ[X] :=
  ∑ j : Fin (n + 1), C (ξ j) * X ^ (j : ℕ)

lemma sh_zero {n : ℕ} (u : Fin (n + 1) → ℂ) : sh u 0 = 0 := by simp [sh]

lemma sh_succ {n : ℕ} (u : Fin (n + 1) → ℂ) (i : Fin n) : sh u i.succ = u i.castSucc := by
  simp [sh]

/-- A Toeplitz form does not see a shift: if `u` and `w` vanish at the last index,
`⟨sh u, T sh w⟩ = ⟨u, T w⟩`. -/
lemma form_sh {n : ℕ} (c : ℤ → ℂ) (u w : Fin (n + 1) → ℂ)
    (hu : u (Fin.last n) = 0) (hw : w (Fin.last n) = 0) :
    star (sh u) ⬝ᵥ toep n c *ᵥ sh w = star u ⬝ᵥ toep n c *ᵥ w := by
  simp only [dotProduct, mulVec, Pi.star_apply]
  conv_lhs => rw [Fin.sum_univ_succ]
  conv_rhs => rw [Fin.sum_univ_castSucc]
  simp only [sh_zero, sh_succ, star_zero, zero_mul, zero_add, hu, add_zero]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  conv_lhs => rw [Fin.sum_univ_succ]
  conv_rhs => rw [Fin.sum_univ_castSucc]
  simp only [sh_zero, sh_succ, mul_zero, zero_add, hw, add_zero, toep]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 2
  simp [Fin.val_succ]

/-- For a Hermitian matrix the sesquilinear form is conjugate-symmetric. -/
lemma star_form {ι : Type*} [Fintype ι] {M : Matrix ι ι ℂ} (hM : M.IsHermitian) (u v : ι → ℂ) :
    star (star u ⬝ᵥ M *ᵥ v) = star v ⬝ᵥ M *ᵥ u := by
  simp only [dotProduct, mulVec, Pi.star_apply, star_sum, star_mul', star_star, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [← hM.apply j i, star_star]
  ring

lemma kpoly_coeff {n : ℕ} (ξ : Fin (n + 1) → ℂ) (j : Fin (n + 1)) : (kpoly ξ).coeff j = ξ j := by
  simp only [kpoly, finsetSum_coeff, coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single j]
  · simp
  · intro k _ hk
    rw [if_neg]
    exact fun h => hk (Fin.ext h.symm)
  · simp

lemma kpoly_natDegree_le {n : ℕ} (ξ : Fin (n + 1) → ℂ) : (kpoly ξ).natDegree ≤ n := by
  unfold kpoly
  refine natDegree_sum_le_of_forall_le _ _ fun j _ => ?_
  exact (natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.mp j.2)

lemma kpoly_eval {n : ℕ} (ξ : Fin (n + 1) → ℂ) (z : ℂ) :
    (kpoly ξ).eval z = ∑ j : Fin (n + 1), ξ j * z ^ (j : ℕ) := by
  simp [kpoly, eval_finsetSum]

/-- If a nonzero `ξ` spans the kernel of a positive semidefinite Toeplitz matrix, its last
coordinate is nonzero (so the kernel polynomial has full degree `n`). -/
lemma last_ne_zero {n : ℕ} (c : ℤ → ℂ) (hT : (toep n c).PosSemidef) (ξ : Fin (n + 1) → ℂ)
    (hξ : toep n c *ᵥ ξ = 0) (hξ0 : ξ ≠ 0)
    (hker : ∀ v, toep n c *ᵥ v = 0 → ∃ a : ℂ, v = a • ξ) : ξ (Fin.last n) ≠ 0 := by
  intro hlast
  have h0 : star (sh ξ) ⬝ᵥ toep n c *ᵥ sh ξ = 0 := by
    rw [form_sh c ξ ξ hlast hlast, hξ, dotProduct_zero]
  obtain ⟨a, ha⟩ := hker (sh ξ) ((hT.dotProduct_mulVec_zero_iff (sh ξ)).mp h0)
  apply hξ0
  by_cases ha0 : a = 0
  · subst ha0
    funext k
    refine Fin.lastCases ?_ (fun i => ?_) k
    · exact hlast
    · have := congrFun ha i.succ
      simpa [sh_succ] using this
  · funext k
    induction k using Fin.induction with
    | zero =>
      have := congrFun ha 0
      simp only [sh_zero, Pi.smul_apply, smul_eq_mul] at this
      exact (mul_eq_zero.mp this.symm).resolve_left ha0
    | succ i ih =>
      have := congrFun ha i.succ
      simp only [sh_succ, Pi.smul_apply, smul_eq_mul, ih] at this
      simpa using (mul_eq_zero.mp this.symm).resolve_left ha0

/-- If a nonzero `ξ` spans the kernel of a positive semidefinite `(n+1)`-square Toeplitz matrix, every zero of
`Σ_j ξ_j z^j` has modulus one. On the Lee–Yang route (`rh_of_leeYang_approximants`) this is what makes a Toeplitz
kernel polynomial an admissible approximant: zeros on the circle give both the disc and the self-inversion hypotheses. -/
theorem kernel_roots_on_circle {n : ℕ} (c : ℤ → ℂ) (hT : (toep n c).PosSemidef)
    (ξ : Fin (n + 1) → ℂ) (hξ : toep n c *ᵥ ξ = 0) (hξ0 : ξ ≠ 0)
    (hker : ∀ v, toep n c *ᵥ v = 0 → ∃ a : ℂ, v = a • ξ)
    (z : ℂ) (hz : ∑ j : Fin (n + 1), ξ j * z ^ (j : ℕ) = 0) : ‖z‖ = 1 := by
  have hroot : (kpoly ξ).IsRoot z := by simpa [IsRoot, kpoly_eval] using hz
  set R := kpoly ξ /ₘ (X - C z) with hRdef
  have hR : R * (X - C z) = kpoly ξ := by
    rw [mul_comm]; exact mul_divByMonic_eq_iff_isRoot.mpr hroot
  -- the quotient has degree `< n`
  have hRn : R.coeff n = 0 := by
    by_contra hne
    have hR0 : R ≠ 0 := fun h => hne (by simp [h])
    have hdeg : (R * (X - C z)).natDegree = R.natDegree + 1 := by
      rw [natDegree_mul hR0 (X_sub_C_ne_zero z), natDegree_X_sub_C]
    have h1 : n ≤ R.natDegree := le_natDegree_of_ne_zero hne
    have h2 := kpoly_natDegree_le ξ
    rw [← hR, hdeg] at h2
    omega
  set r : Fin (n + 1) → ℂ := fun j => R.coeff j with hrdef
  have hr_last : r (Fin.last n) = 0 := by simpa [r] using hRn
  -- `P = (X - z) R` in coefficients: `ξ = sh r - z r`
  have hξr : ξ = sh r - z • r := by
    funext j
    refine Fin.cases ?_ (fun i => ?_) j
    · have h := kpoly_coeff ξ 0
      rw [Fin.val_zero, ← hR, mul_coeff_zero] at h
      simp only [coeff_sub, coeff_X_zero, coeff_C_zero, zero_sub] at h
      simp only [Pi.sub_apply, sh_zero, Pi.smul_apply, smul_eq_mul, r, Fin.val_zero, ← h]
      ring
    · have h := kpoly_coeff ξ i.succ
      rw [Fin.val_succ, ← hR, coeff_mul_X_sub_C] at h
      simp only [Pi.sub_apply, sh_succ, Pi.smul_apply, smul_eq_mul, r, Fin.val_succ,
        Fin.val_castSucc, ← h]
      ring
  have hlast := last_ne_zero c hT ξ hξ hξ0 hker
  set A := star r ⬝ᵥ toep n c *ᵥ r with hAdef
  set B := star r ⬝ᵥ toep n c *ᵥ sh r with hBdef
  have hA : A ≠ 0 := by
    intro hA0
    obtain ⟨a, ha⟩ := hker r ((hT.dotProduct_mulVec_zero_iff r).mp hA0)
    have ha0 : a = 0 := by
      have := congrFun ha (Fin.last n)
      simp only [Pi.smul_apply, smul_eq_mul, hr_last] at this
      exact (mul_eq_zero.mp this.symm).resolve_right hlast
    rw [ha0, zero_smul] at ha
    apply hξ0
    rw [hξr, ha]
    funext j
    refine Fin.cases ?_ (fun i => ?_) j <;> simp [sh_zero, sh_succ]
  have e1 : B - z * A = 0 := by
    have h : star r ⬝ᵥ toep n c *ᵥ ξ = 0 := by rw [hξ, dotProduct_zero]
    rwa [hξr, mulVec_sub, mulVec_smul, dotProduct_sub, dotProduct_smul, smul_eq_mul] at h
  have e2 : A - z * star B = 0 := by
    have h : star (sh r) ⬝ᵥ toep n c *ᵥ ξ = 0 := by rw [hξ, dotProduct_zero]
    rwa [hξr, mulVec_sub, mulVec_smul, dotProduct_sub, dotProduct_smul, smul_eq_mul,
      form_sh c r r hr_last hr_last, ← star_form hT.1 r (sh r)] at h
  have hAreal : star A = A := star_form hT.1 r r
  have hkey : A = (Complex.normSq z : ℂ) * A := by
    have hB : B = z * A := by linear_combination e1
    calc A = z * star B := by linear_combination e2
      _ = z * (star z * star A) := by rw [hB, star_mul', mul_comm (star z)]
      _ = (Complex.normSq z : ℂ) * A := by
        rw [hAreal, ← Complex.mul_conj]; simp only [Complex.star_def]; ring
  have hn : (Complex.normSq z : ℂ) = 1 :=
    mul_right_cancel₀ hA (hkey.symm.trans (one_mul A).symm)
  have hn' : ‖z‖ ^ 2 = 1 := by
    rw [← Complex.normSq_eq_norm_sq]; exact_mod_cast hn
  nlinarith [norm_nonneg z]

/-- Shifting the diagonal keeps a matrix Toeplitz: `T - λ·1` has symbol `c - λ δ₀`. -/
lemma toep_sub_smul_one (n : ℕ) (c : ℤ → ℂ) (lam : ℂ) :
    toep n c - lam • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) =
      toep n (fun k => c k - if k = 0 then lam else 0) := by
  ext i j
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, toep]
  by_cases h : i = j
  · subst h; simp
  · have : (j : ℤ) - (i : ℤ) ≠ 0 := by
      intro h'; exact h (Fin.ext (by omega))
    simp [h, this]

/-- The lowest eigenvector of a Hermitian Toeplitz matrix: if `T - λ·1` is positive semidefinite and its kernel is the line
through `ξ`, every zero of `Σ ξ_j z^j` has modulus one. On the Lee–Yang route this applies to every Toeplitz section of
the Weil form (its matrix on lag-δ translates of one bump), with no positivity of the form itself. -/
theorem ground_state_roots_on_circle {n : ℕ} (c : ℤ → ℂ) (lam : ℂ)
    (hT : (toep n c - lam • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)).PosSemidef)
    (ξ : Fin (n + 1) → ℂ)
    (hξ : (toep n c - lam • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)) *ᵥ ξ = 0) (hξ0 : ξ ≠ 0)
    (hker : ∀ v, (toep n c - lam • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)) *ᵥ v = 0 →
      ∃ a : ℂ, v = a • ξ)
    (z : ℂ) (hz : ∑ j : Fin (n + 1), ξ j * z ^ (j : ℕ) = 0) : ‖z‖ = 1 := by
  rw [toep_sub_smul_one] at hT hξ hker
  exact kernel_roots_on_circle _ hT ξ hξ hξ0 hker z hz

/-- The kernel polynomial of a positive semidefinite Toeplitz matrix with one-dimensional kernel
satisfies both Lee–Yang hypotheses of `RH.ConnectLeeYang.rh_of_leeYang_approximants`: no zero in the
open unit disc, and the zero set is closed under `z ↦ 1 / conj z`. -/
theorem kernel_poly_leeYang {n : ℕ} (c : ℤ → ℂ) (hT : (toep n c).PosSemidef)
    (ξ : Fin (n + 1) → ℂ) (hξ : toep n c *ᵥ ξ = 0) (hξ0 : ξ ≠ 0)
    (hker : ∀ v, toep n c *ᵥ v = 0 → ∃ a : ℂ, v = a • ξ) :
    (∀ z : ℂ, ‖z‖ < 1 → ∑ j : Fin (n + 1), ξ j * z ^ (j : ℕ) ≠ 0) ∧
    (∀ z : ℂ, z ≠ 0 → ∑ j : Fin (n + 1), ξ j * z ^ (j : ℕ) = 0 →
      ∑ j : Fin (n + 1), ξ j * ((starRingEnd ℂ z)⁻¹) ^ (j : ℕ) = 0) := by
  refine ⟨fun z hz h0 => ?_, fun z _ h0 => ?_⟩
  · have := kernel_roots_on_circle c hT ξ hξ hξ0 hker z h0
    linarith
  · have h1 := kernel_roots_on_circle c hT ξ hξ hξ0 hker z h0
    have hz : (starRingEnd ℂ z)⁻¹ = z := by
      rw [Complex.inv_def, Complex.normSq_conj, Complex.conj_conj,
        Complex.normSq_eq_norm_sq, h1]
      simp
    rwa [hz]

/-- Toeplitz kernel polynomials as Lee–Yang approximants: if for each `k` the vector `ξ k` spans
the kernel of a positive semidefinite `(n k + 1)`-square Toeplitz matrix, and
`c k · P_k(e^{iσ_k t})` converges locally uniformly to `xiLine`, the Riemann Hypothesis holds.
Through `rh_of_leeYang_approximants`; besides the Toeplitz structure the one analytic hypothesis is `hconv`. -/
theorem rh_of_toeplitz_kernels (n : ℕ → ℕ) (sym : ℕ → ℤ → ℂ)
    (hT : ∀ k, (toep (n k) (sym k)).PosSemidef) (ξ : ∀ k, Fin (n k + 1) → ℂ)
    (hξ : ∀ k, toep (n k) (sym k) *ᵥ ξ k = 0) (hξ0 : ∀ k, ξ k ≠ 0)
    (hker : ∀ k v, toep (n k) (sym k) *ᵥ v = 0 → ∃ a : ℂ, v = a • ξ k)
    (c : ℕ → ℂ) (σ : ℕ → ℝ) (hσ : ∀ k, 0 < σ k) (hc : ∀ k, c k ≠ 0)
    (hconv : TendstoLocallyUniformly
      (fun k t => c k * ∑ j : Fin (n k + 1), ξ k j * (Complex.exp (Complex.I * (σ k : ℂ) * t)) ^ (j : ℕ))
      RH.ConnectLeeYang.xiLine Filter.atTop) :
    RiemannHypothesis :=
  RH.ConnectLeeYang.rh_of_leeYang_approximants
    (fun k z => ∑ j : Fin (n k + 1), ξ k j * z ^ (j : ℕ)) (fun k => by fun_prop) c σ hσ hc
    (fun k => (kernel_poly_leeYang (sym k) (hT k) (ξ k) (hξ k) (hξ0 k) (hker k)).1)
    (fun k => (kernel_poly_leeYang (sym k) (hT k) (ξ k) (hξ k) (hξ0 k) (hker k)).2) hconv

end RH.ConnesVSQuad

#print axioms RH.ConnesVSQuad.sh_zero
#print axioms RH.ConnesVSQuad.sh_succ
#print axioms RH.ConnesVSQuad.form_sh
#print axioms RH.ConnesVSQuad.star_form
#print axioms RH.ConnesVSQuad.kpoly_coeff
#print axioms RH.ConnesVSQuad.kpoly_natDegree_le
#print axioms RH.ConnesVSQuad.kpoly_eval
#print axioms RH.ConnesVSQuad.last_ne_zero
#print axioms RH.ConnesVSQuad.kernel_roots_on_circle
#print axioms RH.ConnesVSQuad.toep_sub_smul_one
#print axioms RH.ConnesVSQuad.ground_state_roots_on_circle
#print axioms RH.ConnesVSQuad.kernel_poly_leeYang
#print axioms RH.ConnesVSQuad.rh_of_toeplitz_kernels
