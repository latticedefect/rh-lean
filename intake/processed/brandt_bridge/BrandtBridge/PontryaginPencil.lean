import Mathlib
import BrandtBridge.BrandtTower

/-!
# The Brandt pencil form is a Pontryagin form with one negative square (2026-10-24)

For a Brandt tower `B` (level `p`) and a prime `ℓ ∤ p`, the **pencil form** on the Brandt module `V = ℂ^H` is
`pen ℓ u v = 4ℓ ⟪u, v⟫ − ⟪T ℓ u, T ℓ v⟫` (Eichler inner product `⟪·,·⟫`, conjugate-linear in the first slot).

In words:
* on the cusp hyperplane `⟪𝟙, w⟫ = 0` the form is `≥ 0` (Deligne at the prime `ℓ`: `‖T ℓ w‖ ≤ 2√ℓ ‖w‖`,
  from `cusp_norm_bound` with `d(ℓ) = 2`);
* on the photon `𝟙` it is `< 0`: `T ℓ 𝟙 = (ℓ+1) 𝟙` gives `pen ℓ 𝟙 𝟙 = −(ℓ−1)² ⟪𝟙,𝟙⟫`.

Hence `V` with `pen ℓ` has **no negative-definite plane** (`pen_noNegPlane`): any 2-dimensional subspace meets the cusp
hyperplane in a nonzero vector, where the form is `≥ 0`. This is the finite-level, Deligne-powered Π₁ (one negative
square) structure. Pure linear algebra then gives that the Gram matrix of **any finite family** of vectors under
`pen ℓ` has no negative-definite plane either (`gram_noNegPlane`, `pen_gram_noNegPlane`), i.e. at most one negative
eigenvalue (`le_one_negEigen_of_noNegPlane`, the Hermitian-matrix form).

**What is proved:** items 1-8 below, from `BrandtTower` (Ramanujan at the prime `ℓ` as the field `ramanujan`; Deligne is
the input there).

**What is NOT claimed:** that the Weil window form of `L(η)` is such a Gram matrix. That was measured false for the
natural recipes (`research/sage_2026-10-24/{pontryagin_index,gram_dual}/`); and the existential version ("the window
form is a Gram of Brandt vectors under some pencil") is, by Cholesky, equivalent to positive semidefiniteness for
the Gram of the plain form, so it would be a restatement.
-/

namespace BrandtBridge

noncomputable section
open scoped BigOperators
open Complex Matrix

namespace Bridge.BrandtTower

variable {p : ℕ} (B : BrandtTower p)

/-! ### 1. The pencil form -/

/-- **The pencil form** `pen ℓ u v = 4ℓ ⟪u, v⟫ − ⟪T ℓ u, T ℓ v⟫`. -/
def pen (ℓ : ℕ) (u v : Fin B.H → ℂ) : ℂ :=
  4 * (ℓ : ℂ) * B.ip u v - B.ip (B.T ℓ *ᵥ u) (B.T ℓ *ᵥ v)

lemma pen_add_left (ℓ : ℕ) (u u' v : Fin B.H → ℂ) :
    B.pen ℓ (u + u') v = B.pen ℓ u v + B.pen ℓ u' v := by
  simp only [pen, Matrix.mulVec_add, ip_add_left]; ring

lemma pen_smul_left (ℓ : ℕ) (a : ℂ) (u v : Fin B.H → ℂ) :
    B.pen ℓ (a • u) v = (starRingEnd ℂ) a * B.pen ℓ u v := by
  simp only [pen, Matrix.mulVec_smul, ip_smul_left]; ring

lemma pen_add_right (ℓ : ℕ) (u v v' : Fin B.H → ℂ) :
    B.pen ℓ u (v + v') = B.pen ℓ u v + B.pen ℓ u v' := by
  simp only [pen, Matrix.mulVec_add, ip_add_right]; ring

lemma pen_smul_right (ℓ : ℕ) (a : ℂ) (u v : Fin B.H → ℂ) :
    B.pen ℓ u (a • v) = a * B.pen ℓ u v := by
  simp only [pen, Matrix.mulVec_smul, ip_smul_right]; ring

lemma pen_conj (ℓ : ℕ) (u v : Fin B.H → ℂ) :
    (starRingEnd ℂ) (B.pen ℓ u v) = B.pen ℓ v u := by
  simp only [pen, map_sub, map_mul, ip_conj]
  have h4 : (starRingEnd ℂ) (4 : ℂ) = 4 := map_ofNat _ _
  have hl : (starRingEnd ℂ) (ℓ : ℂ) = ℓ := map_natCast _ _
  rw [h4, hl]

/-- `pen ℓ u u` is real. -/
lemma pen_self_re (ℓ : ℕ) (u : Fin B.H → ℂ) : B.pen ℓ u u = ((B.pen ℓ u u).re : ℂ) := by
  have h := B.pen_conj ℓ u u
  exact (Complex.conj_eq_iff_re.1 h).symm

lemma pen_self_im (ℓ : ℕ) (u : Fin B.H → ℂ) : (B.pen ℓ u u).im = 0 := by
  have h := B.pen_conj ℓ u u
  exact Complex.conj_eq_iff_im.1 h

lemma pen_zero_left (ℓ : ℕ) (v : Fin B.H → ℂ) : B.pen ℓ 0 v = 0 := by
  simp [pen, ip_def]

lemma pen_zero_zero (ℓ : ℕ) : B.pen ℓ 0 0 = 0 := B.pen_zero_left ℓ 0

lemma pen_self_re_eq (ℓ : ℕ) (w : Fin B.H → ℂ) :
    (B.pen ℓ w w).re = 4 * ℓ * ‖B.toE w‖ ^ 2 - ‖B.toE (B.T ℓ *ᵥ w)‖ ^ 2 := by
  have h1 := B.ip_self_re_eq w
  have h2 := B.ip_self_re_eq (B.T ℓ *ᵥ w)
  have : (B.pen ℓ w w).re = 4 * ℓ * (B.ip w w).re - (B.ip (B.T ℓ *ᵥ w) (B.T ℓ *ᵥ w)).re := by
    simp only [pen, Complex.sub_re]
    have : (4 * (ℓ : ℂ) * B.ip w w).re = 4 * ℓ * (B.ip w w).re := by
      have e : (4 * (ℓ : ℂ)) = ((4 * ℓ : ℝ) : ℂ) := by push_cast; ring
      rw [e, Complex.re_ofReal_mul]
    rw [this]
  rw [this, h1, h2]

/-! ### 2. Nonnegative on the cusp space -/

/-- **Nonnegative on the cusp hyperplane** (Deligne at the prime `ℓ`). -/
theorem pen_cusp_nonneg (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓp : Nat.Coprime ℓ p) (w : Fin B.H → ℂ)
    (hw : B.ip (photon B.H) w = 0) : 0 ≤ (B.pen ℓ w w).re := by
  have h := B.cusp_norm_bound ℓ hℓ.pos hℓp w hw
  have hd : (ℓ.divisors.card : ℝ) = 2 := by
    rw [Nat.Prime.divisors hℓ]
    have : ({1, ℓ} : Finset ℕ).card = 2 := Finset.card_pair hℓ.one_lt.ne
    exact_mod_cast this
  rw [hd] at h
  rw [pen_self_re_eq]
  have hs : Real.sqrt ℓ ^ 2 = ℓ := Real.sq_sqrt (by positivity)
  have h0 : 0 ≤ ‖B.toE (B.T ℓ *ᵥ w)‖ := norm_nonneg _
  have h2 : ‖B.toE (B.T ℓ *ᵥ w)‖ ^ 2 ≤ (2 * Real.sqrt ℓ * ‖B.toE w‖) ^ 2 :=
    pow_le_pow_left₀ h0 h 2
  have : (2 * Real.sqrt ℓ * ‖B.toE w‖) ^ 2 = 4 * ℓ * ‖B.toE w‖ ^ 2 := by
    rw [mul_pow, mul_pow, hs]; ring
  linarith

/-! ### 3. The photon is an eigenvector at a prime -/

/-- `T ℓ 𝟙 = (ℓ + 1) 𝟙` at a prime `ℓ ∤ p`. -/
theorem T_photon (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓp : Nat.Coprime ℓ p) :
    B.T ℓ *ᵥ photon B.H = ((ℓ : ℂ) + 1) • photon B.H := by
  rw [B.photon_eigen ℓ hℓp]
  congr 1
  have : ArithmeticFunction.sigma 1 ℓ = ℓ + 1 := by
    rw [ArithmeticFunction.sigma_one_apply, Nat.Prime.sum_divisors hℓ]
  rw [this]
  push_cast
  ring

/-! ### 4. Negative on the photon -/

/-- `pen ℓ 𝟙 𝟙 = −(ℓ−1)² ⟪𝟙, 𝟙⟫`. -/
theorem pen_photon (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓp : Nat.Coprime ℓ p) :
    (B.pen ℓ (photon B.H) (photon B.H)).re = -((ℓ : ℝ) - 1) ^ 2 * B.mass := by
  have h : B.pen ℓ (photon B.H) (photon B.H) = (((-((ℓ : ℝ) - 1) ^ 2 * B.mass : ℝ)) : ℂ) := by
    simp only [pen, B.T_photon ℓ hℓ hℓp, ip_smul_left, ip_smul_right, ip_photon_photon]
    push_cast
    simp only [map_add, map_natCast, map_one]
    ring
  rw [h, Complex.ofReal_re]

theorem pen_photon_neg (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓp : Nat.Coprime ℓ p) (hH : 0 < B.H) :
    (B.pen ℓ (photon B.H) (photon B.H)).re < 0 := by
  rw [B.pen_photon ℓ hℓ hℓp]
  have hm := B.mass_pos hH
  have h1 : (1 : ℝ) < ℓ := by exact_mod_cast hℓ.one_lt
  have : 0 < ((ℓ : ℝ) - 1) ^ 2 := by nlinarith
  nlinarith

/-! ### 5. Negative planes -/

/-- A negative-definite plane for `f` spanned by `u, v` in an arbitrary `ℂ`-module. -/
def NegPlaneG {V : Type*} [AddCommGroup V] [Module ℂ V] (f : V → V → ℂ) (u v : V) : Prop :=
  LinearIndependent ℂ ![u, v] ∧ ∀ a b : ℂ, (a, b) ≠ 0 → (f (a • u + b • v) (a • u + b • v)).re < 0

/-- A negative-definite plane for `f` on the Brandt module, spanned by `u, v`. -/
def NegPlane (f : (Fin B.H → ℂ) → (Fin B.H → ℂ) → ℂ) (u v : Fin B.H → ℂ) : Prop :=
  LinearIndependent ℂ ![u, v] ∧ ∀ a b : ℂ, (a, b) ≠ 0 → (f (a • u + b • v) (a • u + b • v)).re < 0

/-- No negative-definite plane. -/
def NoNegPlane (f : (Fin B.H → ℂ) → (Fin B.H → ℂ) → ℂ) : Prop := ∀ u v, ¬ NegPlane B f u v

/-! ### 6. The theorem: one negative square -/

/-- **The Brandt module with the pencil form has one negative square**: no 2-dimensional subspace is
negative definite. A plane meets the cusp hyperplane `ip 𝟙 · = 0` in a nonzero vector, where `pen ≥ 0`. -/
theorem pen_noNegPlane (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓp : Nat.Coprime ℓ p) (hH : 0 < B.H) :
    ∀ u v, ¬ NegPlane B (B.pen ℓ) u v := by
  intro u v ⟨_, hneg⟩
  set α := B.ip (photon B.H) u with hα
  set β := B.ip (photon B.H) v with hβ
  -- a nonzero (a, b) with a α + b β = 0
  obtain ⟨a, b, hab, hz⟩ : ∃ a b : ℂ, (a, b) ≠ 0 ∧ a * α + b * β = 0 := by
    by_cases h : α = 0 ∧ β = 0
    · exact ⟨1, 0, by simp, by rw [h.1]; simp⟩
    · refine ⟨β, -α, ?_, by ring⟩
      intro h0
      apply h
      have h1 : β = 0 := congrArg Prod.fst h0
      have h2 : -α = 0 := congrArg Prod.snd h0
      exact ⟨neg_eq_zero.1 h2, h1⟩
  have hw : B.ip (photon B.H) (a • u + b • v) = 0 := by
    rw [ip_add_right, ip_smul_right, ip_smul_right]; exact hz
  have h1 := B.pen_cusp_nonneg ℓ hℓ hℓp _ hw
  have h2 := hneg a b hab
  linarith

/-! ### 7. Gram matrices -/

/-- The Gram form of a family `vec : Fin m → V`: `(a, b) ↦ f (Σ aᵢ vecᵢ) (Σ bᵢ vecᵢ)`. -/
def gramForm {V : Type*} [AddCommGroup V] [Module ℂ V] (f : V → V → ℂ) {m : ℕ} (vec : Fin m → V) :
    (Fin m → ℂ) → (Fin m → ℂ) → ℂ :=
  fun a b => f (∑ i, a i • vec i) (∑ i, b i • vec i)

lemma gram_comb {V : Type*} [AddCommGroup V] [Module ℂ V] {m : ℕ} (vec : Fin m → V)
    (a b : Fin m → ℂ) (c d : ℂ) :
    ∑ i, (c • a + d • b) i • vec i = c • ∑ i, a i • vec i + d • ∑ i, b i • vec i := by
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_smul, mul_smul, Finset.sum_add_distrib,
    Finset.smul_sum]

/-- **Gram matrices inherit the bound.** If `f` (with `f 0 0 = 0`; this hypothesis is needed, otherwise a constant
negative `f` on the zero family is a counterexample) has no negative-definite plane, then neither does the Gram form of
any finite family. -/
theorem gram_noNegPlane {V : Type*} [AddCommGroup V] [Module ℂ V] (f : V → V → ℂ) (h0 : f 0 0 = 0)
    (hf : ∀ u v : V, ¬ NegPlaneG f u v) {m : ℕ} (vec : Fin m → V) :
    ∀ a b : Fin m → ℂ, ¬ NegPlaneG (gramForm f vec) a b := by
  intro a b ⟨hind, hneg⟩
  set A := ∑ i, a i • vec i with hA
  set Bv := ∑ i, b i • vec i with hBv
  have hcomb : ∀ c d : ℂ, gramForm f vec (c • a + d • b) (c • a + d • b) =
      f (c • A + d • Bv) (c • A + d • Bv) := by
    intro c d
    simp only [gramForm, gram_comb]
    rfl
  apply hf A Bv
  refine ⟨?_, ?_⟩
  · rw [LinearIndependent.pair_iff]
    intro s t hst
    by_contra hne
    have hne' : (s, t) ≠ 0 := by
      intro h; apply hne; exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
    have := hneg s t hne'
    rw [hcomb, hst, h0] at this
    simp at this
  · intro c d hcd
    have := hneg c d hcd
    rwa [hcomb] at this

/-- The Brandt-module version: `NoNegPlane B f` for `f` with `f 0 0 = 0`. -/
theorem gram_noNegPlane_brandt (f : (Fin B.H → ℂ) → (Fin B.H → ℂ) → ℂ) (h0 : f 0 0 = 0)
    (hf : NoNegPlane B f) {m : ℕ} (vec : Fin m → (Fin B.H → ℂ)) :
    ∀ a b : Fin m → ℂ, ¬ (LinearIndependent ℂ ![a, b] ∧
      ∀ c d : ℂ, (c, d) ≠ 0 → (gramForm f vec (c • a + d • b) (c • a + d • b)).re < 0) :=
  gram_noNegPlane f h0 hf vec

/-- **Corollary for the pencil**: the Gram form of any finite family of Brandt vectors under `pen ℓ` has no
negative-definite plane. -/
theorem pen_gram_noNegPlane (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓp : Nat.Coprime ℓ p) (hH : 0 < B.H)
    {m : ℕ} (vec : Fin m → (Fin B.H → ℂ)) :
    ∀ a b : Fin m → ℂ, ¬ (LinearIndependent ℂ ![a, b] ∧
      ∀ c d : ℂ, (c, d) ≠ 0 → (gramForm (B.pen ℓ) vec (c • a + d • b) (c • a + d • b)).re < 0) :=
  B.gram_noNegPlane_brandt (B.pen ℓ) (B.pen_zero_zero ℓ) (B.pen_noNegPlane ℓ hℓ hℓp hH) vec

/-! ### 8. Hermitian matrices: negative eigenvalues give negative planes -/

/-- The sesquilinear form of a matrix: `(a, b) ↦ star a ⬝ᵥ (M *ᵥ b)`. -/
def matForm {m : ℕ} (M : Matrix (Fin m) (Fin m) ℂ) : (Fin m → ℂ) → (Fin m → ℂ) → ℂ :=
  fun a b => star a ⬝ᵥ (M *ᵥ b)

/-- **Two negative eigenvalues of a Hermitian matrix give a negative-definite plane** for `matForm M` (spanned by the
two eigenvectors), so `NoNegPlane` for the form means at most one negative eigenvalue. -/
theorem le_one_negEigen_of_noNegPlane {m : ℕ} (M : Matrix (Fin m) (Fin m) ℂ) (hM : M.IsHermitian)
    (h : ∀ u v : Fin m → ℂ, ¬ NegPlaneG (matForm M) u v) :
    ∀ i j, i ≠ j → ¬ (hM.eigenvalues i < 0 ∧ hM.eigenvalues j < 0) := by
  intro i j hij ⟨hi, hj⟩
  set u : Fin m → ℂ := ⇑(hM.eigenvectorBasis i) with hu
  set v : Fin m → ℂ := ⇑(hM.eigenvectorBasis j) with hv
  have hMu : M *ᵥ u = (hM.eigenvalues i : ℂ) • u := hM.mulVec_eigenvectorBasis i
  have hMv : M *ᵥ v = (hM.eigenvalues j : ℂ) • v := hM.mulVec_eigenvectorBasis j
  have hdot : ∀ k l : Fin m, star (⇑(hM.eigenvectorBasis k) : Fin m → ℂ) ⬝ᵥ ⇑(hM.eigenvectorBasis l) =
      if k = l then 1 else 0 := by
    intro k l
    have h1 : inner ℂ (hM.eigenvectorBasis k) (hM.eigenvectorBasis l) = if k = l then 1 else 0 := by
      simpa using hM.eigenvectorBasis.inner_eq_ite k l
    rw [EuclideanSpace.inner_eq_star_dotProduct] at h1
    rw [dotProduct_comm]
    exact h1
  have huu : star u ⬝ᵥ u = 1 := by simpa [hu] using hdot i i
  have hvv : star v ⬝ᵥ v = 1 := by simpa [hv] using hdot j j
  have huv : star u ⬝ᵥ v = 0 := by simpa [hu, hv, hij] using hdot i j
  have hvu : star v ⬝ᵥ u = 0 := by simpa [hu, hv, hij.symm] using hdot j i
  have hform : ∀ a b : ℂ, matForm M (a • u + b • v) (a • u + b • v) =
      (starRingEnd ℂ) a * a * (hM.eigenvalues i : ℂ) + (starRingEnd ℂ) b * b * (hM.eigenvalues j : ℂ) := by
    intro a b
    simp only [matForm, Matrix.mulVec_add, Matrix.mulVec_smul, hMu, hMv, smul_smul, star_add, star_smul,
      add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul, huu, hvv, huv, hvu,
      Complex.star_def]
    ring
  have hre : ∀ a b : ℂ, (a, b) ≠ 0 →
      (matForm M (a • u + b • v) (a • u + b • v)).re < 0 := by
    intro a b hab
    rw [hform]
    have hn : 0 < Complex.normSq a + Complex.normSq b := by
      by_contra hc
      apply hab
      have ha : Complex.normSq a = 0 := by linarith [Complex.normSq_nonneg a, Complex.normSq_nonneg b]
      have hb : Complex.normSq b = 0 := by linarith [Complex.normSq_nonneg a, Complex.normSq_nonneg b]
      exact Prod.ext (Complex.normSq_eq_zero.1 ha) (Complex.normSq_eq_zero.1 hb)
    have e : ∀ z : ℂ, (starRingEnd ℂ) z * z = (Complex.normSq z : ℂ) := fun z => Complex.normSq_eq_conj_mul_self.symm ▸ rfl
    simp only [e, ← Complex.ofReal_mul, Complex.add_re, Complex.ofReal_re]
    rcases (Complex.normSq_nonneg a).eq_or_lt with ha | ha <;>
    rcases (Complex.normSq_nonneg b).eq_or_lt with hb | hb
    · rw [← ha] at hn; rw [← hb] at hn; simp at hn
    · rw [← ha]; nlinarith
    · rw [← hb]; nlinarith
    · nlinarith
  apply h u v
  refine ⟨?_, hre⟩
  rw [LinearIndependent.pair_iff]
  intro s t hst
  by_contra hne
  have hne' : (s, t) ≠ 0 := by
    intro h0; apply hne; exact ⟨congrArg Prod.fst h0, congrArg Prod.snd h0⟩
  have h1 := hre s t hne'
  rw [hst] at h1
  simp [matForm] at h1

/-- At most one negative eigenvalue, as a cardinality. -/
theorem card_negEigen_le_one {m : ℕ} (M : Matrix (Fin m) (Fin m) ℂ) (hM : M.IsHermitian)
    (h : ∀ u v : Fin m → ℂ, ¬ NegPlaneG (matForm M) u v) :
    (Finset.univ.filter fun i => hM.eigenvalues i < 0).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro i hi j hj
  by_contra hne
  exact le_one_negEigen_of_noNegPlane M hM h i j hne ⟨(Finset.mem_filter.1 hi).2, (Finset.mem_filter.1 hj).2⟩

end Bridge.BrandtTower

end

end BrandtBridge

#print axioms BrandtBridge.Bridge.BrandtTower.pen_cusp_nonneg
#print axioms BrandtBridge.Bridge.BrandtTower.T_photon
#print axioms BrandtBridge.Bridge.BrandtTower.pen_photon
#print axioms BrandtBridge.Bridge.BrandtTower.pen_photon_neg
#print axioms BrandtBridge.Bridge.BrandtTower.pen_noNegPlane
#print axioms BrandtBridge.Bridge.BrandtTower.gram_noNegPlane
#print axioms BrandtBridge.Bridge.BrandtTower.pen_gram_noNegPlane
#print axioms BrandtBridge.Bridge.BrandtTower.le_one_negEigen_of_noNegPlane
#print axioms BrandtBridge.Bridge.BrandtTower.card_negEigen_le_one
