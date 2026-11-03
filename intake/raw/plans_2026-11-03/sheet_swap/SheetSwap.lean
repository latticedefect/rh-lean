import Mathlib
import Vendor.Nov01.GoldenFive
import Vendor.Nov01.Connect167
import Vendor.FLT.Definitions.Def_CyclotomicUniv_Base

/-!
# One sheet swap, four places (SheetSwap, 2026-11-03)
Tom: "yep that pair is on the brandt matrix 167 and golden prime and is the sheet swap", "this is turoks sheet swap and
hartnolls work", "lets try it".  Intake (not built); `lean-lsp` checked.  Imports: Mathlib, sealed `Vendor.Nov01.GoldenFive`
(`goldE8`, `brandt167`, `gold1`, `gold2`, `golden_trace_of_order_five_vendored`), sealed `Vendor.Nov01.Connect167`
(`frobMat` = `W`, `frobMat_comm`), and FLT's `CyclotomicUniv.R₀` (`ℤ[ζ₅]`).  `GD` copies declarations of
`golden_digamma/GoldenDigamma.lean` (intake files are not modules).

The swap is Mathlib's `QuadraticAlgebra.star` on `K5 = QuadraticAlgebra ℚ 5 0 = ℚ(√5)`, packaged as `sigma : K5 ≃ₐ[ℚ] K5`
(`sigma_r5 : σ √5 = −√5`, `sigma_fixed_iff`: fixed field `ℚ`).  Core (Part 1): in any `K`-algebra `A` (`K` a char-0 field), for
`t² = 5` and `X² + X − 1 = 0`, `E(t) = (½ + t/10)·1 + (t/5)·X` are complementary idempotents, `X·E(t) = ((t−1)/2)·E(t)`,
and `E_map` transports `E` along any semilinear ring hom: `F (E t X) = E (τ t) (F X)`.  With `τ = σ` and `F X = X` this is
`E(√5) ↔ E(−√5)`, eigenvalue `1/φ ↔ −φ` (`sheetPair`).  Parts 5-8, 9, 10-11 are the four places; Part 12 is the bundle
`one_swap_four_places`.  See `NOTES.md`.
-/

open Matrix

namespace RH.Plans.SheetSwap

section Core

variable {K A : Type*} [Field K] [CharZero K] [Ring A] [Algebra K A]

/-- The sheet idempotent `E(t) = (½ + t/10)·1 + (t/5)·X`. -/
def E (t : K) (X : A) : A := (1 / 2 + t / 10 : K) • (1 : A) + (t / 5 : K) • X

/-- The eigenvalue of `X` on the sheet `t`: `(t − 1)/2`. -/
def lam (t : K) : K := (t - 1) / 2

omit [CharZero K] in
/-- Products in `K·1 + K·X` when `X² = 1 − X`. -/
theorem lin_mul (X : A) (hX : X * X = 1 - X) (a b c d : K) :
    (a • (1 : A) + b • X) * (c • (1 : A) + d • X) = (a * c + b * d) • (1 : A) + (a * d + b * c - b * d) • X := by
  have : (a • (1 : A) + b • X) * (c • (1 : A) + d • X) =
      (a * c) • (1 : A) + (a * d) • X + (b * c) • X + (b * d) • (X * X) := by
    simp [add_mul, mul_add, smul_smul, mul_comm]
    abel
  rw [this, hX]; module

theorem E_add_neg (t : K) (X : A) : E t X + E (-t) X = 1 := by
  unfold E
  module

theorem E_neg_eq (t : K) (X : A) : E (-t) X = 1 - E t X := eq_sub_of_add_eq' (E_add_neg t X)

theorem E_idem (X : A) (hX : X * X = 1 - X) (t : K) (ht : t * t = 5) : E t X * E t X = E t X := by
  unfold E
  rw [lin_mul X hX]
  congr 1
  · congr 1; linear_combination (1 / 20 : K) * ht
  · congr 1; ring

theorem E_mul_neg (X : A) (hX : X * X = 1 - X) (t : K) (ht : t * t = 5) : E t X * E (-t) X = 0 := by
  rw [E_neg_eq, mul_sub, mul_one, E_idem X hX t ht, sub_self]

theorem E_neg_mul (X : A) (hX : X * X = 1 - X) (t : K) (ht : t * t = 5) : E (-t) X * E t X = 0 := by
  rw [E_neg_eq, sub_mul, one_mul, E_idem X hX t ht, sub_self]

/-- **The eigen-equation**: `X · E(t) = ((t − 1)/2) · E(t)`. -/
theorem X_mul_E (X : A) (hX : X * X = 1 - X) (t : K) (ht : t * t = 5) : X * E t X = lam t • E t X := by
  have key : X * ((1 / 2 + t / 10 : K) • (1 : A) + (t / 5 : K) • X) =
      (t / 5 : K) • (1 : A) + ((1 / 2 + t / 10 : K) - t / 5) • X := by
    rw [mul_add, mul_smul_comm, mul_smul_comm, mul_one, hX]; module
  unfold E lam
  rw [key, smul_add, smul_smul, smul_smul]
  congr 1
  · congr 1; linear_combination (-1 / 20 : K) * ht
  · congr 1; linear_combination (-1 / 10 : K) * ht

theorem E_mul_X (X : A) (hX : X * X = 1 - X) (t : K) (ht : t * t = 5) : E t X * X = lam t • E t X := by
  have : E t X * X = X * E t X := by
    unfold E; rw [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
  rw [this]; exact X_mul_E X hX t ht

/-- The two eigenvalues are the two roots of `X² + X − 1`: sum `−1`, product `−1`. -/
theorem lam_add_neg (t : K) : lam t + lam (-t) = -1 := by unfold lam; ring
theorem lam_mul_neg (t : K) (ht : t * t = 5) : lam t * lam (-t) = -1 := by
  unfold lam; linear_combination (-1 / 4 : K) * ht
theorem lam_sq_add (t : K) (ht : t * t = 5) : lam t * lam t + lam t - 1 = 0 := by
  unfold lam; linear_combination (1 / 4 : K) * ht

/-- Transport of a sheet projector along a ring hom `τ : K →+* K'` and a `τ`-semilinear ring hom `F : A →+* A'`:
`F (E t X) = E (τ t) (F X)`. -/
theorem E_map {K' A' : Type*} [Field K'] [CharZero K'] [Ring A'] [Algebra K' A'] (τ : K →+* K') (F : A →+* A')
    (hF : ∀ (c : K) (a : A), F (c • a) = τ c • F a) (X : A) (t : K) :
    F (E t X) = E (τ t) (F X) := by
  unfold E
  rw [map_add, hF, hF, map_one]
  simp only [map_add, map_div₀, map_one, map_ofNat]

end Core

/-! ## Part 2 : the Galois action on `ℚ(√5)` -/

section Galois

open scoped QuadraticAlgebra

theorem no_sqrt5 : ∀ r : ℚ, r ^ 2 ≠ 5 + 0 * r := by
  intro r h
  have h5 : (r : ℝ) ^ 2 = 5 := by
    have : r ^ 2 = 5 := by simpa using h
    exact_mod_cast this
  have : Real.sqrt 5 = |(r : ℝ)| := by
    rw [← h5, Real.sqrt_sq_eq_abs]
  exact Nat.prime_five.irrational_sqrt ⟨|r|, by rw [Rat.cast_abs, ← this]; norm_num⟩

instance : Fact (∀ r : ℚ, r ^ 2 ≠ 5 + 0 * r) := ⟨no_sqrt5⟩

/-- `ℚ(√5)`, Mathlib's `QuadraticAlgebra ℚ 5 0` (`ω² = 5`); a field by `no_sqrt5`. -/
abbrev K5 : Type := QuadraticAlgebra ℚ 5 0

/-- `√5 ∈ ℚ(√5)`. -/
noncomputable abbrev r5 : K5 := QuadraticAlgebra.omega

theorem r5_mul_self : r5 * r5 = 5 := by
  rw [QuadraticAlgebra.omega_mul_omega_eq_mk]; rfl

/-- **The sheet swap as an honest Galois action**: the nontrivial `ℚ`-algebra automorphism `√5 ↦ −√5` of `ℚ(√5)`
(Mathlib's quadratic conjugation `star`). -/
noncomputable def sigma : K5 ≃ₐ[ℚ] K5 :=
  AlgEquiv.ofRingEquiv (f := (starRingAut : K5 ≃+* K5)) (fun q => by
    ext <;> simp [starRingAut])

theorem sigma_apply (z : K5) : sigma z = star z := rfl

theorem sigma_r5 : sigma r5 = -r5 := by
  rw [sigma_apply]; ext <;> simp

theorem sigma_sigma (z : K5) : sigma (sigma z) = z := star_star z

theorem sigma_ne_id : sigma ≠ AlgEquiv.refl := by
  intro h
  have := congrArg (fun f : K5 ≃ₐ[ℚ] K5 => f r5) h
  have hr : (AlgEquiv.refl : K5 ≃ₐ[ℚ] K5) r5 = r5 := rfl
  rw [hr, sigma_r5] at this
  have h0 : (2 : K5) * r5 = 0 := by linear_combination (-1 : K5) * this
  have h2 : (2 : K5) ≠ 0 := two_ne_zero
  have : r5 = 0 := (mul_eq_zero.mp h0).resolve_left h2
  have h5 := r5_mul_self
  rw [this] at h5
  norm_num at h5

/-- The fixed field of `σ` is `ℚ`. -/
theorem sigma_fixed_iff (z : K5) : sigma z = z ↔ ∃ q : ℚ, z = algebraMap ℚ K5 q := by
  constructor
  · intro h
    have him : z.im = 0 := by
      have := congrArg QuadraticAlgebra.im h
      rw [sigma_apply] at this
      simp at this
      linarith
    exact ⟨z.re, by ext <;> simp [him]⟩
  · rintro ⟨q, rfl⟩
    exact sigma.commutes q

end Galois

/-! ## Part 3 : the core, with the Galois swap -/

section Pair

variable {A : Type*} [Ring A] [Algebra K5 A]

/-- `√5 ↦ −√5` on the eigenvalues: `lam √5 = 1/φ = (√5 − 1)/2` and `lam (−√5) = −φ = (−√5 − 1)/2`. -/
theorem sigma_lam (t : K5) : sigma (lam t) = lam (sigma t) := by
  unfold lam; simp only [map_div₀, map_sub, map_one, map_ofNat]

/-- `φ = (1 + √5)/2` in `ℚ(√5)`. -/
noncomputable def gold5 : K5 := (1 + r5) / 2

theorem lam_r5 : lam r5 = gold5⁻¹ := by
  have h2 : (gold5 : K5) ≠ 0 := by
    intro h
    have : (1 + r5 : K5) = 0 := by
      have := congrArg (· * 2) h; simpa [gold5] using this
    have h5 := r5_mul_self
    have : r5 = -1 := by linear_combination this
    rw [this] at h5; norm_num at h5
  refine eq_inv_of_mul_eq_one_left ?_
  unfold lam gold5
  linear_combination (1 / 4 : K5) * r5_mul_self

theorem lam_neg_r5 : lam (-r5) = -gold5 := by
  unfold lam gold5; ring

/-- A sheet pair: `X² = 1 − X` and `F` a σ-semilinear ring endomorphism fixing `X` give two complementary
idempotents `E(√5)`, `E(−√5)` with `X`-eigenvalues `1/φ`, `−φ`, exchanged by `F`. -/
structure SheetPair (F : A →+* A) (X : A) : Prop where
  idem_pos : E r5 X * E r5 X = E r5 X
  idem_neg : E (-r5) X * E (-r5) X = E (-r5) X
  orth_pn : E r5 X * E (-r5) X = 0
  orth_np : E (-r5) X * E r5 X = 0
  sum_one : E r5 X + E (-r5) X = 1
  eig_pos : X * E r5 X = gold5⁻¹ • E r5 X
  eig_neg : X * E (-r5) X = (-gold5) • E (-r5) X
  swap_pos : F (E r5 X) = E (-r5) X
  swap_neg : F (E (-r5) X) = E r5 X

theorem sheetPair (F : A →+* A) (hF : ∀ (c : K5) (a : A), F (c • a) = sigma c • F a) (X : A)
    (hX : X * X = 1 - X) (hFX : F X = X) : SheetPair F X := by
  have h5 := r5_mul_self
  have h5' : (-r5) * (-r5) = 5 := by rw [neg_mul_neg]; exact h5
  refine ⟨E_idem X hX _ h5, E_idem X hX _ h5', E_mul_neg X hX _ h5, E_neg_mul X hX _ h5, E_add_neg _ X,
    ?_, ?_, ?_, ?_⟩
  · rw [X_mul_E X hX _ h5, lam_r5]
  · rw [X_mul_E X hX _ h5', lam_neg_r5]
  · rw [E_map (sigma : K5 →+* K5) F hF X r5, hFX]; simp [sigma_r5]
  · rw [E_map (sigma : K5 →+* K5) F hF X (-r5), hFX]; simp [sigma_r5]

end Pair

/-! ## Part 4 : matrices over `ℚ(√5)` and the entrywise Galois action -/

section Mat

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The Galois action on `M_n(ℚ(√5)) = M_n(ℚ) ⊗ ℚ(√5)`: `σ` on every entry. -/
noncomputable def sigmaMat : Matrix n n K5 →+* Matrix n n K5 := (sigma : K5 →+* K5).mapMatrix

theorem sigmaMat_smul (c : K5) (a : Matrix n n K5) : sigmaMat (c • a) = sigma c • sigmaMat a := by
  refine Matrix.ext fun i j => ?_
  simp [sigmaMat]

/-- Integer matrices, viewed over `ℚ(√5)`. -/
def castZ : Matrix n n ℤ →+* Matrix n n K5 := (Int.castRingHom K5).mapMatrix

theorem castZ_apply (M : Matrix n n ℤ) (i j : n) : castZ M i j = ((M i j : ℤ) : K5) := rfl

/-- `σ` fixes the matrices that come from `ℤ` (indeed from `ℚ`). -/
theorem sigmaMat_castZ (M : Matrix n n ℤ) : sigmaMat (castZ M) = castZ M := by
  refine Matrix.ext fun i j => ?_
  simp [sigmaMat, castZ_apply]

theorem trace_E (X : Matrix n n K5) (t : K5) :
    (E t X).trace = (Fintype.card n : K5) * (1 / 2 + t / 10) + (t / 5) * X.trace := by
  unfold E
  rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_one]
  simp [mul_comm]

end Mat

/-! ## Part 5 : (a) `goldE8`, the two sheets of the E₈ → H₄ fold -/

section InstanceA

open RH.Thesis.GoldenFive

/-- `goldE8 = C⁶ + C⁻⁶` over `ℚ(√5)`. -/
def Xa : Matrix (Fin 8) (Fin 8) K5 := castZ goldE8

theorem Xa_golden : Xa * Xa = 1 - Xa := by
  have h : Xa * Xa + Xa - 1 = 0 := by
    have := congrArg (castZ : Matrix (Fin 8) (Fin 8) ℤ →+* Matrix (Fin 8) (Fin 8) K5) goldE8_golden_vendored
    simpa only [map_sub, map_add, map_mul, map_one, map_zero, Xa] using this
  exact eq_sub_of_add_eq (sub_eq_zero.mp h)

theorem Xa_trace : Xa.trace = -4 := by
  have : goldE8.trace = -4 := by decide +kernel
  have h := congrArg (Int.cast : ℤ → K5) this
  simpa [Matrix.trace, Xa, castZ_apply] using h

end InstanceA

section InstanceA2

open RH.Thesis.GoldenFive

/-- **(a)** `goldE8`: the two sheets `E(±√5)` of `ℝ⁸`-over-`ℚ(√5)` are complementary idempotents of trace 4 (rank 4 each:
the two golden 4-spaces of `E8Fold.golden_split`), with `goldE8`-eigenvalues `1/φ`, `−φ`, exchanged by `σ`. -/
theorem sheets_goldE8 :
    SheetPair (sigmaMat : Matrix (Fin 8) (Fin 8) K5 →+* Matrix (Fin 8) (Fin 8) K5) Xa ∧
      (E r5 Xa).trace = 4 ∧ (E (-r5) Xa).trace = 4 := by
  refine ⟨sheetPair sigmaMat sigmaMat_smul Xa Xa_golden (sigmaMat_castZ _), ?_, ?_⟩
  · rw [trace_E, Xa_trace]; simp; ring
  · rw [trace_E, Xa_trace]; simp; ring

end InstanceA2

/-! ## Part 6 : (b) `B₂(167)` on `span{gold1, gold2}`, the golden pair at 167 -/

section InstanceB

open RH.Thesis.GoldenFive

/-- `B₂(167)` maps the first golden vector to `−gold2`. -/
theorem brandt167_gold1 : brandt167 *ᵥ gold1 = -gold2 := by decide +kernel
/-- `B₂(167)` maps the second golden vector to `−gold1 − gold2`. -/
theorem brandt167_gold2 : brandt167 *ᵥ gold2 = -gold1 - gold2 := by decide +kernel

/-- The matrix of `B₂(167)` on the invariant plane `span{gold1, gold2}`, in the basis `(gold1, gold2)`. -/
def Bplane : Matrix (Fin 2) (Fin 2) ℤ := !![0, -1; -1, -1]

theorem Bplane_golden : Bplane * Bplane + Bplane - 1 = 0 := by decide +kernel
theorem Bplane_trace : Bplane.trace = -1 := by decide +kernel

/-- The golden span as a map `ℤ² → ℤ¹⁵`. -/
def iota (v : Fin 2 → ℤ) : Fin 15 → ℤ := v 0 • gold1 + v 1 • gold2

theorem brandt167_iota (v : Fin 2 → ℤ) : brandt167 *ᵥ iota v = iota (Bplane *ᵥ v) := by
  unfold iota
  rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, brandt167_gold1, brandt167_gold2]
  funext i
  simp [Bplane, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  ring

/-- `ℤ`-vectors viewed over `ℚ(√5)`. -/
def castV {m : Type*} (v : m → ℤ) : m → K5 := fun i => ((v i : ℤ) : K5)

/-- The golden span over `ℚ(√5)`. -/
def iotaK (v : Fin 2 → K5) : Fin 15 → K5 := v 0 • castV gold1 + v 1 • castV gold2

/-- `B₂(167)` over `ℚ(√5)`, and the plane matrix. -/
def Bk : Matrix (Fin 15) (Fin 15) K5 := castZ brandt167
def Xb : Matrix (Fin 2) (Fin 2) K5 := castZ Bplane

theorem Xb_golden : Xb * Xb = 1 - Xb := by
  have h : Xb * Xb + Xb - 1 = 0 := by
    have := congrArg (castZ : Matrix (Fin 2) (Fin 2) ℤ →+* Matrix (Fin 2) (Fin 2) K5) Bplane_golden
    simpa only [map_sub, map_add, map_mul, map_one, map_zero, Xb] using this
  exact eq_sub_of_add_eq (sub_eq_zero.mp h)

theorem Xb_trace : Xb.trace = -1 := by
  have h := congrArg (Int.cast : ℤ → K5) Bplane_trace
  simpa [Matrix.trace, Xb, castZ_apply, Fin.sum_univ_two, Bplane] using h

theorem castZ_mulVec {m : Type*} [Fintype m] [DecidableEq m] (M : Matrix m m ℤ) (v : m → ℤ) :
    castZ M *ᵥ castV v = castV (M *ᵥ v) := by
  funext i
  exact (RingHom.map_mulVec (Int.castRingHom K5) M v i).symm

theorem Bk_iotaK (v : Fin 2 → K5) : Bk *ᵥ iotaK v = iotaK (Xb *ᵥ v) := by
  have h1 : Bk *ᵥ castV gold1 = -castV gold2 := by
    have := castZ_mulVec brandt167 gold1
    rw [brandt167_gold1] at this
    rw [Bk, this]; funext i; simp [castV]
  have h2 : Bk *ᵥ castV gold2 = -castV gold1 - castV gold2 := by
    have := castZ_mulVec brandt167 gold2
    rw [brandt167_gold2] at this
    rw [Bk, this]; funext i; simp [castV]
  unfold iotaK
  rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, h1, h2]
  funext i
  simp [Xb, Bplane, castZ_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  ring

theorem iotaK_add (v w : Fin 2 → K5) : iotaK (v + w) = iotaK v + iotaK w := by
  funext i; simp [iotaK]; ring

theorem iotaK_smul (c : K5) (v : Fin 2 → K5) : iotaK (c • v) = c • iotaK v := by
  funext i; simp [iotaK]; ring

/-- `σ` on vectors, entrywise. -/
noncomputable def sigmaV {m : Type*} (v : m → K5) : m → K5 := fun i => sigma (v i)

theorem sigmaV_iotaK (v : Fin 2 → K5) : sigmaV (iotaK v) = iotaK (sigmaV v) := by
  funext i
  simp [sigmaV, iotaK, castV]

theorem sigmaV_mulVec {m : Type*} [Fintype m] [DecidableEq m] (M : Matrix m m K5) (v : m → K5) :
    sigmaV (M *ᵥ v) = sigmaMat M *ᵥ sigmaV v := by
  funext i
  exact RingHom.map_mulVec (sigma : K5 →+* K5) M v i

theorem sigmaV_castV {m : Type*} (v : m → ℤ) : sigmaV (castV v) = castV v := by
  funext i; simp [sigmaV, castV]

/-- **(b)** `B₂(167)` on the golden plane: `X² + X − 1 = 0`, two rank-1 sheets (trace 1) with eigenvalues `1/φ`, `−φ`,
exchanged by `σ`; in the 15-space `B₂(167)` acts on the sheet vectors by those eigenvalues, and `σ` carries the `+` sheet
vector of an integral `w` to the `−` sheet vector of the same `w`. -/
theorem sheets_brandt167 :
    SheetPair (sigmaMat : Matrix (Fin 2) (Fin 2) K5 →+* Matrix (Fin 2) (Fin 2) K5) Xb ∧
      (E r5 Xb).trace = 1 ∧ (E (-r5) Xb).trace = 1 ∧
      (∀ w : Fin 2 → K5, Bk *ᵥ iotaK (E r5 Xb *ᵥ w) = gold5⁻¹ • iotaK (E r5 Xb *ᵥ w)) ∧
      (∀ w : Fin 2 → K5, Bk *ᵥ iotaK (E (-r5) Xb *ᵥ w) = (-gold5) • iotaK (E (-r5) Xb *ᵥ w)) ∧
      (∀ w : Fin 2 → ℤ, sigmaV (iotaK (E r5 Xb *ᵥ castV w)) = iotaK (E (-r5) Xb *ᵥ castV w)) ∧
      (∀ w : Fin 2 → ℤ, sigmaV (iotaK (E (-r5) Xb *ᵥ castV w)) = iotaK (E r5 Xb *ᵥ castV w)) := by
  have hP := sheetPair sigmaMat sigmaMat_smul Xb Xb_golden (sigmaMat_castZ _)
  have eig : ∀ (t c : K5), (Xb * E t Xb = c • E t Xb) → ∀ w : Fin 2 → K5,
      Bk *ᵥ iotaK (E t Xb *ᵥ w) = c • iotaK (E t Xb *ᵥ w) := by
    intro t c h w
    rw [Bk_iotaK, Matrix.mulVec_mulVec, h, Matrix.smul_mulVec, iotaK_smul]
  refine ⟨hP, ?_, ?_, eig _ _ hP.eig_pos, eig _ _ hP.eig_neg, ?_, ?_⟩
  · rw [trace_E, Xb_trace]; simp; ring
  · rw [trace_E, Xb_trace]; simp; ring
  · intro w
    rw [sigmaV_iotaK, sigmaV_mulVec, sigmaV_castV, ← hP.swap_pos]
  · intro w
    rw [sigmaV_iotaK, sigmaV_mulVec, sigmaV_castV, ← hP.swap_neg]

end InstanceB

/-! ## Part 7 : `σ` commutes with `W` at 167, and `W` is the scalar `−1` on the golden plane -/

section InstanceW

open RH.Thesis.FLT167

theorem brandt167_eq : RH.Thesis.GoldenFive.brandt167 = RH.Thesis.Ramanujan167.brandt167 := by decide +kernel

theorem W_gold1 : frobMat *ᵥ RH.Thesis.GoldenFive.gold1 = -RH.Thesis.GoldenFive.gold1 := by decide +kernel
theorem W_gold2 : frobMat *ᵥ RH.Thesis.GoldenFive.gold2 = -RH.Thesis.GoldenFive.gold2 := by decide +kernel

/-- `W` (the Frobenius flip on the 15 supersingular classes = Fricke / Atkin–Lehner at 167) commutes with `B₂(167)`. -/
theorem W_comm_B : frobMat * RH.Thesis.GoldenFive.brandt167 = RH.Thesis.GoldenFive.brandt167 * frobMat := by
  rw [brandt167_eq]; exact frobMat_comm

/-- `W = −1` on `span{gold1, gold2}`, over `ℚ(√5)`: **`W` is a scalar on the golden plane**. -/
theorem W_iotaK (v : Fin 2 → K5) : castZ frobMat *ᵥ iotaK v = (-1 : K5) • iotaK v := by
  have h1 : castZ frobMat *ᵥ castV RH.Thesis.GoldenFive.gold1 = -castV RH.Thesis.GoldenFive.gold1 := by
    rw [castZ_mulVec, W_gold1]; funext i; simp [castV]
  have h2 : castZ frobMat *ᵥ castV RH.Thesis.GoldenFive.gold2 = -castV RH.Thesis.GoldenFive.gold2 := by
    rw [castZ_mulVec, W_gold2]; funext i; simp [castV]
  unfold iotaK
  rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, h1, h2]
  funext i
  simp
  ring

/-- **`σ` commutes with `W`**: `W` has integer entries, `σ` fixes them. -/
theorem sigma_comm_W (v : Fin 15 → K5) : sigmaV (castZ frobMat *ᵥ v) = castZ frobMat *ᵥ sigmaV v := by
  rw [sigmaV_mulVec, sigmaMat_castZ]

/-- **`σ` is not `W`**: on the `+` sheet vector of `e₀`, `W` acts as `−1` while `σ` returns the `−` sheet vector, and
the two sheet vectors sum to `gold1 ≠ 0`. -/
theorem sigma_ne_W :
    sigmaV (iotaK (E r5 Xb *ᵥ castV ![1, 0])) ≠ castZ frobMat *ᵥ iotaK (E r5 Xb *ᵥ castV ![1, 0]) := by
  intro h
  have hP := sheetPair (sigmaMat : Matrix (Fin 2) (Fin 2) K5 →+* Matrix (Fin 2) (Fin 2) K5) sigmaMat_smul Xb Xb_golden
    (sigmaMat_castZ _)
  have hs : sigmaV (iotaK (E r5 Xb *ᵥ castV ![1, 0])) = iotaK (E (-r5) Xb *ᵥ castV ![1, 0]) := by
    rw [sigmaV_iotaK, sigmaV_mulVec, sigmaV_castV, ← hP.swap_pos]
  rw [hs, W_iotaK] at h
  -- u₋ = −u₊, so u₊ + u₋ = 0; but u₊ + u₋ = iotaK e₀
  have hsum : iotaK (E r5 Xb *ᵥ castV ![1, 0]) + iotaK (E (-r5) Xb *ᵥ castV ![1, 0]) = castV RH.Thesis.GoldenFive.gold1 := by
    rw [← iotaK_add, ← Matrix.add_mulVec, hP.sum_one, Matrix.one_mulVec]
    funext i
    simp [iotaK, castV]
  rw [h] at hsum
  have h4 := congrFun hsum 4
  have h1 : (castV RH.Thesis.GoldenFive.gold1) 4 = 1 := by simp [castV, RH.Thesis.GoldenFive.gold1]
  simp at h4
  have := h4.trans h1
  norm_num at this

end InstanceW

/-! ## Part 8 : (c) the order-5 element of `SL₂` and its companion -/

section InstanceC

open RH.Thesis.GoldenFive

/-- The scalar sheet value `E(t)` at a scalar `x`. -/
theorem E_scalar (t x : K5) : E t ((x : K5) • (1 : Matrix (Fin 2) (Fin 2) K5)) =
    ((1 / 2 + t / 10) + (t / 5) * x) • (1 : Matrix (Fin 2) (Fin 2) K5) := by
  unfold E; rw [smul_smul, ← add_smul]

theorem scalar_lam_pos : (1 / 2 + r5 / 10) + (r5 / 5) * lam r5 = 1 := by
  unfold lam; linear_combination (1 / 10 : K5) * r5_mul_self
theorem scalar_lam_neg : (1 / 2 + (-r5) / 10) + ((-r5) / 5) * lam r5 = 0 := by
  unfold lam; linear_combination (-1 / 10 : K5) * r5_mul_self
theorem scalar_lamneg_pos : (1 / 2 + r5 / 10) + (r5 / 5) * lam (-r5) = 0 := by
  unfold lam; linear_combination (-1 / 10 : K5) * r5_mul_self
theorem scalar_lamneg_neg : (1 / 2 + (-r5) / 10) + ((-r5) / 5) * lam (-r5) = 1 := by
  unfold lam; linear_combination (1 / 10 : K5) * r5_mul_self

/-- Cayley–Hamilton for `SL₂` over a field: `A² = tr(A)·A − 1`. -/
theorem sl2_CH {F : Type*} [Field F] (A : Matrix (Fin 2) (Fin 2) F) (hdet : A.det = 1) :
    A * A = A.trace • A - 1 := by
  rw [det_fin_two] at hdet
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, trace_fin_two] <;>
    first | linear_combination -hdet | linear_combination hdet | ring1

/-- For `A ∈ SL₂` of order 5, `A + A⁻¹ = A + A⁴ = tr(A)·1`. -/
theorem sl2_order5_aux {F : Type*} [Field F] (A : Matrix (Fin 2) (Fin 2) F) (hdet : A.det = 1) (h5 : A ^ 5 = 1) :
    A + A ^ 4 = A.trace • (1 : Matrix (Fin 2) (Fin 2) F) := by
  have hCH := sl2_CH A hdet
  have h4 : A ^ 4 * A = 1 := by rw [← pow_succ]; exact h5
  have hinv : A * (A.trace • (1 : Matrix (Fin 2) (Fin 2) F) - A) = 1 := by
    rw [mul_sub, mul_smul_comm, mul_one, hCH]; module
  have : A ^ 4 = A.trace • (1 : Matrix (Fin 2) (Fin 2) F) - A := by
    calc A ^ 4 = A ^ 4 * (A * (A.trace • (1 : Matrix (Fin 2) (Fin 2) F) - A)) := by rw [hinv, mul_one]
      _ = (A ^ 4 * A) * (A.trace • (1 : Matrix (Fin 2) (Fin 2) F) - A) := by rw [mul_assoc]
      _ = _ := by rw [h4, one_mul]
  rw [this]; abel

theorem sl2_trace_sq {F : Type*} [Field F] (A : Matrix (Fin 2) (Fin 2) F) (hdet : A.det = 1) :
    (A ^ 2).trace = A.trace ^ 2 - 2 := by
  have hCH := sl2_CH A hdet
  rw [pow_two, hCH, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one]
  simp; ring

/-- The trace of an order-5 element of `SL₂(ℚ(√5))` is `1/φ` or `−φ` (the sealed `golden_trace_of_order_five`). -/
theorem order5_trace_cases (A : Matrix (Fin 2) (Fin 2) K5) (hdet : A.det = 1) (h5 : A ^ 5 = 1) (hne : A ≠ 1) :
    A.trace = lam r5 ∨ A.trace = lam (-r5) := by
  have h := golden_trace_of_order_five_vendored A hdet h5 hne
  have hf : (A.trace - lam r5) * (A.trace - lam (-r5)) = 0 := by
    have hs := lam_add_neg r5
    have hp := lam_mul_neg r5 r5_mul_self
    linear_combination h - A.trace * hs + hp
  rcases mul_eq_zero.mp hf with h1 | h1
  · exact Or.inl (sub_eq_zero.mp h1)
  · exact Or.inr (sub_eq_zero.mp h1)

/-- `σ` of an order-5 trace is the other root: `σ(τ) = −1 − τ`. -/
theorem sigma_trace_order5 {τ : K5} (h : τ = lam r5 ∨ τ = lam (-r5)) : sigma τ = -1 - τ := by
  rcases h with rfl | rfl
  · rw [sigma_lam, sigma_r5]; linear_combination lam_add_neg r5
  · rw [sigma_lam, map_neg, sigma_r5, neg_neg]; linear_combination lam_add_neg r5

/-- **(c)** An order-5 element `A` of `SL₂(ℚ(√5))` sits on exactly one sheet: `E(±√5)(A + A⁻¹)` is `1` on the sheet of
its trace and `0` on the other. And `tr(A²) = σ(tr A) = tr(σA)`: the swap is `A ↦ A²` on traces (Frobenius at 2). -/
theorem order5_sheet (A : Matrix (Fin 2) (Fin 2) K5) (hdet : A.det = 1) (h5 : A ^ 5 = 1) (hne : A ≠ 1) :
    ((A.trace = lam r5 ∧ E r5 (A + A ^ 4) = 1 ∧ E (-r5) (A + A ^ 4) = 0) ∨
      (A.trace = lam (-r5) ∧ E r5 (A + A ^ 4) = 0 ∧ E (-r5) (A + A ^ 4) = 1)) ∧
    (A ^ 2).trace = sigma A.trace ∧ (sigmaMat A).trace = sigma A.trace := by
  have hX := sl2_order5_aux A hdet h5
  have hg := golden_trace_of_order_five_vendored A hdet h5 hne
  have hc := order5_trace_cases A hdet h5 hne
  refine ⟨?_, ?_, ?_⟩
  · rcases hc with h | h
    · refine Or.inl ⟨h, ?_, ?_⟩
      · rw [hX, h, E_scalar, scalar_lam_pos, one_smul]
      · rw [hX, h, E_scalar, scalar_lam_neg, zero_smul]
    · refine Or.inr ⟨h, ?_, ?_⟩
      · rw [hX, h, E_scalar, scalar_lamneg_pos, zero_smul]
      · rw [hX, h, E_scalar, scalar_lamneg_neg, one_smul]
  · rw [sl2_trace_sq A hdet, sigma_trace_order5 hc]
    linear_combination hg
  · simp [Matrix.trace, sigmaMat, Matrix.diag]

end InstanceC

section InstanceC2

/-- Conversely, `T² + T − 1 = 0` and `det A = 1` force `A⁵ = 1` (the converse direction of the sealed trace lemma,
by the same Cayley–Hamilton powers). -/
theorem sl2_pow_five {F : Type*} [Field F] (A : Matrix (Fin 2) (Fin 2) F) (hdet : A.det = 1)
    (hT : A.trace ^ 2 + A.trace - 1 = 0) : A ^ 5 = 1 := by
  set t := A.trace with ht
  have hCH : A * A = t • A - 1 := sl2_CH A hdet
  have step : ∀ α β : F, (α • A - β • (1 : Matrix (Fin 2) (Fin 2) F)) * A = (α * t - β) • A - α • 1 := by
    intro α β; rw [sub_mul, smul_mul_assoc, smul_mul_assoc, hCH, one_mul]; module
  have p1 : A ^ 1 = (1 : F) • A - (0 : F) • (1 : Matrix (Fin 2) (Fin 2) F) := by simp
  have p2 : A ^ 2 = (t) • A - (1 : F) • (1 : Matrix (Fin 2) (Fin 2) F) := by
    rw [pow_succ, p1, step]; congr 1 <;> simp
  have p3 : A ^ 3 = (t ^ 2 - 1) • A - t • (1 : Matrix (Fin 2) (Fin 2) F) := by
    rw [pow_succ, p2, step]; congr 2; ring
  have p4 : A ^ 4 = (t ^ 3 - 2 * t) • A - (t ^ 2 - 1) • (1 : Matrix (Fin 2) (Fin 2) F) := by
    rw [pow_succ, p3, step]; congr 2; ring
  have p5 : A ^ 5 = (t ^ 4 - 3 * t ^ 2 + 1) • A - (t ^ 3 - 2 * t) • (1 : Matrix (Fin 2) (Fin 2) F) := by
    rw [pow_succ, p4, step]; congr 2; ring
  have c1 : t ^ 4 - 3 * t ^ 2 + 1 = 0 := by linear_combination (t ^ 2 - t - 1) * hT
  have c2 : t ^ 3 - 2 * t = -1 := by linear_combination (t - 1) * hT
  rw [p5, c1, c2]; simp

/-- The companion matrix of `x² − T x + 1`. -/
def comp (T : K5) : Matrix (Fin 2) (Fin 2) K5 := !![0, -1; 1, T]

theorem comp_det (T : K5) : (comp T).det = 1 := by simp [comp, det_fin_two]
theorem comp_trace (T : K5) : (comp T).trace = T := by simp [comp, trace_fin_two]
theorem comp_ne_one (T : K5) : comp T ≠ 1 := by
  intro h
  have := congrFun (congrFun h 0) 1
  simp [comp] at this
theorem sigmaMat_comp (T : K5) : sigmaMat (comp T) = comp (sigma T) := by
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;> simp [sigmaMat, comp]

/-- **Each sheet carries an order-5 element, and `σ` carries one to the other**: the companion of `x² − (1/φ)x + 1`
and of `x² + φ x + 1` are order-5 elements of `SL₂(ℚ(√5))`, and `σ` exchanges them. -/
theorem companions :
    (comp (lam r5)) ^ 5 = 1 ∧ (comp (lam (-r5))) ^ 5 = 1 ∧ sigmaMat (comp (lam r5)) = comp (lam (-r5)) ∧
      sigmaMat (comp (lam (-r5))) = comp (lam r5) := by
  have h5 := r5_mul_self
  have hp : (lam r5) ^ 2 + lam r5 - 1 = 0 := by unfold lam; linear_combination (1 / 4 : K5) * h5
  have hn : (lam (-r5)) ^ 2 + lam (-r5) - 1 = 0 := by unfold lam; linear_combination (1 / 4 : K5) * h5
  refine ⟨sl2_pow_five _ (comp_det _) (by rw [comp_trace]; exact hp),
    sl2_pow_five _ (comp_det _) (by rw [comp_trace]; exact hn), ?_, ?_⟩
  · rw [sigmaMat_comp, sigma_lam, sigma_r5]
  · rw [sigmaMat_comp, sigma_lam, map_neg, sigma_r5, neg_neg]

end InstanceC2

/-! ## Part 9 : (d) the order-5 image sum
The block `namespace GD` copies, verbatim, the declarations of `intake/raw/plans_2026-11-03/golden_digamma/GoldenDigamma.lean`
named in its comments (lines 31-50, 59-60, 117-137, 145-223, 310-332, 342-346, 357-371 of that file: `cos_*_phi`, `imageSum`,
`imageSum_five`, `harmonic_golden_pair`, `imageSum_five_rational`, `imageSum_five_orbits`, `resA`, `resB`, `resolvent`,
`resAB1`, `resAB2`, `resolvent_trace`, `imageSum_five_eq_resolvent_trace`), with `gR` rebuilt on the sealed `goldE8`. -/

namespace GD

open Real
open scoped goldenRatio

lemma sqrt5_sq : (√5 : ℝ) ^ 2 = 5 := Real.sq_sqrt (by norm_num)

lemma cos_two_pi_div_five : Real.cos (2 * π / 5) = (√5 - 1) / 4 := by
  have h : 2 * π / 5 = 2 * (π / 5) := by ring
  rw [h, Real.cos_two_mul, Real.cos_pi_div_five]
  nlinarith [sqrt5_sq]

lemma cos_four_pi_div_five : Real.cos (4 * π / 5) = -((1 + √5) / 4) := by
  have h : 4 * π / 5 = π - π / 5 := by ring
  rw [h, Real.cos_pi_sub, Real.cos_pi_div_five]

lemma cos_two_pi_div_five_phi : Real.cos (2 * π / 5) = φ⁻¹ / 2 := by
  rw [cos_two_pi_div_five, Real.inv_goldenRatio]
  unfold Real.goldenConj
  ring

lemma cos_four_pi_div_five_phi : Real.cos (4 * π / 5) = -(φ / 2) := by
  rw [cos_four_pi_div_five]
  unfold Real.goldenRatio
  ring



noncomputable def imageSum (n : ℕ) (x : ℝ) : ℝ :=
  (1 / (n:ℝ)) * ∑ k ∈ Finset.Ioo 0 n, Real.cosh (x/2) / (Real.cosh x - Real.cos (2*π*k/n))


/-- Order 5: the harmonics are `2cos(2π/5)/2 = φ⁻¹/2` (k = 1, 4) and `-φ/2` (k = 2, 3), the golden pair. -/
lemma imageSum_five (x : ℝ) :
    imageSum 5 x = (1/5) * (2 * (Real.cosh (x/2) / (Real.cosh x - φ⁻¹ / 2))
      + 2 * (Real.cosh (x/2) / (Real.cosh x - (-(φ / 2))))) := by
  unfold imageSum
  have hI : Finset.Ioo 0 5 = {1, 2, 3, 4} := by decide
  rw [hI, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
  have c1 : Real.cos (2 * π * ((1:ℕ):ℝ) / ((5:ℕ):ℝ)) = φ⁻¹ / 2 := by
    rw [show 2 * π * ((1:ℕ):ℝ) / ((5:ℕ):ℝ) = 2 * π / 5 by push_cast; ring, cos_two_pi_div_five_phi]
  have c2 : Real.cos (2 * π * ((2:ℕ):ℝ) / ((5:ℕ):ℝ)) = -(φ / 2) := by
    rw [show 2 * π * ((2:ℕ):ℝ) / ((5:ℕ):ℝ) = 4 * π / 5 by push_cast; ring, cos_four_pi_div_five_phi]
  have c3 : Real.cos (2 * π * ((3:ℕ):ℝ) / ((5:ℕ):ℝ)) = -(φ / 2) := by
    rw [show 2 * π * ((3:ℕ):ℝ) / ((5:ℕ):ℝ) = -(4 * π / 5) + 2 * π by push_cast; ring, Real.cos_add_two_pi,
      Real.cos_neg, cos_four_pi_div_five_phi]
  have c4 : Real.cos (2 * π * ((4:ℕ):ℝ) / ((5:ℕ):ℝ)) = φ⁻¹ / 2 := by
    rw [show 2 * π * ((4:ℕ):ℝ) / ((5:ℕ):ℝ) = -(2 * π / 5) + 2 * π by push_cast; ring, Real.cos_add_two_pi,
      Real.cos_neg, cos_two_pi_div_five_phi]
  rw [c1, c2, c3, c4]
  push_cast
  ring



lemma phi_inv_eq : φ⁻¹ = φ - 1 := by
  rw [Real.inv_goldenRatio]
  have := Real.one_sub_goldenConj
  have h2 : Real.goldenConj = 1 - φ := by linarith [Real.goldenRatio_add_goldenConj]
  rw [h2]; ring

lemma phi_eq_sqrt : φ = (1 + √5) / 2 := rfl

/-- The common denominator `D(c) = c² + c/2 - 1/4 = (c - φ⁻¹/2)(c + φ/2)`. -/
lemma harmonic_denominator (c : ℝ) : (c - φ⁻¹ / 2) * (c - (-(φ / 2))) = c ^ 2 + c / 2 - 1 / 4 := by
  rw [phi_inv_eq]
  have := Real.goldenRatio_sq
  nlinarith

lemma D_pos {c : ℝ} (hc : 1 ≤ c) : 0 < c ^ 2 + c / 2 - 1 / 4 := by nlinarith

lemma sub_alpha_ne {c : ℝ} (hc : 1 ≤ c) : c - φ⁻¹ / 2 ≠ 0 := by
  have : φ⁻¹ < 1 := by
    rw [phi_inv_eq]; linarith [Real.goldenRatio_lt_two]
  intro h; linarith

lemma sub_beta_ne {c : ℝ} (hc : 1 ≤ c) : c - (-(φ / 2)) ≠ 0 := by
  have := Real.goldenRatio_pos
  intro h; linarith

/-- **The golden pair of harmonics.**  For `c = cosh x ≥ 1`, the two order-5 harmonic orbits are
`1/(c - φ⁻¹/2) = u + v√5` and `1/(c + φ/2) = u - v√5` with `u = (c + 1/4)/D`, `v = 1/(4D)`: swapped by `√5 ↦ -√5`. -/
theorem harmonic_golden_pair {c : ℝ} (hc : 1 ≤ c) :
    1 / (c - φ⁻¹ / 2) = (c + 1/4) / (c ^ 2 + c / 2 - 1 / 4) + (1 / (4 * (c ^ 2 + c / 2 - 1 / 4))) * √5 ∧
    1 / (c - (-(φ / 2))) = (c + 1/4) / (c ^ 2 + c / 2 - 1 / 4) - (1 / (4 * (c ^ 2 + c / 2 - 1 / 4))) * √5 := by
  have hD := D_pos hc
  have h1 := sub_alpha_ne hc
  have h2 := sub_beta_ne hc
  have hD' := harmonic_denominator c
  have e1 : c - φ⁻¹ / 2 = c + 1/4 - √5 / 4 := by
    rw [phi_inv_eq]; unfold Real.goldenRatio; ring
  have e2 : c - (-(φ / 2)) = c + 1/4 + √5 / 4 := by
    unfold Real.goldenRatio; ring
  have s5 := sqrt5_sq
  have hpos : 0 < c + 1/4 + √5 / 4 := by positivity
  have h1' : c + 1/4 - √5 / 4 ≠ 0 := by rw [← e1]; exact h1
  have h2' : c + 1/4 + √5 / 4 ≠ 0 := hpos.ne'
  have hDe : c ^ 2 + c / 2 - 1 / 4 = (c + 1/4 - √5 / 4) * (c + 1/4 + √5 / 4) := by
    rw [← hD', e1, e2]
  rw [e1, e2, hDe]
  have h1'' : c * 4 + 1 - √5 ≠ 0 := by intro h; apply h1'; linarith
  have h2'' : c * 4 + 1 + √5 ≠ 0 := by intro h; apply h2'; linarith
  constructor
  · field_simp
  · field_simp

/-- The order-5 image sum in closed form: no `√5` and no `φ`; the full Galois orbit is rational. -/
theorem imageSum_five_rational (x : ℝ) :
    imageSum 5 x = (4 / 5) * Real.cosh (x/2) * (Real.cosh x + 1/4) / (Real.cosh x ^ 2 + Real.cosh x / 2 - 1 / 4) := by
  have hc := Real.one_le_cosh x
  obtain ⟨p1, p2⟩ := harmonic_golden_pair hc
  rw [imageSum_five]
  have : ∀ a b : ℝ, a / b = a * (1 / b) := fun a b => by ring
  rw [this (Real.cosh (x/2)) (Real.cosh x - φ⁻¹ / 2), this (Real.cosh (x/2)) (Real.cosh x - -(φ / 2)), p1, p2]
  have hD := D_pos hc
  field_simp
  ring

/-- The two harmonic orbits of the order-5 image sum, with their Galois-conjugate coefficients. -/
theorem imageSum_five_orbits (x : ℝ) :
    ∃ U V : ℝ, U = Real.cosh (x/2) * ((Real.cosh x + 1/4) / (Real.cosh x ^ 2 + Real.cosh x / 2 - 1 / 4)) ∧
      V = Real.cosh (x/2) * (1 / (4 * (Real.cosh x ^ 2 + Real.cosh x / 2 - 1 / 4))) ∧
      Real.cosh (x/2) / (Real.cosh x - φ⁻¹ / 2) = U + V * √5 ∧
      Real.cosh (x/2) / (Real.cosh x - (-(φ / 2))) = U - V * √5 ∧
      imageSum 5 x = (2 / 5) * ((U + V * √5) + (U - V * √5)) := by
  have hc := Real.one_le_cosh x
  obtain ⟨p1, p2⟩ := harmonic_golden_pair hc
  refine ⟨_, _, rfl, rfl, ?_, ?_, ?_⟩
  · rw [div_eq_mul_one_div, p1]; ring
  · rw [div_eq_mul_one_div, p2]; ring
  · rw [imageSum_five]
    have : ∀ a b : ℝ, a / b = a * (1 / b) := fun a b => by ring
    rw [this (Real.cosh (x/2)) (Real.cosh x - φ⁻¹ / 2), this (Real.cosh (x/2)) (Real.cosh x - -(φ / 2)), p1, p2]
    ring


/-- `goldE8` over `ℝ` (as in `GoldenDigamma`, on the sealed `goldE8`). -/
noncomputable def gR : Matrix (Fin 8) (Fin 8) ℝ := (Int.castRingHom ℝ).mapMatrix RH.Thesis.GoldenFive.goldE8

theorem gR_golden : gR * gR + gR - 1 = 0 := by
  have h := congrArg (Int.castRingHom ℝ).mapMatrix RH.Thesis.GoldenFive.goldE8_golden_vendored
  simp only [map_sub, map_add, map_mul, map_one, map_zero] at h
  exact h

theorem gR_sq : gR * gR = 1 - gR := by
  have h : gR * gR - (1 - gR) = gR * gR + gR - 1 := by abel
  exact sub_eq_zero.mp (h.trans gR_golden)

theorem gR_trace : gR.trace = -4 := by
  have h : RH.Thesis.GoldenFive.goldE8.trace = -4 := by decide +kernel
  have h := congrArg (Int.cast : ℤ → ℝ) h
  simpa [Matrix.trace, gR] using h

/-- The resolvent coefficients: `(c - G/2)⁻¹ = a + bG` on any `G` with `G² = 1 - G`. -/
noncomputable def resA (c : ℝ) : ℝ := (2 * c + 1) / (2 * (c ^ 2 + c / 2 - 1 / 4))
noncomputable def resB (c : ℝ) : ℝ := 1 / (2 * (c ^ 2 + c / 2 - 1 / 4))

/-- The explicit resolvent of `G / 2` at `c`. -/
noncomputable def resolvent (c : ℝ) : Matrix (Fin 8) (Fin 8) ℝ :=
  resA c • (1 : Matrix (Fin 8) (Fin 8) ℝ) + resB c • gR

lemma resAB1 {c : ℝ} (hD : c ^ 2 + c / 2 - 1 / 4 ≠ 0) : c * resA c - resB c / 2 = 1 := by
  have hd : (2:ℝ) * (c ^ 2 + c / 2 - 1 / 4) ≠ 0 := mul_ne_zero two_ne_zero hD
  unfold resA resB
  generalize hdef : 2 * (c ^ 2 + c / 2 - 1 / 4) = d at hd ⊢
  have key : d = 2 * c ^ 2 + c - 1 / 2 := by rw [← hdef]; ring
  field_simp
  rw [key]; ring

lemma resAB2 {c : ℝ} (hD : c ^ 2 + c / 2 - 1 / 4 ≠ 0) : c * resB c - resA c / 2 + resB c / 2 = 0 := by
  have hd : (2:ℝ) * (c ^ 2 + c / 2 - 1 / 4) ≠ 0 := mul_ne_zero two_ne_zero hD
  unfold resA resB
  generalize hdef : 2 * (c ^ 2 + c / 2 - 1 / 4) = d at hd ⊢
  have key : d = 2 * c ^ 2 + c - 1 / 2 := by rw [← hdef]; ring
  field_simp
  ring


theorem resolvent_trace (c : ℝ) : (resolvent c).trace = 8 * resA c - 4 * resB c := by
  unfold resolvent
  rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_one, gR_trace]
  simp
  ring


/-- **The order-5 image sum is the trace of the resolvent of `G = C⁶ + C⁻⁶` on `E₈ ⊗ ℝ`.**  Only `G² + G - 1 = 0` and
`tr G = -4` (the two `decide +kernel` facts above) are used; the harmonics `2cos(2πk/5)` of the image sum are the
eigenvalues `φ⁻¹, -φ` of `G`, each taken twice (`4 + 4 = 8`). -/
theorem imageSum_five_eq_resolvent_trace (x : ℝ) :
    imageSum 5 x = Real.cosh (x/2) / 10 * (resolvent (Real.cosh x)).trace := by
  have hc := Real.one_le_cosh x
  have hD := (D_pos hc).ne'
  have hd : (2:ℝ) * (Real.cosh x ^ 2 + Real.cosh x / 2 - 1 / 4) ≠ 0 := mul_ne_zero two_ne_zero hD
  rw [imageSum_five_rational, resolvent_trace]
  unfold resA resB
  generalize hdef : 2 * (Real.cosh x ^ 2 + Real.cosh x / 2 - 1 / 4) = d at hd ⊢
  have key : Real.cosh x ^ 2 + Real.cosh x / 2 - 1 / 4 = d / 2 := by rw [← hdef]; ring
  rw [key]
  have hd2 : d / 2 ≠ 0 := by positivity
  field_simp
  ring

end GD

section RealSide

theorem sqrt5_mul : Real.sqrt 5 * Real.sqrt 5 = 5 := Real.mul_self_sqrt (by norm_num)
theorem neg_sqrt5_mul : (-Real.sqrt 5) * (-Real.sqrt 5) = 5 := by rw [neg_mul_neg]; exact sqrt5_mul

/-- Each real sheet of `ℝ⁸` has trace 4. -/
theorem trace_E_gR (t : ℝ) : (E t GD.gR).trace = 4 := by
  unfold E
  rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_one, GD.gR_trace]
  simp; ring

/-- The resolvent acts on the sheet `t` as the scalar `a + b·λ_t`. -/
theorem res_mul_E (c t : ℝ) (ht : t * t = 5) :
    GD.resolvent c * E t GD.gR = (GD.resA c + GD.resB c * lam t) • E t GD.gR := by
  unfold GD.resolvent
  rw [add_mul, smul_mul_assoc, smul_mul_assoc, one_mul, X_mul_E GD.gR GD.gR_sq t ht, smul_smul, add_smul]

theorem res_scalar {c : ℝ} (hD : c ^ 2 + c / 2 - 1 / 4 ≠ 0) (t : ℝ) (ht : t * t = 5) :
    GD.resA c + GD.resB c * lam t = 1 / (c - lam t / 2) := by
  have hk : (c - lam t / 2) * (GD.resA c + GD.resB c * lam t) = 1 := by
    linear_combination GD.resAB1 hD + lam t * GD.resAB2 hD - (GD.resB c / 2) * lam_sq_add t ht
  have hne : c - lam t / 2 ≠ 0 := left_ne_zero_of_mul_eq_one hk
  rw [eq_div_iff hne, mul_comm]; exact hk

/-- The contribution of the sheet `t` to the order-5 image sum: `cosh(x/2)/10 · tr(resolvent · E(t))`. -/
noncomputable def contrib (t x : ℝ) : ℝ :=
  Real.cosh (x / 2) / 10 * (GD.resolvent (Real.cosh x) * E t GD.gR).trace

/-- `U` and `V` of `GoldenDigamma.imageSum_five_orbits`. -/
noncomputable def Uf (x : ℝ) : ℝ :=
  Real.cosh (x / 2) * ((Real.cosh x + 1 / 4) / (Real.cosh x ^ 2 + Real.cosh x / 2 - 1 / 4))
noncomputable def Vf (x : ℝ) : ℝ :=
  Real.cosh (x / 2) * (1 / (4 * (Real.cosh x ^ 2 + Real.cosh x / 2 - 1 / 4)))

theorem Vf_pos (x : ℝ) : 0 < Vf x := by
  have hD := GD.D_pos (Real.one_le_cosh x)
  unfold Vf
  have := Real.cosh_pos (x / 2)
  positivity

/-- **Per-sheet contribution**: `contrib t x = (2/5)·cosh(x/2)/(cosh x − λ_t/2)`. -/
theorem contrib_eq (t x : ℝ) (ht : t * t = 5) :
    contrib t x = (2 / 5) * (Real.cosh (x / 2) / (Real.cosh x - lam t / 2)) := by
  have hD := (GD.D_pos (Real.one_le_cosh x)).ne'
  unfold contrib
  rw [res_mul_E _ _ ht, res_scalar hD t ht, Matrix.trace_smul, trace_E_gR]
  simp only [smul_eq_mul]
  ring

/-- **The orbit pieces `U ± V√5` are the sheets**: `contrib t x = (2/5)(U + t·V)`, for `t = ±√5`. -/
theorem contrib_UV (t x : ℝ) (ht : t * t = 5) : contrib t x = (2 / 5) * (Uf x + t * Vf x) := by
  rw [contrib_eq t x ht]
  congr 1
  have hD := GD.D_pos (Real.one_le_cosh x)
  set c := Real.cosh x with hc
  have hprod : (c - lam t / 2) * (c + 1 / 4 + t / 4) = c ^ 2 + c / 2 - 1 / 4 := by
    unfold lam; linear_combination (-1 / 16 : ℝ) * ht
  have hne : c - lam t / 2 ≠ 0 := by
    intro h; rw [h, zero_mul] at hprod; linarith
  have hD0 : c ^ 2 + c / 2 - 1 / 4 ≠ 0 := hD.ne'
  have h1 : 1 / (c - lam t / 2) = (c + 1 / 4 + t / 4) / (c ^ 2 + c / 2 - 1 / 4) := by
    rw [div_eq_div_iff hne hD0]; linear_combination -hprod
  rw [div_eq_mul_one_div, h1]
  unfold Uf Vf
  rw [← hc]
  field_simp

end RealSide

section RealSwap

open scoped QuadraticAlgebra

/-- **The image sum is the sum of its two sheets.** -/
theorem imageSum_split (x : ℝ) :
    GD.imageSum 5 x = contrib (Real.sqrt 5) x + contrib (-Real.sqrt 5) x := by
  rw [GD.imageSum_five_eq_resolvent_trace]
  unfold contrib
  rw [← mul_add, ← Matrix.trace_add, ← mul_add, E_add_neg, mul_one]

/-- `ℚ(√5) ⊗ ℝ`, as `QuadraticAlgebra ℝ 5 0` (`≅ ℝ ⊕ ℝ`: the two real embeddings). -/
abbrev R5 : Type := QuadraticAlgebra ℝ 5 0

theorem sqrt5_lift_prop : Real.sqrt 5 * Real.sqrt 5 = (5 : ℝ) • (1 : ℝ) + (0 : ℝ) • Real.sqrt 5 := by
  simp

/-- Evaluation `√5 ↦ √5`. -/
noncomputable def evR : R5 →ₐ[ℝ] ℝ := QuadraticAlgebra.lift ⟨Real.sqrt 5, sqrt5_lift_prop⟩

theorem evR_mk (u v : ℝ) : evR (⟨u, v⟩ : R5) = u + v * Real.sqrt 5 := by
  simp [evR, QuadraticAlgebra.lift]

/-- The orbit element `ρ = (2/5)(U + V·√5)` of the order-5 image sum. -/
noncomputable def rho (x : ℝ) : R5 := ⟨2 / 5 * Uf x, 2 / 5 * Vf x⟩

theorem star_mk5 (u v : ℝ) : star (⟨u, v⟩ : R5) = ⟨u, -v⟩ := by
  simp [QuadraticAlgebra.star_mk]

theorem contrib_pos_eq (x : ℝ) : contrib (Real.sqrt 5) x = evR (rho x) := by
  rw [contrib_UV _ _ sqrt5_mul, rho, evR_mk]; ring

theorem contrib_neg_eq (x : ℝ) : contrib (-Real.sqrt 5) x = evR (star (rho x)) := by
  rw [contrib_UV _ _ neg_sqrt5_mul, rho, star_mk5, evR_mk]; ring

theorem star_rho_ne (x : ℝ) : star (rho x) ≠ rho x := by
  intro h
  have := congrArg QuadraticAlgebra.im h
  simp [rho] at this
  have hV := Vf_pos x
  linarith

/-- `ρ + σρ` is `σ`-fixed (it has no `√5` part). -/
theorem rho_add_star (x : ℝ) : rho x + star (rho x) = ⟨4 / 5 * Uf x, 0⟩ := by
  rw [rho, star_mk5]; ext <;> simp <;> ring

theorem star_rho_add_star (x : ℝ) : star (rho x + star (rho x)) = rho x + star (rho x) := by
  rw [rho_add_star, star_mk5]; simp

/-- The sum of the two sheets is `(4/5)·U`, no `√5` (cf. `GD.imageSum_five_rational`). -/
theorem imageSum_eq_ev_trace (x : ℝ) : GD.imageSum 5 x = evR (rho x + star (rho x)) := by
  rw [imageSum_split, contrib_pos_eq, contrib_neg_eq, map_add]

theorem imageSum_eq_U (x : ℝ) : GD.imageSum 5 x = 4 / 5 * Uf x := by
  rw [imageSum_eq_ev_trace, rho_add_star, evR_mk]; simp

/-- The base change `ℚ(√5) → ℚ(√5) ⊗ ℝ` intertwines the Galois swap `σ` with the conjugation `star`. -/
noncomputable def jK : K5 →ₐ[ℚ] R5 :=
  QuadraticAlgebra.lift ⟨(QuadraticAlgebra.omega : R5), by
    rw [QuadraticAlgebra.omega_mul_omega_eq_mk]
    ext <;> simp [Rat.smul_def]⟩

theorem jK_mk (z : K5) : jK z = ⟨(z.re : ℝ), (z.im : ℝ)⟩ := by
  show z.re • (1 : R5) + z.im • (QuadraticAlgebra.omega : R5) = _
  ext <;> simp [Rat.smul_def]

theorem star_jK (z : K5) : star (jK z) = jK (sigma z) := by
  rw [jK_mk, jK_mk, star_mk5, sigma_apply, QuadraticAlgebra.star_mk]
  ext <;> simp

/-- The real embedding `ℚ(√5) → ℝ`, `√5 ↦ √5`. -/
noncomputable def evK : K5 →+* ℝ := (evR.toRingHom).comp jK.toRingHom

theorem evK_r5 : evK r5 = Real.sqrt 5 := by
  have : jK r5 = ⟨0, 1⟩ := by rw [jK_mk]; ext <;> simp [r5]
  simp only [evK, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, this, evR_mk]; simp

/-- The sheets of `goldE8` over `ℚ(√5)` map, under `√5 ↦ ±√5`, to the real sheets of `E8Fold` (`proj (±√5)`). -/
theorem sheets_real :
    evK.mapMatrix (E r5 Xa) = E (Real.sqrt 5) GD.gR ∧ evK.mapMatrix (E (-r5) Xa) = E (-Real.sqrt 5) GD.gR := by
  have hF : ∀ (c : K5) (a : Matrix (Fin 8) (Fin 8) K5),
      evK.mapMatrix (c • a) = evK c • evK.mapMatrix a := by
    intro c a; refine Matrix.ext fun i j => ?_; simp
  have hX : evK.mapMatrix Xa = GD.gR := by
    refine Matrix.ext fun i j => ?_
    simp [Xa, castZ_apply, GD.gR]
  constructor
  · rw [E_map evK evK.mapMatrix hF Xa r5, hX, evK_r5]
  · rw [E_map evK evK.mapMatrix hF Xa (-r5), hX, map_neg, evK_r5]

end RealSwap

/-! ## Part 10 : the swap on `ℤ[ζ₅]`: FLT's `R₀ 5 = AdjoinRoot (cyclotomic 5 ℤ)`, `ζ ↦ ζ²` (Frobenius at 2)

An honest ring automorphism of `ℤ[ζ₅]`, no field and no `t ↦ −t` substitution: it restricts on `ℤ[φ]`, `φ⁻¹ = ζ + ζ⁴`, to
the sheet swap.  Here `√5 = 1 + 2(ζ + ζ⁴)` lives in `ℤ[ζ₅]` itself, so the sheets are written without denominators
(`10·E(t) = (5 + t) + 2tX`). -/

section Zeta5

open Polynomial CyclotomicUniv

/-- FLT's `ℤ[ζ₅]`. -/
abbrev Z5 : Type := CyclotomicUniv.R₀ 5

/-- FLT's `ζ₀ 5`. -/
noncomputable abbrev z5 : Z5 := CyclotomicUniv.ζ₀ 5

theorem z5_prim : IsPrimitiveRoot z5 5 := CyclotomicUniv.isPrimitiveRoot_ζ₀ 5

theorem z5_pow_five : z5 ^ 5 = 1 := z5_prim.pow_eq_one

theorem z5_geom : 1 + z5 + z5 ^ 2 + z5 ^ 3 + z5 ^ 4 = 0 := by
  have h := z5_prim.geom_sum_eq_zero (by norm_num)
  simpa [Finset.sum_range_succ] using h

/-- `ζ ↦ ζ^a` for `a` coprime to 5, as a ring endomorphism of `ℤ[ζ₅]`. -/
noncomputable def frobHom (a : ℕ) (ha : Nat.Coprime a 5) : Z5 →+* Z5 :=
  AdjoinRoot.lift (AdjoinRoot.of (cyclotomic 5 ℤ)) (z5 ^ a) (by
    have h := (z5_prim.pow_of_coprime a ha).isRoot_cyclotomic (by norm_num)
    have e : AdjoinRoot.of (cyclotomic 5 ℤ) = Int.castRingHom Z5 := RingHom.ext_int _ _
    rwa [Polynomial.eval₂_eq_eval_map, e, map_cyclotomic_int])

theorem frobHom_z5 (a : ℕ) (ha : Nat.Coprime a 5) : frobHom a ha z5 = z5 ^ a := AdjoinRoot.lift_root _

theorem frobHom_ext (f g : Z5 →+* Z5) (h : f z5 = g z5) : f = g := by
  have := AdjoinRoot.algHom_ext (f := cyclotomic 5 ℤ) (g₁ := f.toIntAlgHom) (g₂ := g.toIntAlgHom) h
  exact RingHom.ext fun x => DFunLike.congr_fun this x

/-- **Frobenius at 2**: `σ₂ : ζ ↦ ζ²`, a ring automorphism of `ℤ[ζ₅]` (inverse `ζ ↦ ζ³`). -/
noncomputable def sig2 : Z5 ≃+* Z5 :=
  RingEquiv.ofRingHom (frobHom 2 (by norm_num)) (frobHom 3 (by norm_num))
    (frobHom_ext _ _ (by
      simp only [RingHom.comp_apply, RingHom.id_apply, frobHom_z5]
      rw [map_pow, frobHom_z5, ← pow_mul, show 3 * 2 = 1 + 5 * 1 by norm_num, pow_add, pow_mul, z5_pow_five]; simp))
    (frobHom_ext _ _ (by
      simp only [RingHom.comp_apply, RingHom.id_apply, frobHom_z5]
      rw [map_pow, frobHom_z5, ← pow_mul, show 2 * 3 = 1 + 5 * 1 by norm_num, pow_add, pow_mul, z5_pow_five]; simp))

theorem sig2_z5 : sig2 z5 = z5 ^ 2 := frobHom_z5 2 (by norm_num)

/-- The golden element `X = ζ + ζ⁴ = 2cos(2π/5) = 1/φ`. -/
noncomputable def gX : Z5 := z5 + z5 ^ 4

/-- `√5 = 1 + 2X` in `ℤ[ζ₅]`. -/
noncomputable def sq5 : Z5 := 1 + 2 * gX

theorem gX_golden : gX * gX + gX - 1 = 0 := by
  unfold gX
  linear_combination z5_geom + (2 + z5 ^ 3) * z5_pow_five

theorem sq5_mul : sq5 * sq5 = 5 := by
  unfold sq5; linear_combination 4 * gX_golden

theorem sig2_gX : sig2 gX = -1 - gX := by
  unfold gX
  rw [map_add, map_pow, sig2_z5, ← pow_mul]
  linear_combination z5_geom + z5 ^ 3 * z5_pow_five

theorem sig2_sq5 : sig2 sq5 = -sq5 := by
  unfold sq5
  rw [map_add, map_mul, map_one, sig2_gX, map_ofNat]
  ring

/-- Denominator-free sheets: `10·E(t)(X) = (5 + t) + 2tX` for the scalar `X`. -/
noncomputable def E10 (t x : Z5) : Z5 := (5 + t) + 2 * t * x

/-- In `ℤ[ζ₅]` the golden element lies on the `+` sheet and its `σ₂`-image on the `−` sheet. -/
theorem zeta5_sheets :
    E10 sq5 gX = 10 ∧ E10 (-sq5) gX = 0 ∧ E10 sq5 (sig2 gX) = 0 ∧ E10 (-sq5) (sig2 gX) = 10 := by
  have h := sq5_mul
  have hx : 2 * gX = sq5 - 1 := by unfold sq5; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold E10; linear_combination sq5 * hx + h
  · unfold E10; linear_combination (-sq5) * hx - h
  · rw [sig2_gX]; unfold E10; linear_combination (-sq5) * hx - h
  · rw [sig2_gX]; unfold E10; linear_combination sq5 * hx + h

end Zeta5

/-! ## Part 11 : the Elser–Sloane exponent classes, and `σ` swapping them (LIVE_PROOF §7.2 bit 13)

The E₈ Coxeter element `C` has order 30 and satisfies `Φ₃₀(C) = 0` (`coxE8_phi30`, `decide +kernel`); `Φ₃₀` is irreducible of
degree 8, so the eigenvalues of `C` are the eight primitive 30th roots `ζ₃₀^k`, `k` coprime to 30 (the exponents).
`G = C⁶ + C⁻⁶` acts on the `k`-line by `ζ₅^k + ζ₅^{-k}`.  The exponents split as parallel `{1, 11, 19, 29}` (`k ≡ ±1 mod 5`,
eigenvalue `1/φ`) and perpendicular `{7, 13, 17, 23}` (`k ≡ ±2 mod 5`, eigenvalue `−φ`), and the Galois element
`a = 7` (`a ≡ 2 mod 5`, `a ≡ 1 mod 6`: `σ₂` on `ζ₅`, trivial on `ζ₃`) maps one class to the other. -/

section Exponents

open RH.Thesis.GoldenFive

/-- `Φ₃₀(C) = 0` for the E₈ Coxeter element: `C⁸ + C⁷ − C⁵ − C⁴ − C³ + C + 1 = 0`. -/
theorem coxE8_phi30 : coxE8 ^ 8 + coxE8 ^ 7 - coxE8 ^ 5 - coxE8 ^ 4 - coxE8 ^ 3 + coxE8 + 1 = 0 := by decide +kernel

/-- The exponents of the E₈ Coxeter element. -/
def parExp : Finset ℕ := {1, 11, 19, 29}
def perpExp : Finset ℕ := {7, 13, 17, 23}

theorem exps_are_units : parExp ∪ perpExp = (Finset.range 30).filter (fun k => Nat.Coprime k 30) := by decide +kernel
theorem exps_disjoint : Disjoint parExp perpExp := by decide +kernel

/-- Multiplication by 7 mod 30 swaps the two classes. -/
theorem seven_swaps_exps :
    (∀ k ∈ parExp, (7 * k) % 30 ∈ perpExp) ∧ (∀ k ∈ perpExp, (7 * k) % 30 ∈ parExp) := by decide +kernel

theorem z5_pow_mod (n : ℕ) : z5 ^ n = z5 ^ (n % 5) := by
  conv_lhs => rw [← Nat.div_add_mod n 5, pow_add, pow_mul, z5_pow_five, one_pow, one_mul]

/-- The eigenvalue of `G = C⁶ + C²⁴` on the `k`-line, in `ℤ[ζ₅]`: `ζ₅^{6k} + ζ₅^{24k}`. -/
noncomputable def eigG (k : ℕ) : Z5 := z5 ^ (6 * k) + z5 ^ (24 * k)

theorem eigG_par : ∀ k ∈ parExp, eigG k = gX := by
  intro k hk
  unfold eigG gX
  rw [z5_pow_mod (6 * k), z5_pow_mod (24 * k)]
  simp only [parExp, Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl <;> norm_num <;> ring

theorem eigG_perp : ∀ k ∈ perpExp, eigG k = sig2 gX := by
  intro k hk
  rw [sig2_gX]
  unfold eigG gX
  rw [z5_pow_mod (6 * k), z5_pow_mod (24 * k)]
  simp only [perpExp, Finset.mem_insert, Finset.mem_singleton] at hk
  have h := z5_geom
  rcases hk with rfl | rfl | rfl | rfl <;> norm_num <;> linear_combination h

/-- `σ₂` acts on the eigenvalue lines as the Galois element `a = 7` on the exponents: `σ₂(eig k) = eig (7k)`. -/
theorem sig2_eigG (k : ℕ) : sig2 (eigG k) = eigG (7 * k) := by
  unfold eigG
  rw [map_add, map_pow, map_pow, sig2_z5, ← pow_mul, ← pow_mul]
  rw [z5_pow_mod (2 * (6 * k)), z5_pow_mod (2 * (24 * k)), z5_pow_mod (6 * (7 * k)), z5_pow_mod (24 * (7 * k))]
  congr 2 <;> omega

end Exponents

/-! ## Part 12 : one swap, four places -/

open RH.Thesis.GoldenFive in
/-- **One swap, four places.**  `σ : √5 ↦ −√5` is a nontrivial `ℚ`-algebra automorphism of `ℚ(√5)` with fixed field `ℚ`;
for any `X` with `X² + X − 1 = 0` it exchanges the complementary idempotents `E(±√5)` (eigenvalues `1/φ ↔ −φ`).  It does so:
* **(a)** on `goldE8` (`C⁶ + C⁻⁶` of E₈): trace-4 sheets, the real images of which are `E8Fold.proj (±√5)`; and on the
  Coxeter exponent classes: parallel `{1, 11, 19, 29}` ↔ perpendicular `{7, 13, 17, 23}` (`k ↦ 7k mod 30`; `σ₂` on `ℤ[ζ₅]`);
* **(b)** on `B₂(167)` restricted to `span{gold1, gold2}`: rank-1 sheets with the eigenvalues `1/φ, −φ` on sheet vectors
  of the 15-space; `σ` commutes with `W` (which is the scalar `−1` there) and `σ` is not `W`;
* **(c)** on order-5 elements of `SL₂(ℚ(√5))`: each lies on exactly one sheet (by its trace), `tr(A²) = σ(tr A) = tr(σA)`, and
  the two companions are exchanged;
* **(d)** on the order-5 image sum: the pieces `(2/5)(U ± V√5)` are the sheet contributions, `σ` exchanges them, and
  their sum `(4/5)U` is `σ`-invariant. -/
theorem one_swap_four_places :
    -- the swap: an honest Galois action
    (sigma r5 = -r5 ∧ sigma ≠ AlgEquiv.refl ∧ (∀ z : K5, sigma z = z ↔ ∃ q : ℚ, z = algebraMap ℚ K5 q)) ∧
    -- (a) goldE8
    ((goldE8 * goldE8 + goldE8 - 1 = 0) ∧
      SheetPair (sigmaMat : Matrix (Fin 8) (Fin 8) K5 →+* Matrix (Fin 8) (Fin 8) K5) Xa ∧
      (E r5 Xa).trace = 4 ∧ (E (-r5) Xa).trace = 4 ∧
      evK.mapMatrix (E r5 Xa) = E (Real.sqrt 5) GD.gR ∧ evK.mapMatrix (E (-r5) Xa) = E (-Real.sqrt 5) GD.gR ∧
      (parExp ∪ perpExp = (Finset.range 30).filter (fun k => Nat.Coprime k 30)) ∧
      (∀ k ∈ parExp, eigG k = gX) ∧ (∀ k ∈ perpExp, eigG k = sig2 gX) ∧ (∀ k, sig2 (eigG k) = eigG (7 * k)) ∧
      ((∀ k ∈ parExp, (7 * k) % 30 ∈ perpExp) ∧ (∀ k ∈ perpExp, (7 * k) % 30 ∈ parExp)) ∧
      sig2 gX = -1 - gX ∧ sig2 sq5 = -sq5) ∧
    -- (b) B₂(167) on the golden plane, with W
    (((brandt167 * brandt167 + brandt167 - 1) *ᵥ gold1 = 0 ∧ (brandt167 * brandt167 + brandt167 - 1) *ᵥ gold2 = 0) ∧
      SheetPair (sigmaMat : Matrix (Fin 2) (Fin 2) K5 →+* Matrix (Fin 2) (Fin 2) K5) Xb ∧
      (E r5 Xb).trace = 1 ∧ (E (-r5) Xb).trace = 1 ∧
      (∀ w : Fin 2 → K5, Bk *ᵥ iotaK (E r5 Xb *ᵥ w) = gold5⁻¹ • iotaK (E r5 Xb *ᵥ w)) ∧
      (∀ w : Fin 2 → K5, Bk *ᵥ iotaK (E (-r5) Xb *ᵥ w) = (-gold5) • iotaK (E (-r5) Xb *ᵥ w)) ∧
      (∀ w : Fin 2 → ℤ, sigmaV (iotaK (E r5 Xb *ᵥ castV w)) = iotaK (E (-r5) Xb *ᵥ castV w)) ∧
      (∀ v : Fin 2 → K5, castZ RH.Thesis.FLT167.frobMat *ᵥ iotaK v = (-1 : K5) • iotaK v) ∧
      (∀ v : Fin 15 → K5, sigmaV (castZ RH.Thesis.FLT167.frobMat *ᵥ v) = castZ RH.Thesis.FLT167.frobMat *ᵥ sigmaV v) ∧
      sigmaV (iotaK (E r5 Xb *ᵥ castV ![1, 0])) ≠
        castZ RH.Thesis.FLT167.frobMat *ᵥ iotaK (E r5 Xb *ᵥ castV ![1, 0])) ∧
    -- (c) order-5 elements of SL₂
    ((∀ A : Matrix (Fin 2) (Fin 2) K5, A.det = 1 → A ^ 5 = 1 → A ≠ 1 →
        (((A.trace = lam r5 ∧ E r5 (A + A ^ 4) = 1 ∧ E (-r5) (A + A ^ 4) = 0) ∨
          (A.trace = lam (-r5) ∧ E r5 (A + A ^ 4) = 0 ∧ E (-r5) (A + A ^ 4) = 1)) ∧
        (A ^ 2).trace = sigma A.trace ∧ (sigmaMat A).trace = sigma A.trace)) ∧
      ((comp (lam r5)) ^ 5 = 1 ∧ (comp (lam (-r5))) ^ 5 = 1 ∧ sigmaMat (comp (lam r5)) = comp (lam (-r5)) ∧
        sigmaMat (comp (lam (-r5))) = comp (lam r5))) ∧
    -- (d) the order-5 image sum
    (∀ x : ℝ,
      GD.imageSum 5 x = contrib (Real.sqrt 5) x + contrib (-Real.sqrt 5) x ∧
      contrib (Real.sqrt 5) x = evR (rho x) ∧ contrib (-Real.sqrt 5) x = evR (star (rho x)) ∧
      star (rho x) ≠ rho x ∧ star (rho x + star (rho x)) = rho x + star (rho x) ∧
      GD.imageSum 5 x = 4 / 5 * Uf x) := by
  refine ⟨⟨sigma_r5, sigma_ne_id, sigma_fixed_iff⟩, ?_, ?_, ?_, ?_⟩
  · obtain ⟨hP, h1, h2⟩ := sheets_goldE8
    obtain ⟨r1, r2⟩ := sheets_real
    exact ⟨goldE8_golden_vendored, hP, h1, h2, r1, r2, exps_are_units, eigG_par, eigG_perp, sig2_eigG,
      seven_swaps_exps, sig2_gX, sig2_sq5⟩
  · obtain ⟨hP, t1, t2, e1, e2, s1, s2⟩ := sheets_brandt167
    exact ⟨(order_five_golden_vendored.{0}).2.2, hP, t1, t2, e1, e2, s1, W_iotaK, sigma_comm_W, sigma_ne_W⟩
  · exact ⟨fun A h1 h2 h3 => order5_sheet A h1 h2 h3, companions⟩
  · intro x
    exact ⟨imageSum_split x, contrib_pos_eq x, contrib_neg_eq x, star_rho_ne x, star_rho_add_star x, imageSum_eq_U x⟩

end RH.Plans.SheetSwap
