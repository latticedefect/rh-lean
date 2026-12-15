import Mathlib
import Vendor.Whole.Dec14.CodeDescent.CodeDescent
import Vendor.Whole.Dec14.PrimeLadder.PrimeLadder

/-!
# The Δ-step: every 24 coordinates, one more cusp direction and one more shell deleted

Tom, 2026-12-14: "put the 24 to 48 delta step in the tree". A theta series in `n` dimensions has weight `n/2`, so
every 24 dimensions the level-one forms gain one more cusp direction (`Δ`, weight 12) and one more shell can be
deleted; for doubly-even self-dual codes, every 24 coordinates Gleason's ring gains one more generator
`D = φ₂₄ = x⁴y⁴(x⁴ − y⁴)⁴` (`RH.CodeLadder.phi24`). Everything below is proved for general `m` unless a number is named.

**1. The solve** (§1–§2). A family `Gⱼ` with functionals `ℓᵢ`, `ℓᵢ(Gⱼ) = 0` for `i < j` and `ℓᵢ(Gᵢ) = 1` (`UniTri`), has a
lower unitriangular matrix of determinant 1 (`triM_det`), so for any targets there is exactly one coefficient vector
(`tri_unique`), exactly one element of the span (`tri_span_unique`), and the family is independent
(`tri_linearIndependent`). `A^a (X B)^j` with `A(0) = B(0) = 1` is `X^j (1 + O(X))` (`coeff_lead`).

**2. Codes, every `m`** (§3–§5). At `x = 1` in `t = y⁴`: `W₈ = 1 + 14t + t²` (`wT`), `D = t(1 − t)⁴` (`dT`); the
generators `W₈^{3(m−j)} D^j`, `j = 0..m` (`genT`), are unitriangular in `A₀, A₄, …, A_{4m}` (`genT_uniTri`). So in degree
`24m` exactly one enumerator in their span has `A₀ = 1`, `A₄ = ⋯ = A_{4m} = 0` (`code_extremal_unique`; in `(x, y)` with
the tree's `W8`, `phi24`, `A₁ = ⋯ = A_{4m} = 0`: `code_extremal_unique_xy`), with `c₀ = 1`, `c₁ = −42m`
(`extC_zero_one`), of degree `24m` (`extT_deg`). The coefficient of `y^t` in `W_C(1, y)` is the tree's word count
(`coeff_wEnum_one_X`). **`m = 1` is Golay**: `W₈³ − 42D` (`extC_one`) is Golay's enumerator (`golay_is_extremal`, from
`gleason_24` and `golay_wcount`). **`m = 2`** (length 48): `W₈⁶ − 84W₈³D + 246D²`, `A₁₂ = 17296`, `A₁₆ = 535095`,
`A₂₀ = 3995376`, `A₂₄ = 7681680`, the full distribution (`extremal48`). **`m = 3`** (length 72):
`W₈⁹ − 126W₈⁶D + 3015W₈³D² − 4398D³`, `A₁₆ = 249849 > 0` (`extremal72`).

**3. Lattices, every `m`** (§7–§8). `latGen m j = E₄^{3(m−j)} Δ^j` (Mathlib's `E₄`, `Δ`, products by
`ModularForm.mul`/`pow`) has `q`-expansion the product of Mathlib's (`qExp_latGen`) and is `q^j + O(q^{j+1})`
(`latGen_coeff_lt`, `latGen_coeff_self`). With Mathlib's Sturm bound (`eq_zero_of_coeff_le`): the `E₄^{3(m−j)} Δ^j` span
all of `M_{12m}(SL₂ℤ)` (`latGen_span`), form a basis (`latBasis`), `dim = m + 1` (`finrank_weight_twelve_mul`, which
also matches Mathlib's `dimension_level_one`), and exactly one form of weight `12m` is `1 + O(q^{m+1})`
(`lat_extremal_unique`). **`m = 1`**: `E₄³ − 720Δ = Θ_Λ = E₁₂ − (65520/691)Δ`, `q² = 196560` (`latExt_one`,
`latExt_one_eq_leech`, via `RH.LeechLock.leech_theta_unique`). **`m = 2`**: `E₄⁶ − 1440E₄³Δ + 125280Δ²`,
`q³ = 52416000`, `q⁴ = 39007332000` (`latExt_two`). **`m = 3`**: `E₄⁹ − 2160E₄⁶Δ + 965520E₄³Δ² − 27302400Δ³`,
`q⁴ = 6218175600` (`latExt_three`). All to `q¹¹` (`extremal_kissing`).

**4. One map** (§9). At `x = θ₃(2τ)`, `y = θ₂(2τ)` (CodeDescent's `Xs`, `Ys`, series in `s = q^{1/4}`), for all `a, j`:
`W₈^a φ₂₄^j` has only powers of `q` below `s⁴⁵` and the `q`-coefficients of `16^j E₄^a Δ^j` to `q¹¹` (`theta_gen`), so
every integer combination of the code generators of degree `24m` goes to the same combination of the lattice
generators of weight `12m`, `16^j` on the `j`-th (`theta_span`, `thetaImage`). The image of the extremal code has
`q¹ = 48m` for every `m ≥ 1` (`image_q1`), the extremal form `q¹ = 0`: they differ (`image_not_extremal`).

**5. Not overclaimed** (§9–§11). Length 24: Golay `↦ E₄³ − 672Δ`, Leech `= E₄³ − 720Δ`, the difference is `48Δ`, and
`48 = 720 − 672` is the `q¹` coefficient and the number of norm-2 vectors `±2eᵢ` of Construction A of Golay
(`golay_vs_leech`). Length 48: the image is `E₄⁶ − 1344E₄³Δ + 62976Δ² = 1 + 96q + 4512q² + 70982784q³ + ⋯`, the extremal
form plus `96E₄³Δ − 62304Δ²` (`image48`); length 72: `1 + 144q + 10224q² + 477120q³ + ⋯` (`image72`). Every
Construction A carries the `2n` roots `±2eᵢ`, a weight-`w` word lifts to a vector with `y · y = w` (norm `w/2`: a
weight-12 word gives norm 6, the extremal 48-dimensional minimum, inside a lattice whose minimum is 2), and with no word
of weight below 5 the roots are exactly the `±2eᵢ` (`constrA_roots`). Primes: QR(23)^ is Golay after `tau23`, so it is
the extremal code at 24 with 48 roots (`qr23_extremal`); QR(47)^ is doubly even of dimension 24 with Construction A
even unimodular of rank 48 (`qr47_rung`), and its roots are the 96 `±2eᵢ` if it has no word of weight below 5.
`delta_step` puts §2–§5 in one statement for every `m`.

Cited, not proved here: Gleason's theorem (every doubly-even self-dual enumerator lies in `ℤ[W₈, D]`); Mallows–Sloane
(`A_{4m+4} > 0` for every `m`; proved here for `m = 1, 2, 3`); the theta map `Θ_{constrA C} = W_C(θ₃(2τ), θ₂(2τ))`
(Broué–Enguehard) as an identity of functions, and `W₈ ↦ E₄`, `D ↦ 16Δ` beyond `q¹¹` (Sage to `q³⁰`); that the extremal
forms of weight 24 and 36 are theta series of lattices (the three extremal 48-dimensional lattices `P₄₈p, P₄₈q, P₄₈n`;
Nebe's 72-dimensional lattice), so the kissing numbers are lattice facts; that QR(47)^ has minimum distance 12 and the
`m = 2` extremal distribution (Sage, receipt `compute/receipts/2026-12-14_delta_step/`; a Lean count of its `2²⁴` words
is out of reach); whether a doubly-even self-dual `[72, 36, 16]` code exists (open).
-/

set_option autoImplicit false

namespace RH.DeltaStep

open Matrix Finset PowerSeries RH.OpenAIERH.Tensor RH.CodeLadder RH.CodeDescent

/-! ## 1. A unitriangular family: exactly one combination with prescribed leading coefficients -/

section Tri

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

/-- The matrix `ℓᵢ(Gⱼ)` of a family `G` against functionals `ℓ`. -/
def triM {n : ℕ} (ℓ : Fin n → V →ₗ[R] R) (G : Fin n → V) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j => ℓ i (G j)

/-- A family is **unitriangular** against the functionals: `ℓᵢ(Gⱼ) = 0` for `i < j` and `ℓᵢ(Gᵢ) = 1`. -/
def UniTri {n : ℕ} (ℓ : Fin n → V →ₗ[R] R) (G : Fin n → V) : Prop :=
  (∀ i j, i < j → ℓ i (G j) = 0) ∧ ∀ i, ℓ i (G i) = 1

theorem triM_det {n : ℕ} {ℓ : Fin n → V →ₗ[R] R} {G : Fin n → V} (h : UniTri ℓ G) : (triM ℓ G).det = 1 := by
  rw [Matrix.det_of_isLowerTriangular (triM ℓ G) (fun i j hij => by simpa [triM] using h.1 i j hij)]
  exact Finset.prod_eq_one fun i _ => by simpa [triM] using h.2 i

theorem apply_sum {n : ℕ} (ℓ : Fin n → V →ₗ[R] R) (G : Fin n → V) (c : Fin n → R) (i : Fin n) :
    ℓ i (∑ j, c j • G j) = (triM ℓ G *ᵥ c) i := by
  simp only [map_sum, map_smul, smul_eq_mul, mulVec, dotProduct, triM, Matrix.of_apply]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

/-- **The triangular solve.** For a unitriangular family and any target values `bᵢ` there is exactly one coefficient
vector `c` with `ℓᵢ(∑ⱼ cⱼ Gⱼ) = bᵢ` for all `i`: the matrix is lower unitriangular, of determinant 1. -/
theorem tri_unique {n : ℕ} {ℓ : Fin n → V →ₗ[R] R} {G : Fin n → V} (h : UniTri ℓ G) (b : Fin n → R) :
    ∃! c : Fin n → R, ∀ i, ℓ i (∑ j, c j • G j) = b i := by
  have hu : IsUnit (triM ℓ G).det := by rw [triM_det h]; exact isUnit_one
  refine ⟨(triM ℓ G)⁻¹ *ᵥ b, fun i => ?_, fun c hc => ?_⟩
  · rw [apply_sum, mulVec_mulVec, mul_nonsing_inv _ hu, one_mulVec]
  · have hc' : triM ℓ G *ᵥ c = b := funext fun i => by rw [← apply_sum, hc i]
    rw [← hc', mulVec_mulVec, nonsing_inv_mul _ hu, one_mulVec]

/-- A unitriangular family is linearly independent. -/
theorem tri_linearIndependent {n : ℕ} {ℓ : Fin n → V →ₗ[R] R} {G : Fin n → V} (h : UniTri ℓ G) :
    LinearIndependent R G := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  obtain ⟨c0, -, huniq⟩ := tri_unique h 0
  have h1 := huniq c fun i => by rw [hc, map_zero]; rfl
  have h2 := huniq 0 fun i => by simp
  rw [h1, ← h2]
  exact fun _ => rfl

/-- **Exactly one element of the span** with the prescribed values `ℓᵢ = bᵢ`. -/
theorem tri_span_unique {n : ℕ} {ℓ : Fin n → V →ₗ[R] R} {G : Fin n → V} (h : UniTri ℓ G) (b : Fin n → R) :
    ∃! P, P ∈ Submodule.span R (Set.range G) ∧ ∀ i, ℓ i P = b i := by
  obtain ⟨c, hc, -⟩ := tri_unique h b
  refine ⟨∑ j, c j • G j, ⟨Submodule.mem_span_range_iff_exists_fun R |>.2 ⟨c, rfl⟩, hc⟩, ?_⟩
  rintro P ⟨hP, hPb⟩
  obtain ⟨c', rfl⟩ := (Submodule.mem_span_range_iff_exists_fun R).1 hP
  obtain ⟨_, _, huniq⟩ := tri_unique h b
  rw [huniq c' hPb, huniq c hc]

/-- The coefficient vector solving `ℓᵢ = bᵢ`: `M⁻¹ b`. -/
noncomputable def triSol {n : ℕ} (ℓ : Fin n → V →ₗ[R] R) (G : Fin n → V) (b : Fin n → R) : Fin n → R :=
  (triM ℓ G)⁻¹ *ᵥ b

theorem triSol_spec {n : ℕ} {ℓ : Fin n → V →ₗ[R] R} {G : Fin n → V} (h : UniTri ℓ G) (b : Fin n → R) (i : Fin n) :
    ℓ i (∑ j, triSol ℓ G b j • G j) = b i := by
  have hu : IsUnit (triM ℓ G).det := by rw [triM_det h]; exact isUnit_one
  rw [apply_sum, triSol, mulVec_mulVec, mul_nonsing_inv _ hu, one_mulVec]

theorem triSol_unique {n : ℕ} {ℓ : Fin n → V →ₗ[R] R} {G : Fin n → V} (h : UniTri ℓ G) (b : Fin n → R)
    (c : Fin n → R) (hc : ∀ i, ℓ i (∑ j, c j • G j) = b i) : c = triSol ℓ G b := by
  obtain ⟨_, _, huniq⟩ := tri_unique h b
  rw [huniq c hc, huniq _ (triSol_spec h b)]

end Tri

/-! ## 2. Power series of the shape `A^a (X B)^j`: leading term `X^j` with coefficient 1 -/

section Lead

variable {R : Type*} [CommRing R]

/-- If `A(0) = 1` and `B = X·B'` with `B'(0) = 1`, then `A^a B^j = X^j (1 + O(X))`: its coefficients below `j` vanish
and its coefficient at `j` is `1`. -/
theorem coeff_lead (A B' : PowerSeries R) (hA : constantCoeff A = 1) (hB : constantCoeff B' = 1) (a j i : ℕ) :
    coeff i (A ^ a * (X * B') ^ j) = if i < j then 0 else if i = j then 1 else coeff (i - j) (A ^ a * B' ^ j) := by
  have e : A ^ a * (X * B') ^ j = X ^ j * (A ^ a * B' ^ j) := by ring
  rw [e, coeff_X_pow_mul']
  by_cases hij : i < j
  · rw [if_neg (by omega), if_pos hij]
  · rw [if_pos (by omega), if_neg hij]
    split_ifs with h
    · subst h
      rw [Nat.sub_self, coeff_zero_eq_constantCoeff_apply, map_mul, map_pow, map_pow, hA, hB, one_pow, one_pow,
        one_mul]
    · rfl

/-- `coeff₁(A^n) = n·coeff₁(A)` when `A(0) = 1`. -/
theorem coeff_one_pow (A : PowerSeries R) (hA : constantCoeff A = 1) (n : ℕ) :
    coeff 1 (A ^ n) = n * coeff 1 A := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, coeff_mul, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero, Finset.sum_singleton]
    simp only [coeff_zero_eq_constantCoeff_apply, map_pow, hA, one_pow, ih, zero_add]
    push_cast
    ring

end Lead

/-! ## 3. Codes: the enumerators of degree `24m` in the variable `t = y⁴` -/

section Code

variable {R : Type} [CommRing R]

/-- `W₈(1, y)` in the variable `t = y⁴`: `1 + 14t + t²`. -/
noncomputable def wT : PowerSeries R := 1 + 14 * X + X ^ 2

/-- Gleason's `D = φ₂₄ = x⁴y⁴(x⁴ − y⁴)⁴` at `x = 1`, in `t = y⁴`: `t(1 − t)⁴`. -/
noncomputable def dT : PowerSeries R := X * (1 - X) ^ 4

theorem wT_eq_C : (wT : PowerSeries R) = 1 + C 14 * X + X ^ 2 := by rw [wT, map_ofNat]

theorem wT_const : constantCoeff (wT : PowerSeries R) = 1 := by simp [wT]

theorem dT_const : constantCoeff ((1 - X) ^ 4 : PowerSeries R) = 1 := by simp

/-- The `m + 1` generators of degree `24m`: `W₈^{3(m−j)} D^j`, `j = 0, …, m`, at `x = 1`, in `t = y⁴`. -/
noncomputable def genT (m : ℕ) (j : Fin (m + 1)) : PowerSeries R := wT ^ (3 * (m - j)) * dT ^ (j : ℕ)

/-- The functionals `A_{4i} = coeff_{tⁱ}`, `i = 0, …, m`. -/
noncomputable def coeffT (m : ℕ) (i : Fin (m + 1)) : PowerSeries R →ₗ[R] R := coeff (i : ℕ)

/-- **Triangularity of the code generators.** `D^j = t^j (1 − t)^{4j}` and `W₈ = 1 + O(t)`, so the generator `j` has
coefficients `0` below `t^j` and `1` at `t^j`: the `A_{4j}` row is triangular with ones on the diagonal. -/
theorem genT_coeff (m : ℕ) (j : Fin (m + 1)) (i : ℕ) :
    coeff i (genT m j : PowerSeries R) =
      if i < j then 0 else if i = j then 1 else coeff (i - j) (wT ^ (3 * (m - j)) * ((1 - X) ^ 4) ^ (j : ℕ)) :=
  coeff_lead _ _ wT_const dT_const _ _ _

theorem genT_uniTri (m : ℕ) : UniTri (coeffT m) (genT m : Fin (m + 1) → PowerSeries R) := by
  refine ⟨fun i j hij => ?_, fun i => ?_⟩
  · simp only [coeffT, genT_coeff, if_pos (show (i : ℕ) < j from hij)]
  · simp only [coeffT, genT_coeff, lt_irrefl, if_false, if_true]

/-- The target of an extremal enumerator: `A₀ = 1`, `A₄ = ⋯ = A_{4m} = 0`. -/
def e0 (m : ℕ) (i : Fin (m + 1)) : R := if (i : ℕ) = 0 then 1 else 0

/-- **The code Δ-step, for every `m`.** In degree `24m` there is exactly one polynomial in the span of the
`W₈^{3(m−j)} D^j` (`j = 0, …, m`) with `A₀ = 1` and `A₄ = A₈ = ⋯ = A_{4m} = 0`: the extremal enumerator. -/
theorem code_extremal_unique (m : ℕ) :
    ∃! P : PowerSeries R, P ∈ Submodule.span R (Set.range (genT m)) ∧ ∀ i : Fin (m + 1), coeff (i : ℕ) P = e0 m i :=
  tri_span_unique (genT_uniTri m) (e0 m)

/-- The generators are linearly independent: the span has dimension `m + 1`. -/
theorem genT_linearIndependent (m : ℕ) : LinearIndependent R (genT m : Fin (m + 1) → PowerSeries R) :=
  tri_linearIndependent (genT_uniTri m)

/-- The coefficients of the extremal enumerator on the generators. -/
noncomputable def extC (m : ℕ) : Fin (m + 1) → R := triSol (coeffT m) (genT m) (e0 m)

/-- The extremal enumerator of length `24m`, at `x = 1`, in `t = y⁴`: `∑ⱼ cⱼ W₈^{3(m−j)} Dʲ`. -/
noncomputable def extT (m : ℕ) : PowerSeries R := ∑ j, extC (R := R) m j • genT m j

theorem extT_spec (m : ℕ) (i : Fin (m + 1)) : coeff (i : ℕ) (extT m : PowerSeries R) = e0 m i :=
  triSol_spec (genT_uniTri m) (e0 m) i

/-- Any coefficient vector giving `A₀ = 1`, `A₄ = ⋯ = A_{4m} = 0` is `extC m`. -/
theorem extC_unique (m : ℕ) (c : Fin (m + 1) → R) (hc : ∀ i : Fin (m + 1), coeff (i : ℕ) (∑ j, c j • genT (R := R) m j) = e0 m i) :
    c = extC m :=
  triSol_unique (genT_uniTri m) (e0 m) c hc

/-- `c₀ = 1` and, for `m ≥ 1`, `c₁ = −42m`: the extremal enumerator is `W₈^{3m} − 42m W₈^{3(m−1)} D + ⋯`. -/
theorem extC_zero_one (m : ℕ) (hm : 1 ≤ m) :
    extC m 0 = (1 : R) ∧ extC m ⟨1, by omega⟩ = -(42 * m : R) := by
  have hsum : ∀ i : ℕ, coeff i (extT m : PowerSeries R) =
      ∑ j : Fin (m + 1), extC m j * coeff i (genT m j : PowerSeries R) := by
    intro i
    simp [extT, map_sum, smul_eq_mul]
  have h0 := extT_spec (R := R) m 0
  have h1 := extT_spec (R := R) m ⟨1, by omega⟩
  rw [hsum] at h0 h1
  simp only [e0, Fin.val_zero, if_true] at h0
  simp only [e0, one_ne_zero, if_false] at h1
  rw [Fin.sum_univ_succ] at h0 h1
  have hz : ∀ j : Fin m, coeff 0 (genT m j.succ : PowerSeries R) = 0 := fun j => by
    rw [genT_coeff, if_pos (by simp)]
  have hg00 : coeff 0 (genT m 0 : PowerSeries R) = 1 := by rw [genT_coeff]; simp
  simp only [hz, mul_zero, Finset.sum_const_zero, add_zero, hg00, mul_one] at h0
  refine ⟨h0, ?_⟩
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  rw [Fin.sum_univ_succ] at h1
  have hz2 : ∀ j : Fin m', coeff 1 (genT (m' + 1) j.succ.succ : PowerSeries R) = 0 := fun j => by
    rw [genT_coeff, if_pos (by simp)]
  have hg11 : coeff 1 (genT (m' + 1) (0 : Fin (m' + 1)).succ : PowerSeries R) = 1 := by
    rw [genT_coeff]; simp
  have hg01 : coeff 1 (genT (m' + 1) 0 : PowerSeries R) = 42 * (m' + 1 : R) := by
    rw [genT, Fin.val_zero, pow_zero, mul_one, Nat.sub_zero, coeff_one_pow _ wT_const]
    simp [wT, coeff_X_pow, map_ofNat]
    ring
  simp only [hz2, mul_zero, Finset.sum_const_zero, add_zero, hg11, mul_one, hg01, h0] at h1
  have e1 : extC (m' + 1) ⟨1, by omega⟩ = extC (R := R) (m' + 1) (0 : Fin (m' + 1)).succ := rfl
  rw [e1]
  push_cast
  linear_combination h1

end Code

/-! ## 4. The same enumerators in `(x, y)`: `y⁴ = t` -/

section CodeXY

variable {R : Type} [CommRing R]

/-- The code generators as functions of `(x, y)`, from the tree's `W8` and `phi24`: `W₈^{3(m−j)} φ₂₄^j`. -/
def cgen {S : Type} [CommRing S] (m : ℕ) (j : Fin (m + 1)) (x y : S) : S := W8 x y ^ (3 * (m - j)) * phi24 x y ^ (j : ℕ)

theorem W8_one_X : W8 (1 : PowerSeries R) X = expand 4 four_ne_zero wT := by
  simp only [W8, wT, map_add, map_mul, map_pow, map_one, map_ofNat, expand_X, one_pow]
  ring

theorem phi24_one_X : phi24 (1 : PowerSeries R) X = expand 4 four_ne_zero dT := by
  simp only [phi24, dT, map_sub, map_mul, map_pow, map_one, expand_X, one_pow, one_mul]

/-- At `x = 1` the generator in `y` is the generator in `t` with `t = y⁴`. -/
theorem cgen_one_X (m : ℕ) (j : Fin (m + 1)) : cgen m j (1 : PowerSeries R) X = expand 4 four_ne_zero (genT m j) := by
  rw [cgen, genT, W8_one_X, phi24_one_X, map_mul, map_pow, map_pow]

theorem sum_cgen_one_X (m : ℕ) (c : Fin (m + 1) → R) :
    ∑ j, c j • cgen m j (1 : PowerSeries R) X = expand 4 four_ne_zero (∑ j, c j • genT m j) := by
  rw [map_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [cgen_one_X, expand_smul]

/-- The extremal enumerator of length `24m` at `x = 1`, as a series in `y`: `A_k` is the coefficient of `y^k`. -/
noncomputable def extY (m : ℕ) : PowerSeries R := ∑ j, extC (R := R) m j • cgen m j (1 : PowerSeries R) X

theorem extY_eq (m : ℕ) : (extY m : PowerSeries R) = expand 4 four_ne_zero (extT m) := sum_cgen_one_X m _

/-- `A_k` of the extremal enumerator: `A_{4i}` is the `tⁱ` coefficient, and `A_k = 0` for `4 ∤ k`. -/
theorem extY_coeff (m k : ℕ) : coeff k (extY m : PowerSeries R) = if 4 ∣ k then coeff (k / 4) (extT m) else 0 := by
  rw [extY_eq, coeff_expand]

/-- **The code Δ-step in `(x, y)`, for every `m`.** In degree `24m` there is exactly one enumerator in the span of
`W₈^{3(m−j)} φ₂₄^j` (at `x = 1`) with `A₀ = 1` and `A_k = 0` for `1 ≤ k ≤ 4m`; it is `extY m`. -/
theorem code_extremal_unique_xy (m : ℕ) :
    ∃! P : PowerSeries R, P ∈ Submodule.span R (Set.range fun j => cgen m j (1 : PowerSeries R) X) ∧
      ∀ k ≤ 4 * m, coeff k P = if k = 0 then 1 else 0 := by
  have hspec : ∀ k ≤ 4 * m, coeff k (extY m : PowerSeries R) = if k = 0 then 1 else 0 := by
    intro k hk
    rw [extY_coeff]
    split_ifs with h4 h0 h0
    · subst h0
      simpa [e0] using extT_spec (R := R) m 0
    · obtain ⟨i, rfl⟩ := h4
      have := extT_spec (R := R) m ⟨i, by omega⟩
      simp only [e0] at this
      rw [Nat.mul_div_cancel_left _ (by norm_num), this, if_neg (by omega)]
    · exact absurd (h0 ▸ dvd_zero 4) h4
    · rfl
  refine ⟨extY m, ⟨(Submodule.mem_span_range_iff_exists_fun R).2 ⟨extC m, rfl⟩, hspec⟩, ?_⟩
  rintro P ⟨hP, hPk⟩
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun R).1 hP
  have hc : c = extC m := by
    refine extC_unique m c fun i => ?_
    have := hPk (4 * i) (by omega)
    rw [sum_cgen_one_X, coeff_expand_mul] at this
    rw [this, e0]
    simp
  rw [hc]
  rfl

/-- The coefficient of `y^t` in `W_C(1, y)` is the number of words of weight `t`. -/
theorem coeff_wEnum_one_X {k n : ℕ} (gen : Matrix (Fin k) (Fin n) (ZMod 2)) (t : ℕ) :
    coeff t (wEnum gen (1 : PowerSeries R) X) = wcount gen t := by
  rw [wEnum_eq_sum, map_sum]
  simp only [one_pow, one_mul, ← map_natCast (C (R := R)), coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · have : wcount gen t = 0 := by
      rw [wcount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro v _ hv
      have := wt_le (v ᵥ* gen)
      rw [Finset.mem_range] at h
      omega
    rw [this, Nat.cast_zero]

/-- **`m = 1` is Golay.** The Golay enumerator `W₈³ − 42φ₂₄` (`RH.CodeLadder.gleason_24`) is the extremal enumerator
of length 24, and its weight counts (`golay_wcount`) are the extremal coefficients. -/
theorem golay_is_extremal :
    wEnum golayGen (1 : PowerSeries R) X = extY 1 ∧ ∀ t, (wcount golayGen t : R) = coeff t (extY 1 : PowerSeries R) := by
  have hmem : wEnum golayGen (1 : PowerSeries R) X ∈
      Submodule.span R (Set.range fun j => cgen 1 j (1 : PowerSeries R) X) := by
    refine (Submodule.mem_span_range_iff_exists_fun R).2 ⟨![1, -42], ?_⟩
    rw [(gleason_24 _ _).2, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, cgen, one_smul, neg_smul, Fin.val_zero, Fin.val_one]
    norm_num
    rw [smul_eq_C_mul, map_ofNat]
    ring
  have hcoef : ∀ k ≤ 4 * 1, coeff k (wEnum golayGen (1 : PowerSeries R) X) = if k = 0 then 1 else 0 := by
    intro k hk
    rw [coeff_wEnum_one_X, golay_wcount]
    interval_cases k <;> simp [golayA]
  obtain ⟨P, _, huniq⟩ := code_extremal_unique_xy (R := R) 1
  have h1 := huniq _ ⟨hmem, hcoef⟩
  have h2 := huniq (extY 1) ⟨(Submodule.mem_span_range_iff_exists_fun R).2 ⟨extC 1, rfl⟩, fun k hk => by
    rw [extY_coeff]
    split_ifs with h4 h0 h0
    · subst h0
      simpa [e0] using extT_spec (R := R) 1 0
    · obtain ⟨i, rfl⟩ := h4
      have := extT_spec (R := R) 1 ⟨i, by omega⟩
      simp only [e0] at this
      rw [Nat.mul_div_cancel_left _ (by norm_num), this, if_neg (by omega)]
    · exact absurd (h0 ▸ dvd_zero 4) h4
    · rfl⟩
  have hG : wEnum golayGen (1 : PowerSeries R) X = extY 1 := h1.trans h2.symm
  exact ⟨hG, fun t => by rw [← hG, coeff_wEnum_one_X]⟩

end CodeXY

/-! ## 5. Degree bounds: the enumerator of length `24m` has degree `6m` in `t` -/

section Deg

variable {R : Type} [CommRing R]

/-- `F` has degree at most `d`: every coefficient above `d` vanishes. -/
def DegLE (d : ℕ) (F : PowerSeries R) : Prop := ∀ k, d < k → coeff k F = 0

theorem DegLE.mono {d e : ℕ} {F : PowerSeries R} (h : DegLE d F) (hde : d ≤ e) : DegLE e F :=
  fun k hk => h k (by omega)

theorem DegLE.mul {a b : ℕ} {F G : PowerSeries R} (hF : DegLE a F) (hG : DegLE b G) : DegLE (a + b) (F * G) := by
  intro k hk
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun p hp => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
  by_cases h : a < p.1
  · rw [hF _ h, zero_mul]
  · rw [hG _ (by omega), mul_zero]

theorem DegLE.pow {a : ℕ} {F : PowerSeries R} (hF : DegLE a F) (n : ℕ) : DegLE (n * a) (F ^ n) := by
  induction n with
  | zero =>
    intro k hk
    rw [pow_zero, coeff_one, if_neg (by omega)]
  | succ n ih =>
    rw [pow_succ, Nat.succ_mul]
    exact ih.mul hF

theorem DegLE.smul {d : ℕ} {F : PowerSeries R} (hF : DegLE d F) (c : R) : DegLE d (c • F) := by
  intro k hk
  rw [coeff_smul, hF k hk, smul_zero]

theorem DegLE.sum {d n : ℕ} {F : Fin n → PowerSeries R} (hF : ∀ j, DegLE d (F j)) : DegLE d (∑ j, F j) := by
  intro k hk
  rw [map_sum]
  exact Finset.sum_eq_zero fun j _ => hF j k hk

theorem wT_deg : DegLE 2 (wT : PowerSeries R) := by
  intro k hk
  rw [wT, ← map_ofNat (C (R := R)) 14, map_add, map_add, coeff_one, coeff_C_mul, coeff_X, coeff_X_pow,
    if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  simp

theorem dT_deg : DegLE 5 (dT : PowerSeries R) := by
  have h1 : DegLE 1 (X : PowerSeries R) := fun k hk => by rw [coeff_X, if_neg (by omega)]
  have h2 : DegLE 1 (1 - X : PowerSeries R) := fun k hk => by
    rw [map_sub, coeff_one, coeff_X, if_neg (by omega), if_neg (by omega), sub_zero]
  exact (h1.mul (h2.pow 4)).mono (by norm_num)

/-- **The generator `W₈^{3(m−j)} D^j` has degree `6m − j ≤ 6m` in `t`** (length `24m` in `y`). -/
theorem genT_deg (m : ℕ) (j : Fin (m + 1)) : DegLE (6 * m) (genT m j : PowerSeries R) :=
  ((wT_deg.pow _).mul (dT_deg.pow _)).mono (by have := j.isLt; omega)

theorem extT_deg (m : ℕ) : DegLE (6 * m) (extT m : PowerSeries R) :=
  DegLE.sum fun j => (genT_deg m j).smul _

end Deg

/-! ## 6. The code rungs `m = 1, 2, 3` in numbers -/

section CodeNumbers

theorem head_X {R : Type} [CommRing R] (N : ℕ) :
    head N (X : PowerSeries R) = (List.range N).map fun k => if k = 1 then 1 else 0 := by
  refine List.map_congr_left fun k _ => ?_
  rw [coeff_X]

theorem coeff_of_head {R : Type} [CommRing R] {N : ℕ} {F : PowerSeries R} {L : List R} (h : head N F = L) {k : ℕ}
    (hk : k < N) : coeff k F = L.getD k 0 := by
  rw [← h, head_getD, if_pos hk]

/-- The extremal enumerator of length 24 in `t = y⁴`: `A₀, A₄, …, A₂₄`. -/
def L24 : List ℤ := [1, 0, 759, 2576, 759, 0, 1]

/-- The extremal enumerator of length 48 in `t = y⁴`: `A₀, A₄, …, A₄₈`. -/
def L48 : List ℤ := [1, 0, 0, 17296, 535095, 3995376, 7681680, 3995376, 535095, 17296, 0, 0, 1]

/-- The extremal enumerator of length 72 in `t = y⁴`: `A₀, A₄, …, A₇₂`. -/
def L72 : List ℤ := [1, 0, 0, 0, 249849, 18106704, 462962955, 4397342400, 16602715899, 25756721120, 16602715899,
  4397342400, 462962955, 18106704, 249849, 0, 0, 0, 1]

theorem head_c1 : head 7 ((wT : PowerSeries ℤ) ^ 3 * dT ^ 0 + C (-42) * (wT ^ 0 * dT ^ 1)) = L24 := by
  simp only [wT_eq_C, dT, CodeDescent.head_add, CodeDescent.head_mul, CodeDescent.head_pow,
    CodeDescent.head_sub, CodeDescent.head_one, head_X, CodeDescent.head_C]
  decide +kernel

theorem head_c2 :
    head 13 ((wT : PowerSeries ℤ) ^ 6 * dT ^ 0 + C (-84) * (wT ^ 3 * dT ^ 1) + C 246 * (wT ^ 0 * dT ^ 2)) = L48 := by
  simp only [wT_eq_C, dT, CodeDescent.head_add, CodeDescent.head_mul, CodeDescent.head_pow,
    CodeDescent.head_sub, CodeDescent.head_one, head_X, CodeDescent.head_C]
  decide +kernel

theorem head_c3 :
    head 19 ((wT : PowerSeries ℤ) ^ 9 * dT ^ 0 + C (-126) * (wT ^ 6 * dT ^ 1) + C 3015 * (wT ^ 3 * dT ^ 2) +
      C (-4398) * (wT ^ 0 * dT ^ 3)) = L72 := by
  simp only [wT_eq_C, dT, CodeDescent.head_add, CodeDescent.head_mul, CodeDescent.head_pow,
    CodeDescent.head_sub, CodeDescent.head_one, head_X, CodeDescent.head_C]
  decide +kernel

theorem sum_smul_genT {R : Type} [CommRing R] (m : ℕ) (c : Fin (m + 1) → R) :
    ∑ j, c j • (genT m j : PowerSeries R) = ∑ j, C (c j) * genT m j :=
  Finset.sum_congr rfl fun _ _ => smul_eq_C_mul _ _

theorem sum_c1 : ∑ j, C ((![1, -42] : Fin 2 → ℤ) j) * (genT 1 j : PowerSeries ℤ) =
    wT ^ 3 * dT ^ 0 + C (-42) * (wT ^ 0 * dT ^ 1) := by
  rw [Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, map_one, one_mul]
  rfl

theorem sum_c2 : ∑ j, C ((![1, -84, 246] : Fin 3 → ℤ) j) * (genT 2 j : PowerSeries ℤ) =
    wT ^ 6 * dT ^ 0 + C (-84) * (wT ^ 3 * dT ^ 1) + C 246 * (wT ^ 0 * dT ^ 2) := by
  rw [Fin.sum_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, map_one, one_mul]
  rfl

theorem sum_c3 : ∑ j, C ((![1, -126, 3015, -4398] : Fin 4 → ℤ) j) * (genT 3 j : PowerSeries ℤ) =
    wT ^ 9 * dT ^ 0 + C (-126) * (wT ^ 6 * dT ^ 1) + C 3015 * (wT ^ 3 * dT ^ 2) + C (-4398) * (wT ^ 0 * dT ^ 3) := by
  rw [Fin.sum_univ_four]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, map_one, one_mul]
  rfl

/-- `m = 1`: `W₈³ − 42 D`. -/
theorem extC_one : extC (R := ℤ) 1 = ![1, -42] := by
  symm
  refine extC_unique 1 _ fun i => ?_
  rw [sum_smul_genT, sum_c1, coeff_of_head head_c1 (by omega)]
  fin_cases i <;> rfl

/-- `m = 2`: `W₈⁶ − 84 W₈³ D + 246 D²`. -/
theorem extC_two : extC (R := ℤ) 2 = ![1, -84, 246] := by
  symm
  refine extC_unique 2 _ fun i => ?_
  rw [sum_smul_genT, sum_c2, coeff_of_head head_c2 (by omega)]
  fin_cases i <;> rfl

/-- `m = 3`: `W₈⁹ − 126 W₈⁶ D + 3015 W₈³ D² − 4398 D³`. -/
theorem extC_three : extC (R := ℤ) 3 = ![1, -126, 3015, -4398] := by
  symm
  refine extC_unique 3 _ fun i => ?_
  rw [sum_smul_genT, sum_c3, coeff_of_head head_c3 (by omega)]
  fin_cases i <;> rfl

/-- The full weight distribution of an extremal enumerator from its `t`-list and its degree. -/
theorem extY_coeff_of_list {m : ℕ} {L : List ℤ} (hL : head (6 * m + 1) (extT (R := ℤ) m) = L) (t : ℕ) :
    coeff t (extY (R := ℤ) m) = if 4 ∣ t then L.getD (t / 4) 0 else 0 := by
  rw [extY_coeff]
  split_ifs with h4
  · by_cases hlt : t / 4 < 6 * m + 1
    · exact coeff_of_head hL hlt
    · rw [extT_deg m _ (by omega), ← hL, head_getD, if_neg hlt]
  · rfl

theorem head_extT_one : head 7 (extT (R := ℤ) 1) = L24 := by rw [extT, extC_one, sum_smul_genT, sum_c1, head_c1]
theorem head_extT_two : head 13 (extT (R := ℤ) 2) = L48 := by rw [extT, extC_two, sum_smul_genT, sum_c2, head_c2]
theorem head_extT_three : head 19 (extT (R := ℤ) 3) = L72 := by rw [extT, extC_three, sum_smul_genT, sum_c3, head_c3]

/-- **Length 24**: the extremal enumerator is `x²⁴ + 759x¹⁶y⁸ + 2576x¹²y¹² + 759x⁸y¹⁶ + y²⁴`, Golay's
(`golay_is_extremal`), `W₈³ − 42 D`; `A₄ = 0` (no weight 4) and `A₈ = 759 > 0`. -/
theorem extremal24 :
    extC (R := ℤ) 1 = ![1, -42] ∧
    (∀ t, coeff t (extY (R := ℤ) 1) = if 4 ∣ t then L24.getD (t / 4) 0 else 0) ∧
    coeff 8 (extY (R := ℤ) 1) = 759 ∧ coeff 12 (extY (R := ℤ) 1) = 2576 ∧ L24.sum = 2 ^ 12 :=
  ⟨extC_one, extY_coeff_of_list head_extT_one, by rw [extY_coeff_of_list head_extT_one]; rfl,
    by rw [extY_coeff_of_list head_extT_one]; rfl, by decide⟩

/-- **Length 48**: the extremal enumerator is `W₈⁶ − 84 W₈³ D + 246 D²`, with `A₄ = A₈ = 0`, `A₁₂ = 17296`,
`A₁₆ = 535095`, `A₂₀ = 3995376`, `A₂₄ = 7681680` (symmetric about 24), and `2²⁴` words in all. -/
theorem extremal48 :
    extC (R := ℤ) 2 = ![1, -84, 246] ∧
    (∀ t, coeff t (extY (R := ℤ) 2) = if 4 ∣ t then L48.getD (t / 4) 0 else 0) ∧
    (∀ t, 0 < t → t < 12 → coeff t (extY (R := ℤ) 2) = 0) ∧
    coeff 12 (extY (R := ℤ) 2) = 17296 ∧ coeff 16 (extY (R := ℤ) 2) = 535095 ∧
    coeff 20 (extY (R := ℤ) 2) = 3995376 ∧ coeff 24 (extY (R := ℤ) 2) = 7681680 ∧ L48.sum = 2 ^ 24 := by
  have h := extY_coeff_of_list head_extT_two
  refine ⟨extC_two, h, fun t h0 h12 => ?_, by rw [h]; rfl, by rw [h]; rfl, by rw [h]; rfl, by rw [h]; rfl, by decide⟩
  rw [h]
  split_ifs with h4
  · obtain ⟨i, rfl⟩ := h4
    rw [Nat.mul_div_cancel_left _ (by norm_num)]
    have hi : i < 3 := by omega
    interval_cases i <;> first | rfl | omega
  · rfl

/-- **Length 72**: the extremal enumerator is `W₈⁹ − 126 W₈⁶ D + 3015 W₈³ D² − 4398 D³`, with `A₄ = A₈ = A₁₂ = 0`
and `A₁₆ = 249849 > 0`, `2³⁶` words in all. (Whether a code with this enumerator exists is open.) -/
theorem extremal72 :
    extC (R := ℤ) 3 = ![1, -126, 3015, -4398] ∧
    (∀ t, coeff t (extY (R := ℤ) 3) = if 4 ∣ t then L72.getD (t / 4) 0 else 0) ∧
    (∀ t, 0 < t → t < 16 → coeff t (extY (R := ℤ) 3) = 0) ∧
    coeff 16 (extY (R := ℤ) 3) = 249849 ∧ 0 < coeff 16 (extY (R := ℤ) 3) ∧ L72.sum = 2 ^ 36 := by
  have h := extY_coeff_of_list head_extT_three
  have h16 : coeff 16 (extY (R := ℤ) 3) = 249849 := by rw [h]; rfl
  refine ⟨extC_three, h, fun t h0 ht => ?_, h16, by rw [h16]; norm_num, by decide⟩
  rw [h]
  split_ifs with h4
  · obtain ⟨i, rfl⟩ := h4
    rw [Nat.mul_div_cancel_left _ (by norm_num)]
    have hi : i < 4 := by omega
    interval_cases i <;> first | rfl | omega
  · rfl

end CodeNumbers

/-! ## 7. Lattices: the same step for level-one modular forms -/

section Lattice

open ModularForm UpperHalfPlane EisensteinSeries
open scoped MatrixGroups

/-- Mathlib's `Δ` as a modular form of weight 12. -/
noncomputable def DeltaMF : ModularForm 𝒮ℒ 12 := ModularFormClass.modularForm CuspForm.discriminant

/-- The weights add up: `4 · 3(m − j) + 12 j = 12m`. -/
theorem latWeight (m : ℕ) (j : Fin (m + 1)) :
    ((3 * (m - j) : ℕ) : ℤ) * 4 + ((j : ℕ) : ℤ) * 12 = ((12 * m : ℕ) : ℤ) := by
  have := j.isLt
  omega

/-- The `m + 1` generators of weight `12m`: `E₄^{3(m−j)} Δ^j`, `j = 0, …, m` (Mathlib's `E₄`, `Δ`). -/
noncomputable def latGen (m : ℕ) (j : Fin (m + 1)) : ModularForm 𝒮ℒ ((12 * m : ℕ) : ℤ) :=
  ModularForm.mcast (latWeight m j) ((E₄.pow (3 * (m - j))).mul (DeltaMF.pow j))

/-- The `q`-expansion of a generator is the product of Mathlib's `q`-expansions. -/
theorem qExp_latGen (m : ℕ) (j : Fin (m + 1)) :
    qExpansion 1 (latGen m j) =
      (qExpansion 1 E₄) ^ (3 * (m - j)) * (qExpansion 1 CuspForm.discriminant) ^ (j : ℕ) := by
  rw [latGen, ModularForm.qExpansion_mcast, ModularForm.qExpansion_mul one_pos one_mem_strictPeriods_SL,
    ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL,
    ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL]
  rfl

theorem E4_const : constantCoeff (qExpansion 1 E₄) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply]
  exact E_qExpansion_coeff_zero (by norm_num) ⟨2, rfl⟩

/-- `Δ = q + O(q²)`: its `q`-expansion is `X·B` with `B(0) = 1`. -/
theorem qExp_Delta_eq : ∃ B : PowerSeries ℂ, qExpansion 1 CuspForm.discriminant = X * B ∧ constantCoeff B = 1 := by
  have h0 : constantCoeff (qExpansion 1 CuspForm.discriminant) = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply]
    exact CuspFormClass.qExpansion_coeff_zero CuspForm.discriminant one_pos one_mem_strictPeriods_SL
  obtain ⟨B, hB⟩ := X_dvd_iff.2 h0
  refine ⟨B, hB, ?_⟩
  have h1 : coeff 1 (qExpansion 1 CuspForm.discriminant) = 1 := discriminant_qExpansion_coeff_one
  rw [hB, coeff_succ_X_mul, coeff_zero_eq_constantCoeff_apply] at h1
  exact h1

/-- **Triangularity of the lattice generators**: `E₄^{3(m−j)} Δ^j = q^j + O(q^{j+1})`. -/
theorem latGen_coeff_lt (m : ℕ) (j : Fin (m + 1)) (i : ℕ) (hi : i < j) :
    coeff i (qExpansion 1 (latGen m j)) = 0 := by
  obtain ⟨B, hB, hB1⟩ := qExp_Delta_eq
  rw [qExp_latGen, hB, coeff_lead _ _ E4_const hB1, if_pos hi]

theorem latGen_coeff_self (m : ℕ) (j : Fin (m + 1)) : coeff (j : ℕ) (qExpansion 1 (latGen m j)) = 1 := by
  obtain ⟨B, hB, hB1⟩ := qExp_Delta_eq
  rw [qExp_latGen, hB, coeff_lead _ _ E4_const hB1, if_neg (lt_irrefl _), if_pos rfl]

/-- The functional `f ↦ aₙ(f)`, the `n`-th `q`-coefficient, on modular forms of weight `k`. -/
noncomputable def qCoeff (k : ℤ) (n : ℕ) : ModularForm 𝒮ℒ k →ₗ[ℂ] ℂ where
  toFun f := coeff n (qExpansion 1 f)
  map_add' f g := by
    rw [FunLike.coe_add, ModularForm.qExpansion_add one_pos one_mem_strictPeriods_SL, map_add]
  map_smul' c f := by
    rw [FunLike.coe_smul, ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL, map_smul]
    rfl

theorem qCoeff_apply (k : ℤ) (n : ℕ) (f : ModularForm 𝒮ℒ k) : qCoeff k n f = coeff n (qExpansion 1 f) := rfl

/-- The functionals `a₀, …, a_m` on weight `12m`. -/
noncomputable def latCoeff (m : ℕ) (i : Fin (m + 1)) : ModularForm 𝒮ℒ ((12 * m : ℕ) : ℤ) →ₗ[ℂ] ℂ :=
  qCoeff _ i

theorem latGen_uniTri (m : ℕ) : UniTri (latCoeff m) (latGen m) :=
  ⟨fun i j hij => latGen_coeff_lt m j i hij, fun i => latGen_coeff_self m i⟩

/-- **Sturm at weight `12m`** (Mathlib's `ModularForm.sturm_bound_levelOne_nat`): a level-one form of weight `12m` whose
`q⁰, …, q^m` coefficients vanish is zero. -/
theorem eq_zero_of_coeff_le (m : ℕ) (f : ModularForm 𝒮ℒ ((12 * m : ℕ) : ℤ))
    (h : ∀ i ≤ m, coeff i (qExpansion 1 f) = 0) : f = 0 := by
  apply ModularForm.sturm_bound_levelOne_nat
  rw [Nat.mul_div_cancel_left m (by norm_num)]
  have := PowerSeries.nat_le_order (qExpansion 1 f) (m + 1) fun i hi => h i (by omega)
  exact lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_self m) this

/-- **The span of `E₄^{3(m−j)} Δ^j` is all of `M_{12m}(SL₂ℤ)`**, for every `m`: given `f`, the triangular solve matches
its first `m + 1` coefficients and Sturm kills the difference. -/
theorem latGen_span (m : ℕ) : Submodule.span ℂ (Set.range (latGen m)) = ⊤ := by
  refine Submodule.eq_top_iff'.2 fun f => ?_
  obtain ⟨c, hc, -⟩ := tri_unique (latGen_uniTri m) fun i => latCoeff m i f
  have hz : f - ∑ j, c j • latGen m j = 0 := by
    refine eq_zero_of_coeff_le m _ fun i hi => ?_
    have := hc ⟨i, by omega⟩
    rw [← qCoeff_apply, map_sub]
    exact sub_eq_zero.2 this.symm
  rw [sub_eq_zero.1 hz]
  exact (Submodule.mem_span_range_iff_exists_fun ℂ).2 ⟨c, rfl⟩

theorem latGen_linearIndependent (m : ℕ) : LinearIndependent ℂ (latGen m) :=
  tri_linearIndependent (latGen_uniTri m)

/-- `E₄^{3(m−j)} Δ^j`, `j = 0, …, m`, is a basis of `M_{12m}(SL₂ℤ)`. -/
noncomputable def latBasis (m : ℕ) : Module.Basis (Fin (m + 1)) ℂ (ModularForm 𝒮ℒ ((12 * m : ℕ) : ℤ)) :=
  Module.Basis.mk (latGen_linearIndependent m) (by rw [latGen_span])

/-- **The dimension formula at weight `12m`**, `dim M_{12m}(SL₂ℤ) = m + 1`, from the basis; it agrees with Mathlib's
`ModularForm.dimension_level_one`. -/
theorem finrank_weight_twelve_mul (m : ℕ) :
    Module.finrank ℂ (ModularForm 𝒮ℒ ((12 * m : ℕ) : ℤ)) = m + 1 ∧
    Module.rank ℂ (ModularForm 𝒮ℒ ((12 * m : ℕ) : ℤ)) = m + 1 := by
  refine ⟨by rw [Module.finrank_eq_card_basis (latBasis m), Fintype.card_fin], ?_⟩
  rw [ModularForm.dimension_level_one (12 * m) ⟨6 * m, by ring⟩, if_neg, Nat.mul_div_cancel_left m (by norm_num)]
  · push_cast
    rfl
  · intro h
    have := h.symm
    rw [Nat.ModEq] at this
    omega

/-- The coefficients of the extremal form on the generators. -/
noncomputable def latC (m : ℕ) : Fin (m + 1) → ℂ := triSol (latCoeff m) (latGen m) (e0 m)

/-- **The extremal level-one form of weight `12m`**: `∑ⱼ cⱼ E₄^{3(m−j)} Δ^j = 1 + O(q^{m+1})`. -/
noncomputable def latExt (m : ℕ) : ModularForm 𝒮ℒ ((12 * m : ℕ) : ℤ) := ∑ j, latC m j • latGen m j

theorem latExt_spec (m : ℕ) (i : ℕ) (hi : i ≤ m) :
    coeff i (qExpansion 1 (latExt m)) = if i = 0 then 1 else 0 :=
  triSol_spec (latGen_uniTri m) (e0 m) ⟨i, by omega⟩

/-- **The lattice Δ-step, for every `m`.** There is exactly one level-one modular form of weight `12m` with
`q`-expansion `1 + 0·q + ⋯ + 0·q^m + O(q^{m+1})`, among all of `M_{12m}(SL₂ℤ)`: `latExt m`. -/
theorem lat_extremal_unique (m : ℕ) :
    ∃! f : ModularForm 𝒮ℒ ((12 * m : ℕ) : ℤ), ∀ i ≤ m, coeff i (qExpansion 1 f) = if i = 0 then 1 else 0 := by
  refine ⟨latExt m, latExt_spec m, fun f hf => ?_⟩
  refine sub_eq_zero.1 (eq_zero_of_coeff_le m _ fun i hi => ?_)
  rw [← qCoeff_apply, map_sub, qCoeff_apply, qCoeff_apply, hf i hi, latExt_spec m i hi, sub_self]

/-- Any coefficient vector giving `1 + O(q^{m+1})` is `latC m`. -/
theorem latC_unique (m : ℕ) (c : Fin (m + 1) → ℂ)
    (hc : ∀ i : Fin (m + 1), latCoeff m i (∑ j, c j • latGen m j) = e0 m i) : c = latC m :=
  triSol_unique (latGen_uniTri m) (e0 m) c hc

end Lattice

/-! ## 8. The lattice rungs `m = 1, 2, 3` in numbers -/

section LatNumbers

open ModularForm UpperHalfPlane EisensteinSeries
open scoped MatrixGroups

theorem head_E4 : head 12 (qExpansion 1 E₄) = LE4.map (Int.castRingHom ℂ) := by
  calc head 12 (qExpansion 1 E₄) = (List.range 12).map (fun k => (Int.castRingHom ℂ) (LE4.getD k 0)) :=
        List.map_congr_left fun k hk => by rw [E4_coeff_LE4 k (List.mem_range.1 hk)]; rfl
    _ = ((List.range 12).map fun k => LE4.getD k 0).map (Int.castRingHom ℂ) := by rw [List.map_map]; rfl
    _ = LE4.map (Int.castRingHom ℂ) := by rw [show (List.range 12).map (fun k => LE4.getD k 0) = LE4 by decide]

theorem head_Delta : head 12 (qExpansion 1 CuspForm.discriminant) = LTau.map (Int.castRingHom ℂ) := by
  calc head 12 (qExpansion 1 CuspForm.discriminant) =
        (List.range 12).map (fun k => (Int.castRingHom ℂ) (LTau.getD k 0)) :=
        List.map_congr_left fun k hk => by
          rw [show coeff k (qExpansion 1 CuspForm.discriminant) = RH.LeechLock.tau k from rfl,
            tau_eq_LTau k (List.mem_range.1 hk)]
          rfl
    _ = ((List.range 12).map fun k => LTau.getD k 0).map (Int.castRingHom ℂ) := by rw [List.map_map]; rfl
    _ = LTau.map (Int.castRingHom ℂ) := by rw [show (List.range 12).map (fun k => LTau.getD k 0) = LTau by decide]

/-- The integer `q`-coefficients of `E₄^a Δ^j` below `q¹²`. -/
def lgen (a j : ℕ) : List ℤ := cmul 12 (cpow 12 LE4 a) (cpow 12 LTau j)

/-- **`E₄^a Δ^j` to `q¹¹`, for all `a, j`**, from Mathlib's `E₄` and `Δ`. -/
theorem coeff_E4_Delta (a j n : ℕ) (hn : n < 12) :
    coeff n ((qExpansion 1 E₄) ^ a * (qExpansion 1 CuspForm.discriminant) ^ j) = (((lgen a j).getD n 0 : ℤ) : ℂ) := by
  have h : head 12 ((qExpansion 1 E₄) ^ a * (qExpansion 1 CuspForm.discriminant) ^ j) =
      (lgen a j).map (Int.castRingHom ℂ) := by
    rw [CodeDescent.head_mul, CodeDescent.head_pow, CodeDescent.head_pow, head_E4, head_Delta, cpow_map, cpow_map,
      cmul_map]
    rfl
  rw [coeff_of_head h hn, getD_map_hom]
  rfl

theorem latGen_coeff_list (m : ℕ) (j : Fin (m + 1)) (n : ℕ) (hn : n < 12) :
    coeff n (qExpansion 1 (latGen m j)) = (((lgen (3 * (m - j)) j).getD n 0 : ℤ) : ℂ) := by
  rw [qExp_latGen, coeff_E4_Delta _ _ _ hn]

/-- The `q`-coefficients below `q¹²` of an integer combination of the generators. -/
theorem qCoeff_sum_latGen (m : ℕ) (c : Fin (m + 1) → ℤ) (n : ℕ) (hn : n < 12) :
    qCoeff _ n (∑ j, ((c j : ℤ) : ℂ) • latGen m j) = ((∑ j, c j * (lgen (3 * (m - j)) j).getD n 0 : ℤ) : ℂ) := by
  rw [map_sum]
  push_cast
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, qCoeff_apply, latGen_coeff_list m j n hn, smul_eq_mul]

/-- `Θ₂₄ = E₄³ − 720Δ`, `q`-coefficients `q⁰ … q¹¹`. -/
def LT24 : List ℤ := [1, 0, 196560, 16773120, 398034000, 4629381120, 34417656000, 187489935360, 814879774800,
  2975551488000, 9486551299680, 27052945920000]

/-- `Θ₄₈ = E₄⁶ − 1440E₄³Δ + 125280Δ²`, `q⁰ … q¹¹`. -/
def LT48 : List ℤ := [1, 0, 0, 52416000, 39007332000, 6609020221440, 437824977408000, 15173208925056000,
  327259384199748000, 4913603518247424000, 55439899840480296960, 496425571825135680000]

/-- `Θ₇₂ = E₄⁹ − 2160E₄⁶Δ + 965520E₄³Δ² − 27302400Δ³`, `q⁰ … q¹¹`. -/
def LT72 : List ℤ := [1, 0, 0, 0, 6218175600, 15281788354560, 9026867482214400, 1989179450818560000,
  213006159759990870000, 13144087517631410995200, 525100718690287495741440, 14756609779472604266496000]

theorem lat_list_one : ∀ n < 12, (∑ j : Fin 2, (![1, -720] : Fin 2 → ℤ) j * (lgen (3 * (1 - j)) j).getD n 0) =
    LT24.getD n 0 := by
  simp only [Fin.sum_univ_two]
  decide +kernel

theorem lat_list_two : ∀ n < 12,
    (∑ j : Fin 3, (![1, -1440, 125280] : Fin 3 → ℤ) j * (lgen (3 * (2 - j)) j).getD n 0) = LT48.getD n 0 := by
  simp only [Fin.sum_univ_three]
  decide +kernel

theorem lat_list_three : ∀ n < 12,
    (∑ j : Fin 4, (![1, -2160, 965520, -27302400] : Fin 4 → ℤ) j * (lgen (3 * (3 - j)) j).getD n 0) =
      LT72.getD n 0 := by
  simp only [Fin.sum_univ_four]
  decide +kernel

/-- From an integer solution and its list: `latC m` is that solution and `latExt m` has those coefficients. -/
theorem latExt_of_list (m : ℕ) (hm : m < 12) (c : Fin (m + 1) → ℤ) (L : List ℤ)
    (hL : ∀ n < 12, (∑ j, c j * (lgen (3 * (m - j)) j).getD n 0) = L.getD n 0)
    (h0 : L.getD 0 0 = 1) (hz : ∀ i, 0 < i → i ≤ m → L.getD i 0 = 0) :
    latC m = (fun j => ((c j : ℤ) : ℂ)) ∧ ∀ n < 12, coeff n (qExpansion 1 (latExt m)) = ((L.getD n 0 : ℤ) : ℂ) := by
  have hcl : ∀ n < 12, qCoeff _ n (∑ j, ((c j : ℤ) : ℂ) • latGen m j) = ((L.getD n 0 : ℤ) : ℂ) := fun n hn => by
    rw [qCoeff_sum_latGen m c n hn, hL n hn]
  have hC : latC m = (fun j => ((c j : ℤ) : ℂ)) := by
    symm
    refine latC_unique m _ fun i => ?_
    have := hcl i (by omega)
    rw [latCoeff, this, e0]
    split_ifs with hi
    · rw [hi, h0]
      simp
    · rw [hz i (by omega) (by omega)]
      simp
  refine ⟨hC, fun n hn => ?_⟩
  rw [← qCoeff_apply, latExt, hC]
  exact hcl n hn

/-- **Weight 12**: the extremal form is `E₄³ − 720Δ`, with `q`-expansion `1 + 0q + 196560q² + 16773120q³ + ⋯`. -/
theorem latExt_one :
    latC 1 = ![1, -720] ∧ ∀ n < 12, coeff n (qExpansion 1 (latExt 1)) = ((LT24.getD n 0 : ℤ) : ℂ) := by
  obtain ⟨h1, h2⟩ := latExt_of_list 1 (by norm_num) ![1, -720] LT24 lat_list_one rfl
    (fun i h0 h1 => by interval_cases i; rfl)
  refine ⟨?_, h2⟩
  rw [h1]
  ext j
  fin_cases j <;> simp

/-- **Weight 24**: the extremal form is `E₄⁶ − 1440E₄³Δ + 125280Δ²`, with `q`-expansion
`1 + 0q + 0q² + 52416000q³ + 39007332000q⁴ + ⋯`. -/
theorem latExt_two :
    latC 2 = ![1, -1440, 125280] ∧ ∀ n < 12, coeff n (qExpansion 1 (latExt 2)) = ((LT48.getD n 0 : ℤ) : ℂ) := by
  obtain ⟨h1, h2⟩ := latExt_of_list 2 (by norm_num) ![1, -1440, 125280] LT48 lat_list_two rfl
    (fun i h0 h1 => by interval_cases i <;> rfl)
  refine ⟨?_, h2⟩
  rw [h1]
  ext j
  fin_cases j <;> simp

/-- **Weight 36**: the extremal form is `E₄⁹ − 2160E₄⁶Δ + 965520E₄³Δ² − 27302400Δ³`, with `q`-expansion
`1 + 0q + 0q² + 0q³ + 6218175600q⁴ + ⋯`. -/
theorem latExt_three :
    latC 3 = ![1, -2160, 965520, -27302400] ∧
      ∀ n < 12, coeff n (qExpansion 1 (latExt 3)) = ((LT72.getD n 0 : ℤ) : ℂ) := by
  obtain ⟨h1, h2⟩ := latExt_of_list 3 (by norm_num) ![1, -2160, 965520, -27302400] LT72 lat_list_three rfl
    (fun i h0 h1 => by interval_cases i <;> rfl)
  refine ⟨?_, h2⟩
  rw [h1]
  ext j
  fin_cases j <;> simp

/-- **The kissing numbers of the extremal forms**: `q²` of weight 12 is `196560`, `q³` of weight 24 is `52416000`
(with `q⁴ = 39007332000`), `q⁴` of weight 36 is `6218175600`; all lower coefficients but `q⁰` vanish. -/
theorem extremal_kissing :
    coeff 1 (qExpansion 1 (latExt 1)) = 0 ∧ coeff 2 (qExpansion 1 (latExt 1)) = 196560 ∧
    coeff 1 (qExpansion 1 (latExt 2)) = 0 ∧ coeff 2 (qExpansion 1 (latExt 2)) = 0 ∧
    coeff 3 (qExpansion 1 (latExt 2)) = 52416000 ∧ coeff 4 (qExpansion 1 (latExt 2)) = 39007332000 ∧
    coeff 3 (qExpansion 1 (latExt 3)) = 0 ∧ coeff 4 (qExpansion 1 (latExt 3)) = 6218175600 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [latExt_one.2 1 (by norm_num)]; simp [LT24]
  · rw [latExt_one.2 2 (by norm_num)]; simp [LT24]
  · rw [latExt_two.2 1 (by norm_num)]; simp [LT48]
  · rw [latExt_two.2 2 (by norm_num)]; simp [LT48]
  · rw [latExt_two.2 3 (by norm_num)]; simp [LT48]
  · rw [latExt_two.2 4 (by norm_num)]; simp [LT48]
  · rw [latExt_three.2 3 (by norm_num)]; simp [LT72]
  · rw [latExt_three.2 4 (by norm_num)]; simp [LT72]

/-- **`m = 1` is the Leech form.** The extremal weight-12 form `E₄³ − 720Δ` is `RH.LeechLock.ThetaLeech`
`= E₁₂ − (65520/691)Δ` (by `leech_theta_unique`), whose `q²` coefficient is the Leech kissing number `196560`
(`leech_coeff_thermo47`). -/
theorem latExt_one_eq_leech :
    ModularForm.mcast (by norm_num) (latExt 1) = RH.LeechLock.ThetaLeech ∧
    qExpansion 1 RH.LeechLock.ThetaLeech =
      (qExpansion 1 E₄) ^ 3 - 720 * qExpansion 1 CuspForm.discriminant ∧
    coeff 2 (qExpansion 1 RH.LeechLock.ThetaLeech) = 196560 := by
  have hL : ModularForm.mcast (by norm_num) (latExt 1) = RH.LeechLock.ThetaLeech :=
    RH.LeechLock.leech_theta_unique _ (by rw [ModularForm.qExpansion_mcast, latExt_spec 1 0 (by norm_num)]; rfl)
      (by rw [ModularForm.qExpansion_mcast, latExt_spec 1 1 le_rfl]; rfl)
  refine ⟨hL, ?_, (RH.LeechLock.leech_coeff_thermo47).2.1⟩
  rw [← hL, ModularForm.qExpansion_mcast, latExt, latExt_one.1]
  rw [show (∑ j, (![1, -720] : Fin 2 → ℂ) j • latGen 1 j) = latGen 1 0 + (-720 : ℂ) • latGen 1 1 by
    rw [Fin.sum_univ_two]; simp]
  rw [FunLike.coe_add, ModularForm.qExpansion_add one_pos one_mem_strictPeriods_SL, FunLike.coe_smul,
    ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL, qExp_latGen, qExp_latGen]
  simp only [Fin.val_zero, Fin.val_one, Nat.sub_zero, pow_zero, mul_one, Nat.sub_self, mul_zero, pow_one]
  rw [smul_eq_C_mul, show (C (-720 : ℂ)) = -720 by rw [map_neg, map_ofNat]]
  ring

end LatNumbers

/-! ## 9. One map: the theta map carries the code span onto the lattice span, generator to generator -/

section ThetaMap

open ModularForm UpperHalfPlane EisensteinSeries
open scoped MatrixGroups

/-- Two power series agree below `N`. -/
def Agree {R : Type} [CommRing R] (N : ℕ) (F G : PowerSeries R) : Prop := ∀ k < N, coeff k F = coeff k G

theorem Agree.mul {R : Type} [CommRing R] {N : ℕ} {F F' G G' : PowerSeries R} (hF : Agree N F F')
    (hG : Agree N G G') : Agree N (F * G) (F' * G') := by
  intro k hk
  rw [coeff_mul, coeff_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
  rw [hF p.1 (by omega), hG p.2 (by omega)]

theorem Agree.pow {R : Type} [CommRing R] {N : ℕ} {F F' : PowerSeries R} (hF : Agree N F F') (n : ℕ) :
    Agree N (F ^ n) (F' ^ n) := by
  induction n with
  | zero => exact fun _ _ => rfl
  | succ n ih => rw [pow_succ, pow_succ]; exact ih.mul hF

/-- `E₄` to `q¹¹` over `ℤ` (the list `LE4`, `1, 240σ₃(n)`). -/
noncomputable def E4z : PowerSeries ℤ := mk fun n => LE4.getD n 0

/-- `Δ` to `q¹¹` over `ℤ` (the list `LTau`, `τ(n)`). -/
noncomputable def Tz : PowerSeries ℤ := mk fun n => LTau.getD n 0

/-- `W₈(θ₃(2τ), θ₂(2τ))` is `E₄(q)` with `q = s⁴`, to `s⁴⁴` (CodeDescent's `head_W8`). -/
theorem W8_agree : Agree 45 (W8 Xs Ys) (expand 4 four_ne_zero E4z) := by
  intro k hk
  rw [coeff_of_head head_W8 hk, coeff_expand, E4z, coeff_mk]
  revert k
  decide

/-- `φ₂₄(θ₃(2τ), θ₂(2τ))` is `16Δ(q)` with `q = s⁴`, to `s⁴⁴` (CodeDescent's `head_phi24`). -/
theorem phi24_agree : Agree 45 (phi24 Xs Ys) (expand 4 four_ne_zero (C 16 * Tz)) := by
  intro k hk
  rw [coeff_of_head head_phi24 hk, coeff_expand, coeff_C_mul, Tz, coeff_mk]
  revert k
  decide

theorem head_E4z_Tz (a j : ℕ) : head 12 (E4z ^ a * Tz ^ j) = lgen a j := by
  rw [CodeDescent.head_mul, CodeDescent.head_pow, CodeDescent.head_pow, E4z, Tz, CodeDescent.head_mk,
    CodeDescent.head_mk]
  rw [show (List.range 12).map (fun n => LE4.getD n 0) = LE4 by decide,
    show (List.range 12).map (fun n => LTau.getD n 0) = LTau by decide]
  rfl

/-- **The theta map on every generator, to `q¹¹`.** For all `a, j`, the code monomial `W₈^a φ₂₄^j` evaluated at
`x = θ₃(2τ)`, `y = θ₂(2τ)` (CodeDescent's `Xs`, `Ys`, series in `s = q^{1/4}`) has only powers of `q` below `s⁴⁵`, and
its `qⁿ` coefficient (`n ≤ 11`) is that of `16^j E₄^a Δ^j` (Mathlib's `E₄`, `Δ`). So `W₈ ↦ E₄`, `D ↦ 16Δ` sends the code
generator `W₈^{3(m−j)} D^j` to `16^j` times the lattice generator `E₄^{3(m−j)} Δ^j`, for every `m`. -/
theorem theta_gen (a j : ℕ) :
    (∀ n < 12, ((coeff (4 * n) (W8 Xs Ys ^ a * phi24 Xs Ys ^ j) : ℤ) : ℂ) =
      16 ^ j * coeff n ((qExpansion 1 E₄) ^ a * (qExpansion 1 CuspForm.discriminant) ^ j)) ∧
    ∀ k < 45, ¬ 4 ∣ k → coeff k (W8 Xs Ys ^ a * phi24 Xs Ys ^ j) = 0 := by
  have h1 : Agree 45 (W8 Xs Ys ^ a * phi24 Xs Ys ^ j) (expand 4 four_ne_zero (E4z ^ a * (C 16 * Tz) ^ j)) := by
    rw [map_mul, map_pow, map_pow]
    exact (W8_agree.pow a).mul (phi24_agree.pow j)
  refine ⟨fun n hn => ?_, fun k hk h4 => by rw [h1 k hk, coeff_expand_of_not_dvd _ _ _ h4]⟩
  rw [h1 (4 * n) (by omega), coeff_expand_mul, coeff_E4_Delta a j n hn, mul_pow, ← map_pow, mul_left_comm,
    coeff_C_mul, coeff_of_head (head_E4z_Tz a j) hn]
  push_cast
  ring

/-- The theta image of a code combination `∑ⱼ cⱼ W₈^{3(m−j)} φ₂₄^j` as a modular form of weight `12m`:
`∑ⱼ 16^j cⱼ E₄^{3(m−j)} Δ^j`. -/
noncomputable def thetaImage (m : ℕ) (c : Fin (m + 1) → ℤ) : ModularForm 𝒮ℒ ((12 * m : ℕ) : ℤ) :=
  ∑ j : Fin (m + 1), (((16 ^ (j : ℕ) * c j : ℤ)) : ℂ) • latGen m j

/-- **The theta map carries the code span to the lattice span**, for every `m` and every integer combination, to
`q¹¹`: the `s^{4n}` coefficient of `∑ⱼ cⱼ W₈^{3(m−j)} φ₂₄^j (θ₃(2τ), θ₂(2τ))` is the `qⁿ` coefficient of the modular
form `thetaImage m c` of weight `12m`. -/
theorem theta_span (m : ℕ) (c : Fin (m + 1) → ℤ) (n : ℕ) (hn : n < 12) :
    ((coeff (4 * n) (∑ j, C (c j) * cgen m j Xs Ys) : ℤ) : ℂ) = coeff n (qExpansion 1 (thetaImage m c)) := by
  rw [← qCoeff_apply, thetaImage, qCoeff_sum_latGen m _ n hn, map_sum]
  push_cast
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [coeff_C_mul, cgen, Int.cast_mul, (theta_gen _ _).1 n hn, coeff_E4_Delta _ _ n hn]
  ring

/-- **The `q¹` coefficient of the theta image of the extremal code of length `24m` is `48m`**, for every `m ≥ 1`:
`720m` from `E₄^{3m}` and `16 · (−42m)` from the `D` term. `48m = 2 · 24m` is the number of vectors `±2eᵢ`. -/
theorem image_q1 (m : ℕ) (hm : 1 ≤ m) :
    coeff 4 (∑ j, C (extC (R := ℤ) m j) * cgen m j Xs Ys) = 48 * m ∧
    coeff 1 (qExpansion 1 (thetaImage m (extC m))) = 48 * m := by
  have h := theta_span m (extC m) 1 (by norm_num)
  obtain ⟨c0, c1⟩ := extC_zero_one (R := ℤ) m hm
  have hq : coeff 1 (qExpansion 1 (thetaImage m (extC m))) = 48 * m := by
    rw [← qCoeff_apply, thetaImage, map_sum]
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    simp only [map_smul, qCoeff_apply, smul_eq_mul]
    have hz : ∀ j : Fin m', coeff 1 (qExpansion 1 (latGen (m' + 1) j.succ.succ)) = 0 :=
      fun j => latGen_coeff_lt _ _ _ (by simp)
    have h11 : coeff 1 (qExpansion 1 (latGen (m' + 1) (0 : Fin (m' + 1)).succ)) = 1 := latGen_coeff_self _ _
    have h01 : coeff 1 (qExpansion 1 (latGen (m' + 1) 0)) = 720 * (m' + 1) := by
      rw [qExp_latGen, Fin.val_zero, pow_zero, mul_one, Nat.sub_zero, coeff_one_pow _ E4_const,
        E₄_qExpansion_coeff_one]
      push_cast
      ring
    simp only [hz, mul_zero, Finset.sum_const_zero, add_zero, h11, h01, mul_one]
    have e1 : extC (R := ℤ) (m' + 1) (0 : Fin (m' + 1)).succ = extC (m' + 1) ⟨1, by omega⟩ := rfl
    rw [e1, c1, c0]
    simp only [Fin.val_zero, Fin.val_succ, pow_zero]
    push_cast
    ring
  refine ⟨?_, hq⟩
  rw [show 4 * 1 = 4 from rfl, hq] at h
  exact_mod_cast h

/-- **Length 24: Golay is not Leech, by `48Δ`.** The theta image of Golay's enumerator is `E₄³ − 672Δ` (CodeDescent's
`theta_map`), the Leech form is `E₄³ − 720Δ` (`latExt_one_eq_leech`); they differ by `(720 − 672)Δ = 48Δ`, coefficient
by coefficient to `q¹¹`, and the `q¹` coefficient `48` of the Golay image is the number of norm-2 vectors `±2eᵢ` of
Construction A of Golay (`golay_roots`), while Leech has none. -/
theorem golay_vs_leech :
    (720 : ℤ) - 672 = 48 ∧
    (∀ n < 12, ((coeff (4 * n) (wEnum golayGen Xs Ys) : ℤ) : ℂ) - coeff n (qExpansion 1 RH.LeechLock.ThetaLeech) =
      48 * RH.LeechLock.tau n) ∧
    coeff 4 (wEnum golayGen Xs Ys) = 48 ∧
    {y : Fin 24 → ℤ | y ∈ constrA golayGen ∧ y ⬝ᵥ y = 4}.ncard = 48 ∧
    coeff 1 (qExpansion 1 RH.LeechLock.ThetaLeech) = 0 := by
  refine ⟨by norm_num, fun n hn => ?_, theta_roots.1, golay_roots, RH.LeechLock.leech_coeff_one⟩
  rw [(theta_map).2.2.1 n hn, latExt_one_eq_leech.2.1, map_sub]
  rw [show coeff n (720 * qExpansion 1 CuspForm.discriminant) = 720 * RH.LeechLock.tau n by
    rw [← map_ofNat (C (R := ℂ)) 720, coeff_C_mul]; rfl]
  ring

/-- The theta image of the extremal code of length 48, `q⁰ … q¹¹`. -/
def LI48 : List ℤ := [1, 96, 4512, 70982784, 40171897248, 6613239347520, 437731306388352, 15173190341283072,
  327261528317231520, 4913602609488157152, 55439870415099560640, 496425611121380671872]

theorem image_list_two : ∀ n < 12,
    (∑ j : Fin 3, (16 ^ (j : ℕ) * (![1, -84, 246] : Fin 3 → ℤ) j) * (lgen (3 * (2 - j)) j).getD n 0) =
      LI48.getD n 0 := by
  simp only [Fin.sum_univ_three]
  decide +kernel

/-- **Length 48: the image of the extremal code is not the extremal lattice.** The theta image of
`W₈⁶ − 84W₈³D + 246D²` is `E₄⁶ − 1344E₄³Δ + 62976Δ² = 1 + 96q + 4512q² + 70982784q³ + ⋯`, while the extremal form is
`E₄⁶ − 1440E₄³Δ + 125280Δ² = 1 + 0q + 0q² + 52416000q³ + ⋯`; the image is the extremal form plus
`96E₄³Δ − 62304Δ²`. Read as shells of Construction A of a code with this enumerator: `96 = 2·48` (the `±2eᵢ`),
`4512 = 4·C(48, 2)` (the `±2eᵢ ± 2eⱼ`, there being no words of weight 4 or 8), `70982784 = 2¹²·17296 + 8·C(48, 3)`
(the sign lifts of the 17296 words of weight 12, of norm `12/2 = 6`, and the `±2eᵢ ± 2eⱼ ± 2e_k`). -/
theorem image48 :
    (∀ n < 12, ((coeff (4 * n) (∑ j, C (extC (R := ℤ) 2 j) * cgen 2 j Xs Ys) : ℤ) : ℂ) =
      ((LI48.getD n 0 : ℤ) : ℂ)) ∧
    (∀ n < 12, LI48.getD n 0 - LT48.getD n 0 = 96 * (lgen 3 1).getD n 0 - 62304 * (lgen 0 2).getD n 0) ∧
    (16 * (-84) : ℤ) = -1344 ∧ (256 * 246 : ℤ) = 62976 ∧ (-1344 : ℤ) - (-1440) = 96 ∧ (62976 : ℤ) - 125280 = -62304 ∧
    LI48.getD 1 0 = 2 * 48 ∧ LI48.getD 2 0 = 4 * Nat.choose 48 2 ∧
    LI48.getD 3 0 = 2 ^ 12 * 17296 + 8 * Nat.choose 48 3 ∧ coeff 12 (extY (R := ℤ) 2) = 17296 := by
  refine ⟨fun n hn => ?_, by decide +kernel, by norm_num, by norm_num, by norm_num, by norm_num, by decide,
    by decide, by decide, extremal48.2.2.2.1⟩
  rw [theta_span 2 _ n hn, ← qCoeff_apply, thetaImage, extC_two,
    qCoeff_sum_latGen 2 (fun j => 16 ^ (j : ℕ) * (![1, -84, 246] : Fin 3 → ℤ) j) n hn, image_list_two n hn]

/-- The theta image of the extremal code of length 72, `q⁰ … q¹¹`. -/
def LI72 : List ℤ := [1, 144, 10224, 477120, 16390564848, 20820602658528, 9842936509818432, 2030800119256584576,
  213909811441668017136, 13153285153174633886160, 525139645583189692420128, 14756569741446150672790848]

theorem image_list_three : ∀ n < 12,
    (∑ j : Fin 4, (16 ^ (j : ℕ) * (![1, -126, 3015, -4398] : Fin 4 → ℤ) j) * (lgen (3 * (3 - j)) j).getD n 0) =
      LI72.getD n 0 := by
  simp only [Fin.sum_univ_four]
  decide +kernel

/-- **Length 72.** The theta image of the extremal enumerator `W₈⁹ − 126W₈⁶D + 3015W₈³D² − 4398D³` is
`1 + 144q + 10224q² + 477120q³ + 16390564848q⁴ + ⋯`, against the extremal form `1 + 0q + 0q² + 0q³ + 6218175600q⁴ + ⋯`.
Read as shells: `144 = 2·72`, `10224 = 4·C(72, 2)`, `477120 = 8·C(72, 3)` (only the `±2eᵢ`; no word below weight 16),
and `16390564848 = 2¹⁶·249849 + 16·C(72, 4) + 2·72` (the sign lifts of the 249849 words of weight 16, of norm 8, the
`±2eᵢ ± 2eⱼ ± 2e_k ± 2e_l`, and the `±4eᵢ`). -/
theorem image72 :
    (∀ n < 12, ((coeff (4 * n) (∑ j, C (extC (R := ℤ) 3 j) * cgen 3 j Xs Ys) : ℤ) : ℂ) =
      ((LI72.getD n 0 : ℤ) : ℂ)) ∧
    LI72.getD 1 0 = 2 * 72 ∧ LI72.getD 2 0 = 4 * Nat.choose 72 2 ∧ LI72.getD 3 0 = 8 * Nat.choose 72 3 ∧
    LI72.getD 4 0 = 2 ^ 16 * 249849 + 16 * Nat.choose 72 4 + 2 * 72 ∧ coeff 16 (extY (R := ℤ) 3) = 249849 := by
  refine ⟨fun n hn => ?_, by decide, by decide, by decide, by decide, extremal72.2.2.2.1⟩
  rw [theta_span 3 _ n hn, ← qCoeff_apply, thetaImage, extC_three,
    qCoeff_sum_latGen 3 (fun j => 16 ^ (j : ℕ) * (![1, -126, 3015, -4398] : Fin 4 → ℤ) j) n hn,
    image_list_three n hn]

end ThetaMap

/-! ## 10. Construction A of an extremal code is not the extremal lattice -/

section Roots

open ModularForm UpperHalfPlane
open scoped MatrixGroups

/-- The `0/1` lift of a word has `y · y = wt w`: a word of weight 12 gives a vector of norm `12/2 = 6` in the form
`½ x · y`. -/
theorem lift_dot_self {n : ℕ} (w : Fin n → ZMod 2) : lift w ⬝ᵥ lift w = wt w := by
  rw [dotProduct, wt, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases zmod2_cases (w i) with h | h <;> simp only [lift, h] <;> decide

/-- **What Construction A always carries.** For every binary code of length `n`: every word `w` lifts to a vector of
`y · y = wt w` (so a weight-12 word gives norm `6` in `½ x · y`), and the `2n` vectors `±2eᵢ` have `y · y = 4` (norm 2,
roots). So for `n = 24m`, `m ≥ 1`, Construction A is never the extremal lattice, whose form has `q¹ = 0`
(`latExt_spec`); with no word of weight below 5 the roots are exactly the `2n = 48m` vectors `±2eᵢ`
(`RH.CodeDescent.roots_count`), the `q¹` coefficient `48m` of the theta image of the extremal code (`image_q1`). -/
theorem constrA_roots {k n : ℕ} (gen : Matrix (Fin k) (Fin n) (ZMod 2)) :
    (∀ w ∈ rowCode gen, lift w ∈ constrA gen ∧ lift w ⬝ᵥ lift w = wt w) ∧
    (∀ i : Fin n, (Pi.single i 2 : Fin n → ℤ) ∈ constrA gen ∧ (Pi.single i 2 : Fin n → ℤ) ⬝ᵥ Pi.single i 2 = 4 ∧
      (Pi.single i (-2) : Fin n → ℤ) ∈ constrA gen ∧
      (Pi.single i (-2) : Fin n → ℤ) ⬝ᵥ Pi.single i (-2) = 4) ∧
    ((∀ w ∈ rowCode gen, w ≠ 0 → 5 ≤ wt w) → {y : Fin n → ℤ | y ∈ constrA gen ∧ y ⬝ᵥ y = 4}.ncard = 2 * n) := by
  refine ⟨fun w hw => ⟨lift_mem hw, lift_dot_self w⟩, fun i => ⟨two_single_mem gen i, by simp [dotProduct_single],
    ?_, by simp [dotProduct_single]⟩, roots_count gen⟩
  have : (Pi.single i (-2) : Fin n → ℤ) = -Pi.single i 2 := by rw [Pi.single_neg]
  rw [this]
  exact neg_mem (two_single_mem gen i)

/-- **The step at every `m ≥ 1`, both sides.** The extremal lattice form of weight `12m` has `q¹ = 0`; the theta image
of the extremal code of length `24m` has `q¹ = 48m = 2·(24m)`, the roots `±2eᵢ` that every Construction A carries. -/
theorem image_not_extremal (m : ℕ) (hm : 1 ≤ m) :
    coeff 1 (qExpansion 1 (latExt m)) = 0 ∧ coeff 1 (qExpansion 1 (thetaImage m (extC m))) = 48 * m ∧
    thetaImage m (extC m) ≠ latExt m := by
  have h0 : coeff 1 (qExpansion 1 (latExt m)) = 0 := by rw [latExt_spec m 1 hm]; rfl
  refine ⟨h0, (image_q1 m hm).2, fun h => ?_⟩
  have := (image_q1 m hm).2
  rw [h, h0] at this
  exact (mul_ne_zero (by norm_num : (48 : ℂ) ≠ 0) (Nat.cast_ne_zero.2 (by omega))) this.symm

end Roots

/-! ## 11. The prime ladder at 24 and 48 -/

section Primes

open RH.PrimeLadder

/-- **QR(23) is the extremal code at 24.** Relabelled by `tau23`, extended QR(23) is Golay (`qr23_eq_golay`), whose
enumerator is the extremal one (`golay_is_extremal`); its 48 roots are the `q¹` coefficient `48·1` of the theta image of
the extremal enumerator (`image_q1`). -/
theorem qr23_extremal :
    (rowCode (extQRGen 23)).map (LinearMap.funLeft (ZMod 2) (ZMod 2) tau23) = rowCode golayGen ∧
    wEnum golayGen (1 : PowerSeries ℤ) X = extY 1 ∧
    {y : Fin 24 → ℤ | y ∈ constrA (extQRGen 23) ∧ y ⬝ᵥ y = 4}.ncard = 48 ∧
    coeff 4 (∑ j, C (extC (R := ℤ) 1 j) * cgen 1 j Xs Ys) = 48 * 1 :=
  ⟨qr23_eq_golay, golay_is_extremal.1, qr23_roots, (image_q1 1 le_rfl).1⟩

/-- **QR(47) is the rung at 48.** In Lean: extended QR(47) is doubly even, of dimension 24, and Construction A is even
unimodular of rank 48 (`rung48`); if it has no word of weight below 5 (the receipt has minimum weight 12 and the full
extremal distribution), its roots are exactly the 96 vectors `±2eᵢ`, the `q¹ = 48·2` of the theta image of the
extremal enumerator. -/
theorem qr47_rung :
    (∀ w ∈ rowCode (extQRGen 47), 4 ∣ wt w) ∧ 2 * Module.finrank (ZMod 2) (rowCode (extQRGen 47)) = 48 ∧
    EvenUnimodular (extQRGen 47) ∧ (constrA (extQRGen 47)).index = 2 ^ 24 ∧
    ((∀ w ∈ rowCode (extQRGen 47), w ≠ 0 → 5 ≤ wt w) →
      {y : Fin 48 → ℤ | y ∈ constrA (extQRGen 47) ∧ y ⬝ᵥ y = 4}.ncard = 96) ∧
    coeff 4 (∑ j, C (extC (R := ℤ) 2 j) * cgen 2 j Xs Ys) = 48 * 2 :=
  ⟨qr_doublyEven 47 (by norm_num), qr_finrank 47 (by norm_num), rung48.1, rung48.2,
    fun h => (roots_count (extQRGen 47) h).trans (by norm_num), (image_q1 2 (by norm_num)).1⟩

end Primes

/-! ## 12. The Δ-step as one statement -/

section Capstone

open ModularForm UpperHalfPlane
open scoped MatrixGroups

/-- **The Δ-step, for every `m`.** Every 24 coordinates the codes gain one generator `D = φ₂₄` and every weight 12 the
level-one forms gain one `Δ`; in both, the generators `W₈^{3(m−j)} D^j`, `E₄^{3(m−j)} Δ^j` are unitriangular, so:
* **codes**: exactly one enumerator of degree `24m` in the span of `W₈^{3(m−j)} D^j` has `A₀ = 1`,
  `A₁ = ⋯ = A_{4m} = 0`;
* **lattices**: exactly one level-one form of weight `12m` is `1 + O(q^{m+1})`, among all of `M_{12m}(SL₂ℤ)`, which is
  the span of the `E₄^{3(m−j)} Δ^j` and has dimension `m + 1`;
* **one map**: `W₈ ↦ E₄`, `D ↦ 16Δ` (at `x = θ₃(2τ)`, `y = θ₂(2τ)`, checked to `q¹¹`) carries every combination of the
  code generators to the same combination of the lattice generators, `16^j` on the `j`-th;
* **not the same lattice**: for `m ≥ 1` the extremal form has `q¹ = 0`, the image of the extremal code `q¹ = 48m`, the
  roots `±2eᵢ` of Construction A. -/
theorem delta_step (m : ℕ) :
    (∃! P : PowerSeries ℤ, P ∈ Submodule.span ℤ (Set.range fun j => cgen m j (1 : PowerSeries ℤ) X) ∧
      ∀ k ≤ 4 * m, coeff k P = if k = 0 then 1 else 0) ∧
    (∃! f : ModularForm 𝒮ℒ ((12 * m : ℕ) : ℤ), ∀ i ≤ m, coeff i (qExpansion 1 f) = if i = 0 then 1 else 0) ∧
    Submodule.span ℂ (Set.range (latGen m)) = ⊤ ∧
    Module.finrank ℂ (ModularForm 𝒮ℒ ((12 * m : ℕ) : ℤ)) = m + 1 ∧
    (∀ c : Fin (m + 1) → ℤ, ∀ n < 12,
      ((coeff (4 * n) (∑ j, C (c j) * cgen m j Xs Ys) : ℤ) : ℂ) = coeff n (qExpansion 1 (thetaImage m c))) ∧
    (1 ≤ m → coeff 1 (qExpansion 1 (latExt m)) = 0 ∧
      coeff 1 (qExpansion 1 (thetaImage m (extC m))) = 48 * m) :=
  ⟨code_extremal_unique_xy m, lat_extremal_unique m, latGen_span m, (finrank_weight_twelve_mul m).1,
    theta_span m, fun hm => ⟨(image_not_extremal m hm).1, (image_not_extremal m hm).2.1⟩⟩

end Capstone

end RH.DeltaStep
