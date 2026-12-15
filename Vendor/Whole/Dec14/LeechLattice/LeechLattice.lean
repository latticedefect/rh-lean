import Mathlib
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.LeechLattice.Basis
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.LeechLattice.Norm
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.Uniqueness.BS81.CodingTheory.GolayConcrete
import Vendor.Whole.Dec14.CodeLadder.CodeLadder
import Vendor.Whole.Dec14.CodeDescent.CodeDescent
import Vendor.Whole.Dec14.Rank24Ladder.Rank24Ladder
import Vendor.Whole.Nov17.LeechLock

/-!
# The Leech lattice, ported from Sphere-Packing, and tied to the tree's Golay code

Tom, 2026-12-14: "copy it from sphere packing"; "the golay code would be linked to our proof though". The Leech lattice
of the math.inc Sphere-Packing-Lean corpus (thesis copy `intake/raw/thesis_rh/lean_rh_final/SpherePacking/`) is ported
into `Vendor/Whole/Dec14/LeechLattice/SP/` (21 modules: the Leech core `Dim24/LeechLattice/{Defs,Basis,Instances,Norm}`
with its SpherePacking import closure, and BS81's `CodingTheory/GolayConcrete` with its closure), every name under
`SPPort`, every change marked `-- PORT:`. This module ties it to the tree. Notes:
`intake/raw/plans_2026-12-14/leech_lattice/NOTES.md`; receipt `compute/receipts/2026-12-14_leech_lattice/`.

`M = leechGeneratorMatrixInt` (the MOG generator), `Λ = span_ℤ(rows of M)/√8` (the port's `LeechLattice`),
`√8 Λ = leechInt ⊂ ℤ²⁴`, `σ` one permutation of the 24 coordinates, `golayLeech = golayGen ∘ σ` (the tree's Golay code
of `RH.CodeLadder`, columns moved by `σ`).

**1–2. `√8 Λ` and the bridge** (§1, §2). `x ∈ √8 Λ` iff `8 ∣ x N` with `N = 8 M⁻¹` integral (`mem_leechInt_iff`);
`v ∈ Λ` iff `v = x/√8` with `x ∈ √8 Λ` (`mem_Λ_iff`), `⟨x/√8, x'/√8⟩ = x · x'/8` (`inner_leechVec`).

**3. Even, unimodular** (§3, `leech_even_unimodular`). In the basis `M/√8` the inner product is the integral form
`G = M Mᵀ/8` (`inner_leech_coords`), even (`2 ∣ c · Gc`) with an integral inverse (`det G = ±1`); with the port's covolume
`1` (`leech_covolume`) and `‖v‖² ∈ 2ℕ` (`leech_norm_sq_eq_two_mul`).

**4. No roots** (§4). Minimum norm 4 (`leech_min_norm`, from the port's `leech_norm_lower_bound`; `leechInt_min`:
`x · x ≥ 32`), so `Λ` has no norm-2 vector (`leech_no_roots`): the `q¹` coefficient `0` of the tree's
`Θ_Λ = E₁₂ − (65520/691)Δ` counts them (`theta_coeff_one`), and the Leech row `leechClass` of `RH.Rank24Ladder.niemeier`
has that root count (`leechClass_roots`).

**5. The Golay link** (§5). `golayLeech = golayGen.submatrix id σ` (`golayLeech_eq`, `decide +kernel`), so
`rowCode golayLeech = {w ∘ σ : w ∈ rowCode golayGen}` (`mem_rowCode_golayLeech`): doubly even, minimum weight 8, weight
distribution `1, 759, 2576, 759, 1` (`golayLeech_wcount`), 4096 words. **The even part of `√8 Λ`**: for `y ∈ ℤ²⁴`,
`2y ∈ √8 Λ` iff `y ∈ constrA golayLeech` and `Σ y ≡ 0 (mod 4)` (`two_smul_mem_leechInt_iff`), from the mod-8 test and two
integer certificates `N = PA + 4K`, `P = NB + 4K'` (`P = [2 G'ᵀ | 𝟙]`, Sage). Hence the code read off the all-even
vectors, `x/2 mod 2`, is `rowCode golayLeech` (`leechCode_eq`), i.e. the tree's Golay code under `σ` (`leechCode_golay`),
and an extended binary Golay code in the ported BS81 sense (`leechCode_isGolay`: linear, `2¹²` words, minimum distance 8);
its octads form `S(5, 8, 24)` (`leech_octads_steiner`, by `RH.CodeDescent.steiner_of_minWeight`).

**6. `Λ` and `N(A₁²⁴)` are 2-neighbours** (§6, `leech_a1_neighbours`). `Λ₀ = {y ∈ constrA golayLeech : Σ y ≡ 0 (mod 4)}`
(`leechHalf`) has index 2 in Construction A of the tree's Golay code (`leechHalf_relIndex`), the Niemeier lattice
`N(A₁²⁴)` with `½ x · y` (its 48 roots: `constrA_golayLeech_roots`, row `a1Class`, `a1Class_roots`); `2Λ₀` is the even
part of `√8 Λ` (`leechInt_even_iff`), of index 2 there (`leechEven_relIndex`; `√8 Λ` is all even or all odd,
`leechInt_mod_two`); `y ↦ 2y` carries `½ y · y'` to `(2y)·(2y')/8`; `Λ₀` misses the 48 roots (`leechHalf_no_roots`).

**7. 196560** (§7). `√8 Λ` has exactly 196560 vectors with `x · x = 32` (`leechMin_ncard`): 98304 of shape
`(∓3, ±1²³)` (a coordinate and a Golay word), 1104 of shape `(±4², 0²²)`, 97152 = 759 · 128 of shape `(±2⁸, 0¹⁶)` (an
octad and an even set of signs), classified from the Golay link (`leechMin_cases`); so `Λ` has 196560 vectors of norm 4
(`leech_shell_two`), the `q²` coefficient of the tree's `Θ_Λ` (`theta_coeff_two`).

Cited, not proved: that `Θ_Λ`, the tree's `E₁₂ − (65520/691)Δ`, is the theta series of this `Λ` as a function (the
modularity of a lattice theta series is not in Mathlib; only its `q⁰, q¹, q²` coefficients are matched here, `q⁰` being
the zero vector); Conway's uniqueness of the even unimodular rank-24 lattice without roots; `|Aut Λ| = |Co₀|`;
`|M₂₄|`; the Niemeier classification behind `RH.Rank24Ladder.niemeier`; that `golayGen`'s code is "the" Golay code up to
equivalence beyond the BS81 predicate. The isometry with Sage's own Leech lattice (Conway's construction from Sage's
`GolayCode`) is in the receipt, not in Lean.
-/

set_option autoImplicit false

namespace RH.LeechLattice

open Matrix Finset RH.OpenAIERH.Tensor RH.CodeLadder

/-- The integer generator matrix of the port, `leechGeneratorMatrixInt` (`SP/Dim24/LeechLattice/Defs.lean`): its rows
are `√8` times the generators of the Leech lattice. -/
abbrev leechM : Matrix (Fin 24) (Fin 24) ℤ := SPPort.SpherePacking.Dim24.leechGeneratorMatrixInt

/-- The ported Leech lattice `Λ ⊂ ℝ²⁴`, the `ℤ`-span of the rows of `leechM` scaled by `1/√8`. -/
noncomputable abbrev Λ : Submodule ℤ (EuclideanSpace ℝ (Fin 24)) := SPPort.SpherePacking.Dim24.LeechLattice

/-! ## 1. `√8 Λ` as a lattice in `ℤ²⁴` -/

/-- `√8 Λ ⊂ ℤ²⁴`: the integer combinations `c ᵥ* M` of the rows of `M = leechM`. -/
def leechInt : AddSubgroup (Fin 24 → ℤ) := (LinearMap.range (Matrix.vecMulLinear leechM)).toAddSubgroup

theorem mem_leechInt {x : Fin 24 → ℤ} : x ∈ leechInt ↔ ∃ c, c ᵥ* leechM = x := by
  show x ∈ LinearMap.range (Matrix.vecMulLinear leechM) ↔ _
  simp [LinearMap.mem_range]

/-- `N = 8 M⁻¹`, an integer matrix (Sage, receipt `2026-12-14_leech_lattice`). -/
def leechN : Matrix (Fin 24) (Fin 24) ℤ :=
  !![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    -1, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    -1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    -1, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    -1, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    -1, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    -1, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    5, -2, -2, -2, -2, -2, -2, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    -1, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    -1, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    5, -2, -2, -2, 0, 0, 0, 0, -2, -2, -2, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    5, -2, 0, 0, -2, -2, 0, 0, -2, -2, 0, 0, -2, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    5, 0, -2, 0, -2, 0, -2, 0, -2, 0, -2, 0, -2, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    -7, 4, 4, 2, 0, 2, 2, -4, 0, 2, 2, -4, -2, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0;
    -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0;
    -1, 2, 0, 2, 0, 2, 2, -4, -2, -2, 0, 0, 0, 0, 0, 0, -2, 4, 0, 0, 0, 0, 0, 0;
    5, 0, 0, -2, -2, -2, 0, 0, -2, 0, -2, 0, 0, 0, 0, 0, -2, 0, 4, 0, 0, 0, 0, 0;
    -1, 0, 2, 2, -2, 0, -2, 0, 0, 2, 2, -4, 0, 0, 0, 0, -2, 0, 0, 4, 0, 0, 0, 0;
    7, -2, -2, -2, -2, 0, 0, 0, -2, 0, 0, 0, -2, 0, 0, 0, -2, 0, 0, 0, 4, 0, 0, 0;
    -7, 2, 2, 0, 4, 0, -2, 4, 4, 2, 0, 0, 2, -4, 0, 0, 2, -4, 0, 0, -4, 4, 0, 0;
    -13, 2, 4, 4, 6, 2, 2, 0, 4, 0, 2, 0, 2, 0, -4, 0, 2, 0, -4, 0, -4, 0, 4, 0;
    11, -4, -6, -4, 0, -2, 0, 0, 2, -2, -2, 4, 2, 0, 0, -4, 2, 0, 0, -4, 4, -4, -4, 8]

theorem leechM_mul_N : leechM * leechN = (8 : ℤ) • (1 : Matrix (Fin 24) (Fin 24) ℤ) := by decide +kernel

theorem leechN_mul_M : leechN * leechM = (8 : ℤ) • (1 : Matrix (Fin 24) (Fin 24) ℤ) := by decide +kernel

/-- **Membership in `√8 Λ` is a congruence mod 8**: `x ∈ √8 Λ` iff `8 ∣ x N` coordinatewise. -/
theorem mem_leechInt_iff (x : Fin 24 → ℤ) : x ∈ leechInt ↔ ∀ j, (8 : ℤ) ∣ (x ᵥ* leechN) j := by
  constructor
  · intro hx j
    obtain ⟨c, rfl⟩ := mem_leechInt.1 hx
    rw [vecMul_vecMul, leechM_mul_N, vecMul_smul, vecMul_one]
    exact ⟨c j, by simp⟩
  · intro h
    choose c hc using h
    refine mem_leechInt.2 ⟨c, ?_⟩
    have h1 : x ᵥ* leechN = (8 : ℤ) • c := funext fun j => by simp [hc j]
    have h2 : (x ᵥ* leechN) ᵥ* leechM = (8 : ℤ) • x := by
      rw [vecMul_vecMul, leechN_mul_M, vecMul_smul, vecMul_one]
    rw [h1, smul_vecMul] at h2
    exact smul_right_injective (Fin 24 → ℤ) (by norm_num : (8 : ℤ) ≠ 0) h2

/-! ## 2. The bridge to the real lattice `Λ` -/

/-- The point `x/√8` of `ℝ²⁴`. -/
noncomputable def leechVec (x : Fin 24 → ℤ) : EuclideanSpace ℝ (Fin 24) :=
  (Real.sqrt 8)⁻¹ • WithLp.toLp 2 (fun j => (x j : ℝ))

theorem sum_rows_eq_leechVec (c : Fin 24 → ℤ) :
    ∑ i, c i • SPPort.SpherePacking.Dim24.leechGeneratorRows i = leechVec (c ᵥ* leechM) := by
  have hz : ∑ i, c i • SPPort.SpherePacking.Dim24.leechGeneratorRows i =
      ∑ i, (c i : ℝ) • SPPort.SpherePacking.Dim24.leechGeneratorRows i := by
    simp [Int.cast_smul_eq_zsmul]
  rw [hz, SPPort.SpherePacking.Dim24.LeechNorm.sum_smul_leechGeneratorRows_eq_smul_combReal]
  unfold leechVec SPPort.SpherePacking.Dim24.LeechNorm.combReal
  congr 2

/-- **`Λ = √8 Λ / √8`**: the ported Leech lattice is exactly the set of points `x/√8`, `x ∈ √8 Λ ⊂ ℤ²⁴`. -/
theorem mem_Λ_iff (v : EuclideanSpace ℝ (Fin 24)) : v ∈ Λ ↔ ∃ x ∈ leechInt, v = leechVec x := by
  show v ∈ Submodule.span ℤ (Set.range SPPort.SpherePacking.Dim24.leechGeneratorRows) ↔ _
  rw [Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨c, rfl⟩
    exact ⟨c ᵥ* leechM, mem_leechInt.2 ⟨c, rfl⟩, sum_rows_eq_leechVec c⟩
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨c, rfl⟩ := mem_leechInt.1 hx
    exact ⟨c, sum_rows_eq_leechVec c⟩

theorem inv_sqrt8_mul_self : (Real.sqrt 8)⁻¹ * (Real.sqrt 8)⁻¹ = 1 / 8 := by
  rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
  norm_num

/-- The inner product of `Λ` is the dot product of `√8 Λ` over 8. -/
theorem inner_leechVec (x x' : Fin 24 → ℤ) :
    inner ℝ (leechVec x) (leechVec x') = ((x ⬝ᵥ x' : ℤ) : ℝ) / 8 := by
  unfold leechVec
  rw [real_inner_smul_left, real_inner_smul_right, EuclideanSpace.inner_eq_star_dotProduct, ← mul_assoc,
    inv_sqrt8_mul_self]
  simp only [star_trivial, dotProduct, Int.cast_sum, Int.cast_mul]
  rw [one_div, inv_mul_eq_div]
  congr 1
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _

theorem norm_sq_leechVec (x : Fin 24 → ℤ) : ‖leechVec x‖ ^ 2 = ((x ⬝ᵥ x : ℤ) : ℝ) / 8 := by
  rw [← real_inner_self_eq_norm_sq, inner_leechVec]

theorem leechVec_ne_zero {x : Fin 24 → ℤ} (h : x ≠ 0) : leechVec x ≠ 0 := by
  intro h0
  apply h
  funext j
  have h1 : WithLp.toLp 2 (fun j => (x j : ℝ)) = 0 := by
    have hne : (Real.sqrt 8)⁻¹ ≠ 0 := inv_ne_zero (Real.sqrt_ne_zero'.2 (by norm_num))
    exact (smul_eq_zero.1 h0).resolve_left hne
  have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 24) => v j) h1
  simpa using h2

/-! ## 3. Even and unimodular -/

/-- The Gram matrix `M Mᵀ / 8` of the rows of `M / √8`. -/
def leechGram : Matrix (Fin 24) (Fin 24) ℤ :=
  !![8, 4, 4, 4, 4, 4, 4, 2, 4, 4, 4, 2, 4, 2, 2, 2, 4, 2, 2, 2, 0, 0, 0, -3;
    4, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 2, 1, 1, 2, 1, 0, 0, -1;
    4, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 2, 1, 2, 2, 1, 1, 1, 0, 0, -1;
    4, 2, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 2, 2, 1, 2, 1, 1, 0, 0, -1;
    4, 2, 2, 2, 4, 2, 2, 2, 2, 2, 2, 1, 2, 2, 2, 2, 2, 2, 2, 2, 1, 0, 0, -1;
    4, 2, 2, 2, 2, 4, 2, 2, 2, 2, 2, 1, 2, 2, 1, 1, 2, 1, 2, 1, 0, 0, 0, -1;
    4, 2, 2, 2, 2, 2, 4, 2, 2, 2, 2, 1, 2, 1, 2, 1, 2, 1, 1, 2, 0, 0, 0, -1;
    2, 2, 2, 2, 2, 2, 2, 4, 1, 1, 1, 2, 1, 2, 2, 2, 1, 2, 2, 2, 2, 0, 0, 1;
    4, 2, 2, 2, 2, 2, 2, 1, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, -1;
    4, 2, 2, 2, 2, 2, 2, 1, 2, 4, 2, 2, 2, 2, 1, 1, 2, 2, 1, 1, 0, 1, 0, -1;
    4, 2, 2, 2, 2, 2, 2, 1, 2, 2, 4, 2, 2, 1, 2, 1, 2, 1, 2, 1, 0, 0, 1, -1;
    2, 2, 2, 2, 1, 1, 1, 2, 2, 2, 2, 4, 1, 2, 2, 2, 1, 2, 2, 2, 2, 1, 1, 1;
    4, 2, 2, 2, 2, 2, 2, 1, 2, 2, 2, 1, 4, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, -1;
    2, 2, 1, 1, 2, 2, 1, 2, 2, 2, 1, 2, 2, 4, 2, 2, 1, 2, 2, 2, 2, 2, 1, 1;
    2, 1, 2, 1, 2, 1, 2, 2, 2, 1, 2, 2, 2, 2, 4, 2, 1, 2, 2, 2, 2, 1, 2, 1;
    2, 1, 1, 2, 2, 1, 1, 2, 2, 1, 1, 2, 2, 2, 2, 4, 1, 2, 2, 2, 2, 1, 1, 1;
    4, 2, 2, 2, 2, 2, 2, 1, 2, 2, 2, 1, 2, 1, 1, 1, 4, 2, 2, 2, 1, 1, 1, -1;
    2, 1, 2, 1, 2, 1, 1, 2, 2, 2, 1, 2, 1, 2, 2, 2, 2, 4, 2, 2, 2, 2, 1, 1;
    2, 1, 1, 2, 2, 2, 1, 2, 2, 1, 2, 2, 1, 2, 2, 2, 2, 2, 4, 2, 2, 1, 2, 1;
    2, 2, 1, 1, 2, 1, 2, 2, 2, 1, 1, 2, 1, 2, 2, 2, 2, 2, 2, 4, 2, 1, 1, 1;
    0, 1, 1, 1, 1, 0, 0, 2, 1, 0, 0, 2, 1, 2, 2, 2, 1, 2, 2, 2, 4, 2, 2, 2;
    0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 1, 2, 1, 1, 1, 2, 1, 1, 2, 4, 2, 2;
    0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 1, 1, 2, 1, 1, 1, 2, 1, 2, 2, 4, 2;
    -3, -1, -1, -1, -1, -1, -1, 1, -1, -1, -1, 1, -1, 1, 1, 1, -1, 1, 1, 1, 2, 2, 2, 4]

/-- Its inverse, integral (Sage). -/
def leechGramInv : Matrix (Fin 24) (Fin 24) ℤ :=
  !![72, -20, -26, -20, -20, -12, -6, 3, -14, -9, -12, 12, -5, 6, 9, -9, -5, 3, 9, -6, 19, -9, -12, 11;
    -20, 8, 8, 6, 4, 4, 2, -3, 2, 3, 3, -5, 0, -2, -1, 4, 0, 0, -1, 2, -5, 3, 3, -4;
    -26, 8, 12, 8, 5, 4, 2, -2, 3, 4, 5, -7, 0, -1, -3, 5, 0, -1, -2, 4, -7, 4, 5, -6;
    -20, 6, 8, 8, 4, 4, 2, -3, 2, 2, 4, -5, 0, 0, -2, 3, 0, 1, -3, 3, -5, 2, 4, -4;
    -20, 4, 5, 4, 10, 3, 2, 1, 7, 1, 2, 1, 4, -3, -4, 0, 4, -2, -4, -1, -6, 2, 3, 0;
    -12, 4, 4, 4, 3, 4, 2, -3, 1, 1, 2, -2, 0, -1, -1, 2, 0, 1, -2, 1, -2, 1, 2, -2;
    -6, 2, 2, 2, 2, 2, 4, -4, 0, -1, 1, 0, 0, 1, -2, 1, 0, 2, -1, -1, 0, -1, 1, 0;
    3, -3, -2, -3, 1, -3, -4, 8, 3, 1, -1, 2, 2, -2, 0, -2, 2, -4, 0, 0, -2, 2, 0, 0;
    -14, 2, 3, 2, 7, 1, 0, 3, 8, 2, 2, 0, 4, -3, -3, -1, 4, -3, -3, -1, -4, 1, 1, 2;
    -9, 3, 4, 2, 1, 1, -1, 1, 2, 4, 2, -4, 0, -2, 0, 2, 0, -2, 0, 2, -2, 2, 1, -2;
    -12, 3, 5, 4, 2, 2, 1, -1, 2, 2, 4, -4, 0, 0, -2, 2, 0, 0, -2, 2, -2, 1, 2, -2;
    12, -5, -7, -5, 1, -2, 0, 2, 0, -4, -4, 8, 2, 0, 0, -4, 2, 0, 0, -4, 2, -2, -2, 4;
    -5, 0, 0, 0, 4, 0, 0, 2, 4, 0, 0, 2, 4, -2, -2, -2, 2, -1, -1, -1, -2, 0, 0, 2;
    6, -2, -1, 0, -3, -1, 1, -2, -3, -2, 0, 0, -2, 4, 0, 0, -1, 2, 0, 0, 2, -2, 0, 0;
    9, -1, -3, -2, -4, -1, -2, 0, -3, 0, -2, 0, -2, 0, 4, 0, -1, 0, 2, 0, 2, 0, -2, 0;
    -9, 4, 5, 3, 0, 2, 1, -2, -1, 2, 2, -4, -2, 0, 0, 4, -1, 0, 0, 2, -2, 2, 2, -4;
    -5, 0, 0, 0, 4, 0, 0, 2, 4, 0, 0, 2, 2, -1, -1, -1, 4, -2, -2, -2, -2, 0, 0, 2;
    3, 0, -1, 1, -2, 1, 2, -4, -3, -2, 0, 0, -1, 2, 0, 0, -2, 4, 0, 0, 2, -2, 0, 0;
    9, -1, -2, -3, -4, -2, -1, 0, -3, 0, -2, 0, -1, 0, 2, 0, -2, 0, 4, 0, 2, 0, -2, 0;
    -6, 2, 4, 3, -1, 1, -1, 0, -1, 2, 2, -4, -1, 0, 0, 2, -2, 0, 0, 4, -2, 2, 2, -4;
    19, -5, -7, -5, -6, -2, 0, -2, -4, -2, -2, 2, -2, 2, 2, -2, -2, 2, 2, -2, 8, -4, -4, 4;
    -9, 3, 4, 2, 2, 1, -1, 2, 1, 2, 1, -2, 0, -2, 0, 2, 0, -2, 0, 2, -4, 4, 2, -4;
    -12, 3, 5, 4, 3, 2, 1, 0, 1, 1, 2, -2, 0, 0, -2, 2, 0, 0, -2, 2, -4, 2, 4, -4;
    11, -4, -6, -4, 0, -2, 0, 0, 2, -2, -2, 4, 2, 0, 0, -4, 2, 0, 0, -4, 4, -4, -4, 8]

/-- The upper half of the Gram matrix, with the diagonal halved. -/
def leechGramU : Matrix (Fin 24) (Fin 24) ℤ :=
  !![4, 4, 4, 4, 4, 4, 4, 2, 4, 4, 4, 2, 4, 2, 2, 2, 4, 2, 2, 2, 0, 0, 0, -3;
    0, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 2, 1, 1, 2, 1, 0, 0, -1;
    0, 0, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 2, 1, 2, 2, 1, 1, 1, 0, 0, -1;
    0, 0, 0, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 2, 2, 1, 2, 1, 1, 0, 0, -1;
    0, 0, 0, 0, 2, 2, 2, 2, 2, 2, 2, 1, 2, 2, 2, 2, 2, 2, 2, 2, 1, 0, 0, -1;
    0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 2, 1, 2, 2, 1, 1, 2, 1, 2, 1, 0, 0, 0, -1;
    0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 1, 2, 1, 2, 1, 2, 1, 1, 2, 0, 0, 0, -1;
    0, 0, 0, 0, 0, 0, 0, 2, 1, 1, 1, 2, 1, 2, 2, 2, 1, 2, 2, 2, 2, 0, 0, 1;
    0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, -1;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 1, 1, 2, 2, 1, 1, 0, 1, 0, -1;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 1, 2, 1, 2, 1, 2, 1, 0, 0, 1, -1;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 1, 2, 2, 2, 1, 2, 2, 2, 2, 1, 1, 1;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, -1;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 1, 2, 2, 2, 2, 2, 1, 1;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 1, 2, 2, 2, 2, 1, 2, 1;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 1, 2, 2, 2, 2, 1, 1, 1;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 1, 1, 1, -1;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 1, 1;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 1, 2, 1;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 1, 1, 1;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2]

theorem leech_gram : leechM * leechMᵀ = (8 : ℤ) • leechGram := by decide +kernel
theorem leech_gram_inv : leechGramInv * leechGram = 1 := by decide +kernel
theorem leech_gram_U : leechGram = leechGramU + leechGramUᵀ := by decide +kernel

/-- In the coordinates `c` of `x = c ᵥ* M`, the inner product of `Λ` is `c · (G c')`. -/
theorem inner_leech_coords (c c' : Fin 24 → ℤ) :
    inner ℝ (leechVec (c ᵥ* leechM)) (leechVec (c' ᵥ* leechM)) = ((c ⬝ᵥ (leechGram *ᵥ c') : ℤ) : ℝ) := by
  rw [inner_leechVec]
  have h : (c ᵥ* leechM) ⬝ᵥ (c' ᵥ* leechM) = 8 * (c ⬝ᵥ (leechGram *ᵥ c')) := by
    rw [← dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, leech_gram, smul_mulVec, dotProduct_smul,
      smul_eq_mul]
  rw [h]
  push_cast
  ring

/-- **`Λ` is even and unimodular.** In the basis `M / √8` the inner product is the integral form `G`
(`inner_leech_coords`), which is even (`2 ∣ c · G c`) and of determinant `±1` (an integral inverse); the port proves the
same in its own terms: covolume `1` (`leech_covolume`) and `‖v‖² ∈ 2ℕ` (`leech_norm_sq_eq_two_mul`). -/
theorem leech_even_unimodular :
    (∀ c c' : Fin 24 → ℤ,
      inner ℝ (leechVec (c ᵥ* leechM)) (leechVec (c' ᵥ* leechM)) = ((c ⬝ᵥ (leechGram *ᵥ c') : ℤ) : ℝ)) ∧
    (∀ c : Fin 24 → ℤ, (2 : ℤ) ∣ c ⬝ᵥ (leechGram *ᵥ c)) ∧ IsUnit leechGram.det ∧
    ZLattice.covolume Λ MeasureTheory.volume = 1 ∧ (∀ v ∈ Λ, ∃ n : ℕ, ‖v‖ ^ 2 = 2 * n) :=
  ⟨inner_leech_coords, gram_even leechGram leechGramU leech_gram_U,
    det_isUnit leechGram leechGramInv leech_gram_inv, SPPort.SpherePacking.Dim24.leech_covolume,
    SPPort.SpherePacking.Dim24.leech_norm_sq_eq_two_mul⟩

/-! ## 4. No roots: minimum norm 4 -/

/-- **Minimum norm 4** (the port's `leech_norm_lower_bound`, `2 ≤ ‖v‖`): no vector of norm 2. -/
theorem leech_min_norm (v : EuclideanSpace ℝ (Fin 24)) (hv : v ∈ Λ) (h0 : v ≠ 0) : 4 ≤ ‖v‖ ^ 2 := by
  have h := SPPort.SpherePacking.Dim24.leech_norm_lower_bound v hv h0
  nlinarith [norm_nonneg v]

/-- In `√8 Λ`: every nonzero vector has `x · x ≥ 32`. -/
theorem leechInt_min (x : Fin 24 → ℤ) (hx : x ∈ leechInt) (h0 : x ≠ 0) : 32 ≤ x ⬝ᵥ x := by
  have h := leech_min_norm (leechVec x) ((mem_Λ_iff _).2 ⟨x, hx, rfl⟩) (leechVec_ne_zero h0)
  rw [norm_sq_leechVec] at h
  have h' : (32 : ℝ) ≤ ((x ⬝ᵥ x : ℤ) : ℝ) := by linarith
  exact_mod_cast h'

/-- **`Λ` has no roots.** -/
theorem leech_no_roots : {v : EuclideanSpace ℝ (Fin 24) | v ∈ Λ ∧ ‖v‖ ^ 2 = 2} = ∅ := by
  ext v
  simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
  intro hv h2
  by_cases h0 : v = 0
  · subst h0
    simp at h2
  · have := leech_min_norm v hv h0
    linarith

/-- **The theta series at `q¹`**: the number of norm-2 vectors of the ported `Λ` (none) is the `q¹` coefficient of the
tree's `Θ_Λ = E₁₂ − (65520/691)Δ` (`RH.LeechLock.leech_coeff_one`). -/
theorem theta_coeff_one :
    (UpperHalfPlane.qExpansion 1 RH.LeechLock.ThetaLeech).coeff 1 =
      (({v : EuclideanSpace ℝ (Fin 24) | v ∈ Λ ∧ ‖v‖ ^ 2 = 2}.ncard : ℕ) : ℂ) := by
  rw [leech_no_roots, Set.ncard_empty, RH.LeechLock.leech_coeff_one]
  simp

/-- **The Leech row of the Niemeier table**: `RH.Rank24Ladder.leechClass` (no roots, `Aut = Co₀`) is in the list of 24
classes, and its root count is the number of norm-2 vectors of the ported `Λ`. -/
theorem leechClass_roots :
    RH.Rank24Ladder.leechClass ∈ RH.Rank24Ladder.niemeier ∧
      RH.Rank24Ladder.leechClass.rootCount = {v : EuclideanSpace ℝ (Fin 24) | v ∈ Λ ∧ ‖v‖ ^ 2 = 2}.ncard := by
  refine ⟨by simp [RH.Rank24Ladder.niemeier], ?_⟩
  rw [leech_no_roots, Set.ncard_empty]
  rfl

/-! ## 5. The Golay link: the code of `√8 Λ` is the tree's Golay code under one permutation -/

/-- The coordinate permutation `σ` (Sage, code isomorphism): `golayLeech i j = golayGen i (σ j)`. -/
def golaySigmaFun : Fin 24 → Fin 24 := ![0, 1, 2, 3, 4, 7, 12, 10, 5, 23, 17, 14, 8, 15, 16, 19, 11, 6, 9, 22, 13, 18, 20, 21]

/-- `σ⁻¹`. -/
def golaySigmaInvFun : Fin 24 → Fin 24 := ![0, 1, 2, 3, 4, 8, 17, 5, 12, 18, 7, 16, 6, 20, 11, 13, 14, 10, 21, 15, 22, 23, 19, 9]

/-- `σ` as a permutation of `Fin 24`. -/
def golaySigma : Equiv.Perm (Fin 24) where
  toFun := golaySigmaFun
  invFun := golaySigmaInvFun
  left_inv := fun x => by revert x; decide
  right_inv := fun x => by revert x; decide

/-- The tree's Golay generators with the columns moved by `σ`: twelve rows spanning the code of `√8 Λ`. -/
def golayLeech : Matrix (Fin 12) (Fin 24) (ZMod 2) :=
  !![1, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 1, 0, 0, 1, 0, 0, 0, 0, 1, 0, 1, 0, 0;
    0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 1, 1, 1, 0, 0, 0, 1, 1, 0, 0, 0;
    0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 1, 1, 1, 0;
    0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 1, 1, 1, 0, 1;
    0, 0, 0, 0, 1, 0, 1, 0, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0, 0, 0, 1, 0, 1, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1;
    0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 1, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1, 1, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 1, 1, 1, 1;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 1;
    0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 0, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 1, 1;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 1, 0, 0, 1, 1, 0, 0, 1]

/-- **The permutation, checked**: `golayLeech` is `golayGen` with its columns permuted by `σ`. -/
theorem golayLeech_eq : golayLeech = golayGen.submatrix id golaySigma := by decide +kernel

/-- A right inverse of `golayLeech`: `golayR` with its rows permuted by `σ`. -/
def golayLeechR : Matrix (Fin 24) (Fin 12) (ZMod 2) := golayR.submatrix golaySigma id

theorem golayLeech_orth : golayLeech * golayLeechᵀ = 0 := by decide +kernel
theorem golayLeech_R : golayLeech * golayLeechR = 1 := by decide +kernel
theorem golayLeech_rows : ∀ i, 4 ∣ wt (golayLeech i) := by decide +kernel

theorem vecMul_golayLeech (v : Fin 12 → ZMod 2) : v ᵥ* golayLeech = (v ᵥ* golayGen) ∘ golaySigma := by
  rw [golayLeech_eq]
  funext j
  simp [vecMul, dotProduct, submatrix]

/-- The weight is invariant under a permutation of the coordinates. -/
theorem wt_comp_perm {n : ℕ} (w : Fin n → ZMod 2) (e : Equiv.Perm (Fin n)) : wt (w ∘ e) = wt w := by
  rw [wt_eq_sum_val, wt_eq_sum_val]
  exact Equiv.sum_comp e (fun i => (w i).val)

/-- **`rowCode golayLeech` is the tree's Golay code moved by `σ`.** -/
theorem mem_rowCode_golayLeech {w : Fin 24 → ZMod 2} :
    w ∈ rowCode golayLeech ↔ w ∘ golaySigma.symm ∈ rowCode golayGen := by
  constructor
  · rintro ⟨v, rfl⟩
    refine ⟨v, ?_⟩
    funext j
    simp [vecMul_golayLeech]
  · rintro ⟨v, hv⟩
    refine ⟨v, ?_⟩
    rw [Matrix.vecMulLinear_apply] at hv ⊢
    rw [vecMul_golayLeech, hv]
    funext j
    simp

theorem golayLeech_doublyEven : ∀ w ∈ rowCode golayLeech, 4 ∣ wt w :=
  fun _ hw => doublyEven_of_rows golayLeech golayLeech_orth golayLeech_rows hw

theorem golayLeech_minWeight : ∀ w ∈ rowCode golayLeech, w ≠ 0 → 8 ≤ wt w := by
  intro w hw h0
  have h := golay_minWeight _ (mem_rowCode_golayLeech.1 hw) (by
    intro h1
    apply h0
    funext j
    have := congrFun h1 (golaySigma j)
    simpa using this)
  rwa [wt_comp_perm] at h

/-- The weight distribution of `rowCode golayLeech` is Golay's: `1, 759, 2576, 759, 1` at `0, 8, 12, 16, 24`. -/
theorem golayLeech_wcount (t : ℕ) : wcount golayLeech t = golayA t := by
  rw [← golay_wcount t]
  simp only [wcount, vecMul_golayLeech, wt_comp_perm]

/-- The integer form of the Construction-A test: `P = [2 G'ᵀ | 𝟙]`, `G' = golayLeech` lifted to `0, 1`. -/
def leechP : Matrix (Fin 24) (Fin 13) ℤ :=
  Matrix.of fun i j => if h : (j : ℕ) < 12 then 2 * ((golayLeech ⟨j, h⟩ i).val : ℤ) else 1

/-- Certificates (Sage): `N = P A + 4K` and `P = N B + 4K'`, so `N` and `P` have the same column span mod 4. -/
def certA : Matrix (Fin 13) (Fin 24) ℤ :=
  !![3, 3, 2, 0, 0, 0, 0, 0, 2, 0, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 3, 1, 2, 2, 2, 0, 0, 2, 2, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    2, 3, 2, 3, 2, 2, 2, 0, 0, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 1, 0, 2, 3, 2, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0;
    2, 3, 2, 0, 2, 2, 2, 0, 1, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    2, 0, 0, 1, 0, 1, 1, 0, 3, 1, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0;
    2, 1, 0, 0, 0, 1, 0, 0, 2, 2, 0, 0, 2, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0;
    0, 3, 0, 2, 0, 0, 2, 0, 2, 0, 0, 0, 1, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0;
    1, 1, 0, 1, 1, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0;
    3, 2, 1, 1, 1, 1, 1, 0, 0, 0, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    2, 3, 0, 0, 2, 0, 2, 0, 2, 2, 2, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0;
    3, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

def certK : Matrix (Fin 24) (Fin 24) ℤ :=
  !![-2, -2, -1, 0, 0, 0, 0, 0, -1, 0, -1, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    -1, -2, 0, -1, -1, -1, 0, 0, -1, -1, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    -2, -2, -1, -1, -1, -1, -1, 0, 0, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    -1, -1, 0, -1, -1, -1, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0;
    -2, -1, 0, 0, 0, 0, 0, 0, -1, -1, 0, 0, -1, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0;
    -6, -7, -3, -4, -4, -4, -1, 0, -3, -4, -3, 0, -4, 0, 0, 0, -2, 0, 0, 0, 0, 0, 0, 0;
    -1, -2, -1, -1, -1, -1, -1, 1, 0, 0, -1, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    -2, -2, -1, 0, -1, -1, -1, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    -7, -8, -3, -3, -5, -4, -3, 0, -5, -4, -3, 0, -3, 0, 0, 0, -3, 0, 0, 0, 0, 0, 0, 0;
    -7, -8, -3, -3, -5, -4, -3, 0, -4, -5, -3, 0, -2, 0, 0, 0, -4, 0, 0, 0, 0, 0, 0, 0;
    -6, -6, -3, -2, -2, -3, -2, 0, -5, -3, -3, 1, -3, 0, 0, 0, -4, 0, 0, 0, 0, 0, 0, 0;
    -1, -2, 0, -1, 0, 0, -1, 0, -1, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0;
    -4, -7, -1, -3, -3, -3, -3, 0, -6, -4, -2, 0, -4, 1, 0, 0, -4, 0, 0, 0, 0, 0, 0, 0;
    -4, -7, -2, -3, -4, -2, -3, 0, -4, -2, -4, 0, -3, 0, 1, 0, -4, 0, 0, 0, 0, 0, 0, 0;
    -6, -4, 0, -4, -3, -3, -2, -1, -4, -3, -1, -1, -2, 0, 0, 1, -6, 0, 0, 0, 0, 0, 0, 0;
    -2, -2, 0, 0, -1, 0, -1, 0, -1, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    -2, 0, 0, 0, 0, 0, 0, -1, -2, -1, 0, 0, 0, 0, 0, 0, -2, 1, 0, 0, 0, 0, 0, 0;
    0, -1, 0, -1, -1, -1, 0, 0, -1, 0, -1, 0, 0, 0, 0, 0, -2, 0, 1, 0, 0, 0, 0, 0;
    -6, -7, -2, -3, -4, -3, -3, 0, -5, -3, -3, -1, -2, 0, 0, 0, -4, 0, 0, 1, 0, 0, 0, 0;
    -2, -9, -3, -5, -6, -4, -4, 0, -4, -5, -2, 0, -2, 0, 0, 0, -3, 0, 0, 0, 1, 0, 0, 0;
    -8, -8, -3, -4, -2, -4, -4, 1, -5, -4, -2, 0, -3, -1, 0, 0, -3, -1, 0, 0, -1, 1, 0, 0;
    -8, -7, -1, -3, -3, -4, -2, 0, -3, -4, -1, 0, -3, 0, -1, 0, -4, 0, -1, 0, -1, 0, 1, 0;
    -4, -9, -4, -5, -4, -4, -5, 0, -4, -4, -4, 1, -1, 0, 0, -1, -4, 0, 0, -1, 1, -1, -1, 2]

def certB : Matrix (Fin 24) (Fin 13) ℤ :=
  !![2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1;
    1, 1, 0, 2, 0, 2, 0, 0, 2, 2, 0, 0, 1;
    1, 2, 3, 0, 2, 0, 0, 2, 0, 2, 2, 2, 1;
    1, 0, 2, 1, 2, 0, 2, 0, 0, 2, 0, 2, 1;
    3, 2, 0, 2, 3, 2, 0, 0, 0, 0, 0, 2, 3;
    3, 2, 0, 2, 0, 0, 0, 3, 0, 2, 2, 2, 1;
    2, 3, 3, 3, 3, 2, 0, 3, 2, 0, 3, 2, 3;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    1, 2, 0, 0, 0, 3, 2, 0, 2, 2, 0, 2, 3;
    2, 2, 3, 0, 1, 3, 1, 0, 2, 2, 3, 1, 3;
    2, 0, 2, 3, 1, 1, 2, 3, 0, 3, 2, 1, 1;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    1, 0, 0, 0, 2, 2, 2, 0, 3, 0, 2, 2, 1;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    1, 2, 0, 2, 0, 2, 0, 0, 0, 0, 2, 1, 3;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

def certK' : Matrix (Fin 24) (Fin 13) ℤ :=
  !![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, -1, 0, -1, 0, 0, -1, -1, 0, 0, 0;
    0, -1, -1, 0, -1, 0, 0, -1, 0, -1, -1, -1, 0;
    0, 0, -1, 0, -1, 0, -1, 0, 0, -1, 0, -1, 0;
    -1, -1, 0, -1, -1, -1, 0, 0, 0, 0, 0, -1, -1;
    -1, -1, 0, -1, 0, 0, 0, -1, 0, -1, -1, -1, 0;
    0, -1, -1, -1, -1, -1, 0, -1, -1, 0, -1, -1, -1;
    3, 5, 4, 5, 5, 3, 1, 4, 2, 4, 4, 5, 4;
    0, -1, 0, 0, 0, -1, -1, 0, -1, -1, 0, -1, -1;
    0, -1, -1, 0, 0, -1, 0, 0, -1, -1, -1, 0, -1;
    0, 0, -1, -1, 0, 0, -1, -1, 0, -1, -1, 0, 0;
    2, 4, 5, 3, 3, 5, 4, 3, 3, 7, 4, 4, 4;
    0, 0, 0, 0, -1, -1, -1, 0, -1, 0, -1, -1, 0;
    3, 5, 2, 3, 3, 6, 3, 2, 5, 4, 4, 5, 5;
    3, 5, 4, 4, 6, 5, 3, 4, 4, 4, 5, 6, 5;
    -3, -6, -8, -6, -4, -4, -1, -6, -2, -8, -6, -5, -4;
    0, -1, 0, -1, 0, -1, 0, 0, 0, 0, -1, 0, -1;
    -1, 0, -1, -3, -2, 2, 1, -3, 0, -1, 0, -1, 2;
    3, 4, 2, 5, 3, 4, 3, 3, 1, 5, 3, 5, 5;
    1, 2, -3, 2, 0, 1, -2, -1, 0, -4, -1, 0, 2;
    1, 5, 3, 4, 5, 6, 3, 1, 4, 4, 3, 6, 5;
    -2, -6, -1, -2, -4, -8, -3, 1, -4, -5, -3, -6, -7;
    -6, -11, -7, -10, -11, -10, -6, -6, -5, -9, -7, -13, -11;
    0, 4, 9, 5, 5, 1, 2, 6, 1, 10, 5, 5, 0]

theorem leechN_eq : leechN = leechP * certA + (4 : ℤ) • certK := by decide +kernel
theorem leechP_eq : leechP = leechN * certB + (4 : ℤ) • certK' := by decide +kernel

/-- If `Y = X A + 4K` then `4 ∣ y X` coordinatewise forces `4 ∣ y Y`. -/
theorem dvd_four_of_eq {m n : ℕ} {X : Matrix (Fin 24) (Fin m) ℤ} {Y : Matrix (Fin 24) (Fin n) ℤ}
    (A : Matrix (Fin m) (Fin n) ℤ) (K : Matrix (Fin 24) (Fin n) ℤ) (hY : Y = X * A + (4 : ℤ) • K)
    (y : Fin 24 → ℤ) (h : ∀ j, (4 : ℤ) ∣ (y ᵥ* X) j) : ∀ j, (4 : ℤ) ∣ (y ᵥ* Y) j := by
  choose z hz using h
  have hX : y ᵥ* X = (4 : ℤ) • z := funext fun j => by simp [hz j]
  intro j
  rw [hY, vecMul_add, ← vecMul_vecMul, hX, smul_vecMul, vecMul_smul]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  exact dvd_add (dvd_mul_right _ _) (dvd_mul_right _ _)

theorem two_smul_mem_iff_N (y : Fin 24 → ℤ) :
    (2 : ℤ) • y ∈ leechInt ↔ ∀ j, (4 : ℤ) ∣ (y ᵥ* leechN) j := by
  rw [mem_leechInt_iff, smul_vecMul]
  refine forall_congr' fun j => ?_
  simp only [Pi.smul_apply, smul_eq_mul]
  omega

theorem vecMul_leechP_castSucc (y : Fin 24 → ℤ) (a : Fin 12) :
    (y ᵥ* leechP) a.castSucc = 2 * ∑ i, ((golayLeech a i).val : ℤ) * y i := by
  simp only [vecMul, dotProduct, leechP, Matrix.of_apply, Fin.val_castSucc, a.isLt, dite_true, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have : (⟨(a : ℕ), a.isLt⟩ : Fin 12) = a := rfl
  rw [this]
  ring

theorem vecMul_leechP_last (y : Fin 24 → ℤ) : (y ᵥ* leechP) (Fin.last 12) = ∑ i, y i := by
  simp [vecMul, dotProduct, leechP]

/-- Construction A of `golayLeech` as integer congruences: `y mod 2` is a word iff `2 ∣ Σ G'ₐᵢ yᵢ` for each row `a`
(the code is self-dual, `rowCode_eq_ker`). -/
theorem mem_constrA_golayLeech_iff (y : Fin 24 → ℤ) :
    y ∈ constrA golayLeech ↔ ∀ a : Fin 12, (2 : ℤ) ∣ ∑ i, ((golayLeech a i).val : ℤ) * y i := by
  have hker := rowCode_eq_ker golayLeech golayLeechR golayLeech_orth golayLeech_R rfl
  show redN 24 y ∈ rowCode golayLeech ↔ _
  rw [hker, LinearMap.mem_ker, Matrix.mulVecLin_apply, funext_iff]
  refine forall_congr' fun a => ?_
  have h2 : ∀ s : ℤ, ((s : ZMod 2) = 0 ↔ (2 : ℤ) ∣ s) := fun s => by
    exact_mod_cast ZMod.intCast_zmod_eq_zero_iff_dvd s 2
  rw [Pi.zero_apply, ← h2]
  have e : (golayLeech *ᵥ redN 24 y) a = ((∑ i, ((golayLeech a i).val : ℤ) * y i : ℤ) : ZMod 2) := by
    simp only [mulVec, dotProduct, redN_apply, Int.cast_sum, Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val]
  rw [e]

/-- **The even part of `√8 Λ` is twice an index-2 sublattice of Construction A of Golay.** For `y ∈ ℤ²⁴`:
`2y ∈ √8 Λ` iff `y mod 2` is a word of `golayLeech` (the tree's Golay code moved by `σ`) and `Σ y ≡ 0 (mod 4)`. -/
theorem two_smul_mem_leechInt_iff (y : Fin 24 → ℤ) :
    (2 : ℤ) • y ∈ leechInt ↔ y ∈ constrA golayLeech ∧ (4 : ℤ) ∣ ∑ i, y i := by
  have hP : (y ∈ constrA golayLeech ∧ (4 : ℤ) ∣ ∑ i, y i) ↔ ∀ j, (4 : ℤ) ∣ (y ᵥ* leechP) j := by
    rw [mem_constrA_golayLeech_iff, Fin.forall_fin_succ' (n := 12), vecMul_leechP_last]
    refine and_congr (forall_congr' fun a => ?_) Iff.rfl
    rw [vecMul_leechP_castSucc]
    omega
  rw [hP, two_smul_mem_iff_N]
  exact ⟨dvd_four_of_eq certB certK' leechP_eq y, dvd_four_of_eq certA certK leechN_eq y⟩

/-- **The code of `√8 Λ`**: the words `x/2 mod 2` of its all-even vectors `x`. -/
def leechCode : Set (Fin 24 → ZMod 2) :=
  {w | ∃ x ∈ leechInt, (∀ i, (2 : ℤ) ∣ x i) ∧ w = fun i => ((x i / 2 : ℤ) : ZMod 2)}

/-- **The code of `√8 Λ` is `rowCode golayLeech`.** -/
theorem leechCode_eq : leechCode = (rowCode golayLeech : Set (Fin 24 → ZMod 2)) := by
  ext w
  constructor
  · rintro ⟨x, hx, hev, rfl⟩
    have hx2 : x = (2 : ℤ) • (fun i => x i / 2) := funext fun i => by
      show x i = 2 * (x i / 2)
      exact (Int.mul_ediv_cancel' (hev i)).symm
    rw [hx2, two_smul_mem_leechInt_iff] at hx
    have h1 : redN 24 (fun i => x i / 2) ∈ rowCode golayLeech := hx.1
    exact h1
  · intro hw
    have hy : lift w ∈ constrA golayLeech := lift_mem hw
    have hsum : (4 : ℤ) ∣ ∑ i, lift w i := by
      have h4 := golayLeech_doublyEven w hw
      rw [wt_eq_sum_val] at h4
      have e : (∑ i, lift w i : ℤ) = ((∑ i, (w i).val : ℕ) : ℤ) := by
        rw [Nat.cast_sum]
        rfl
      rw [e]
      exact Int.natCast_dvd_natCast.2 h4
    refine ⟨(2 : ℤ) • lift w, (two_smul_mem_leechInt_iff _).2 ⟨hy, hsum⟩, fun i => ⟨lift w i, rfl⟩, ?_⟩
    funext i
    show w i = ((((2 : ℤ) * ((w i).val : ℤ)) / 2 : ℤ) : ZMod 2)
    rw [Int.mul_ediv_cancel_left _ two_ne_zero, Int.cast_natCast, ZMod.natCast_zmod_val]

/-- **The code of `√8 Λ` is the tree's Golay code under `σ`**: `w` is a word iff `w ∘ σ⁻¹ ∈ rowCode golayGen`. -/
theorem leechCode_golay (w : Fin 24 → ZMod 2) : w ∈ leechCode ↔ w ∘ golaySigma.symm ∈ rowCode golayGen := by
  rw [leechCode_eq]
  exact mem_rowCode_golayLeech

theorem golayLeech_card : Nat.card (rowCode golayLeech) = 4096 := by
  rw [Module.natCard_eq_pow_finrank (K := ZMod 2), finrank_rowCode golayLeech golayLeechR golayLeech_R, Nat.card_zmod]
  norm_num

/-- **`4096` words.** -/
theorem leechCode_card : leechCode.ncard = 4096 := by
  rw [leechCode_eq, ← Nat.card_coe_set_eq]
  exact golayLeech_card

/-- For a word of `ZMod 2`, BS81's `weight` (coordinates equal to `1`) is the tree's `wt` (nonzero coordinates). -/
theorem weight_eq_wt (w : Fin 24 → ZMod 2) :
    SPPort.SpherePacking.Dim24.Uniqueness.BS81.CodingTheory.weight w = wt w := by
  have key : ∀ a : ZMod 2, a = 1 ↔ a ≠ 0 := by decide
  unfold SPPort.SpherePacking.Dim24.Uniqueness.BS81.CodingTheory.weight wt
  rw [Finset.filter_congr fun i _ => key (w i)]

/-- **The code of `√8 Λ` is an extended binary Golay code** in the sense of the ported BS81 predicate
`IsExtendedBinaryGolayCode`: linear, `2¹²` words, minimum distance `8`. -/
theorem leechCode_isGolay :
    SPPort.SpherePacking.Dim24.Uniqueness.BS81.CodingTheory.IsExtendedBinaryGolayCode leechCode := by
  have hmem : ∀ w, w ∈ leechCode ↔ w ∈ rowCode golayLeech := fun w => by rw [leechCode_eq]; rfl
  have hrow0 : golayLeech 0 ∈ rowCode golayLeech := ⟨Pi.single 0 1, by decide +kernel⟩
  refine ⟨⟨(hmem 0).2 (rowCode golayLeech).zero_mem, fun x y hx hy => ?_⟩, ?_, ?_⟩
  · exact (hmem _).2 ((rowCode golayLeech).add_mem ((hmem x).1 hx) ((hmem y).1 hy))
  · rw [leechCode_card]
    norm_num
  · unfold SPPort.SpherePacking.Dim24.Uniqueness.BS81.CodingTheory.minDist
    apply le_antisymm
    · apply Nat.sInf_le
      refine ⟨0, golayLeech 0, (hmem 0).2 (rowCode golayLeech).zero_mem, (hmem _).2 hrow0, by decide, ?_⟩
      unfold SPPort.SpherePacking.Dim24.Uniqueness.BS81.CodingTheory.hammingDist
      rw [weight_eq_wt]
      decide +kernel
    · refine le_csInf ⟨8, 0, golayLeech 0, (hmem 0).2 (rowCode golayLeech).zero_mem, (hmem _).2 hrow0,
        by decide, ?_⟩ ?_
      · unfold SPPort.SpherePacking.Dim24.Uniqueness.BS81.CodingTheory.hammingDist
        rw [weight_eq_wt]
        decide +kernel
      · rintro d ⟨x, y, hx, hy, hxy, rfl⟩
        unfold SPPort.SpherePacking.Dim24.Uniqueness.BS81.CodingTheory.hammingDist
        rw [weight_eq_wt]
        have hsum : (x + y) ∈ rowCode golayLeech := (rowCode golayLeech).add_mem ((hmem x).1 hx) ((hmem y).1 hy)
        have hne : x + y ≠ 0 := by
          intro h0
          apply hxy
          funext i
          have := congrFun h0 i
          simp only [Pi.add_apply, Pi.zero_apply] at this
          have key : ∀ a b : ZMod 2, a + b = 0 → a = b := by decide
          exact key _ _ this
        exact golayLeech_minWeight _ hsum hne

/-- **The octads of `√8 Λ` form `S(5, 8, 24)`**: every 5-set of coordinates lies in exactly one weight-8 word of the
code of `√8 Λ` (`RH.CodeDescent.steiner_of_minWeight`, with Golay's 759 octads moved by `σ`). -/
theorem leech_octads_steiner (T : Finset (Fin 24)) (hT : T.card = 5) :
    ∃! w, w ∈ rowCode golayLeech ∧ wt w = 8 ∧ T ⊆ RH.CodeDescent.supp w :=
  RH.CodeDescent.steiner_of_minWeight golayLeech golayLeechR golayLeech_R 8 5 golayLeech_minWeight (by norm_num)
    (by rw [golayLeech_wcount]; decide) T hT

/-! ## 6. Index 2 on both sides: `Λ` and `N(A₁²⁴)` are 2-neighbours -/

/-- `Λ₀ = {y ∈ constrA golayLeech : Σ y ≡ 0 (mod 4)}`. -/
def leechHalf : AddSubgroup (Fin 24 → ℤ) where
  carrier := {y | y ∈ constrA golayLeech ∧ (4 : ℤ) ∣ ∑ i, y i}
  add_mem' := fun {a b} ha hb => ⟨add_mem ha.1 hb.1, by
    simp only [Pi.add_apply, Finset.sum_add_distrib]
    exact dvd_add ha.2 hb.2⟩
  zero_mem' := ⟨zero_mem _, by simp⟩
  neg_mem' := fun {a} ha => ⟨neg_mem ha.1, by
    simp only [Pi.neg_apply, Finset.sum_neg_distrib, dvd_neg]
    exact ha.2⟩

theorem mem_leechHalf {y : Fin 24 → ℤ} : y ∈ leechHalf ↔ y ∈ constrA golayLeech ∧ (4 : ℤ) ∣ ∑ i, y i := Iff.rfl

/-- The all-even vectors of `ℤ²⁴`. -/
def leechEven : AddSubgroup (Fin 24 → ℤ) where
  carrier := {x | ∀ i, (2 : ℤ) ∣ x i}
  add_mem' := fun ha hb i => dvd_add (ha i) (hb i)
  zero_mem' := fun _ => dvd_zero _
  neg_mem' := fun ha i => (dvd_neg).2 (ha i)

theorem mem_leechEven {x : Fin 24 → ℤ} : x ∈ leechEven ↔ ∀ i, (2 : ℤ) ∣ x i := Iff.rfl

theorem two_dvd_sum {y : Fin 24 → ℤ} (hy : y ∈ constrA golayLeech) : (2 : ℤ) ∣ ∑ i, y i := by
  have h4 := constrA_even_of_doublyEven golayLeech golayLeech_doublyEven hy
  have h2 : (2 : ℤ) ∣ y ⬝ᵥ y - ∑ i, y i := by
    rw [dotProduct, ← Finset.sum_sub_distrib]
    refine Finset.dvd_sum fun i _ => ?_
    rw [show y i * y i - y i = y i * (y i - 1) by ring]
    exact even_iff_two_dvd.1 (Int.even_mul_pred_self (y i))
  omega

/-- **`Λ₀` has index 2 in Construction A of the tree's Golay code** (moved by `σ`). -/
theorem leechHalf_relIndex : leechHalf.relIndex (constrA golayLeech) = 2 := by
  rw [AddSubgroup.relIndex_eq_two_iff]
  refine ⟨Pi.single 0 2, two_single_mem golayLeech 0, fun b hb => ?_⟩
  have hmem : b + Pi.single 0 2 ∈ constrA golayLeech := add_mem hb (two_single_mem golayLeech 0)
  have hs : ∑ i, (b + Pi.single 0 2 : Fin 24 → ℤ) i = ∑ i, b i + 2 := by simp [Finset.sum_add_distrib]
  have h1 : b + Pi.single 0 2 ∈ leechHalf ↔ (4 : ℤ) ∣ ∑ i, b i + 2 := by
    rw [mem_leechHalf, hs]
    exact and_iff_right hmem
  have h2 : b ∈ leechHalf ↔ (4 : ℤ) ∣ ∑ i, b i := by
    rw [mem_leechHalf]
    exact and_iff_right hb
  have h3 := two_dvd_sum hb
  rw [h1, h2]
  unfold Xor
  omega

/-- `M mod 2`: only the last row is odd, and it is all ones. -/
theorem leechM_mod_two :
    leechM.map (Int.castRingHom (ZMod 2)) = Matrix.of fun i (_ : Fin 24) => if i = 23 then (1 : ZMod 2) else 0 := by
  decide +kernel

/-- **Every vector of `√8 Λ` is all even or all odd** (`x ≡ c₂₃ 𝟙 mod 2`). -/
theorem leechInt_mod_two {x : Fin 24 → ℤ} (hx : x ∈ leechInt) (i : Fin 24) : (x i : ZMod 2) = (x 0 : ZMod 2) := by
  obtain ⟨c, rfl⟩ := mem_leechInt.1 hx
  have key : ∀ j, (((c ᵥ* leechM) j : ℤ) : ZMod 2) = (c 23 : ZMod 2) := fun j => by
    have h := RingHom.map_vecMul (Int.castRingHom (ZMod 2)) leechM c j
    rw [eq_intCast] at h
    rw [h, leechM_mod_two]
    simp [vecMul, dotProduct]
  rw [key i, key 0]

theorem leechM_23_mem : leechM 23 ∈ leechInt := mem_leechInt.2 ⟨Pi.single 23 1, by decide +kernel⟩

/-- **The all-even vectors have index 2 in `√8 Λ`.** -/
theorem leechEven_relIndex : leechEven.relIndex leechInt = 2 := by
  rw [AddSubgroup.relIndex_eq_two_iff]
  refine ⟨leechM 23, leechM_23_mem, fun b hb => ?_⟩
  have even_iff : ∀ x ∈ leechInt, (x ∈ leechEven ↔ (2 : ℤ) ∣ x 0) := fun x hx => by
    refine ⟨fun h => h 0, fun h i => ?_⟩
    have hi := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ 2).1 (leechInt_mod_two hx i).symm
    have hi' : (2 : ℤ) ∣ x i - x 0 := by exact_mod_cast hi
    omega
  have h0 : leechM 23 0 = -3 := by decide
  rw [even_iff _ (add_mem hb leechM_23_mem), even_iff _ hb, Pi.add_apply, h0]
  unfold Xor
  omega

/-- **The even part of `√8 Λ` is `2 Λ₀`.** -/
theorem leechInt_even_iff (x : Fin 24 → ℤ) : x ∈ leechInt ∧ x ∈ leechEven ↔ ∃ y ∈ leechHalf, x = (2 : ℤ) • y := by
  constructor
  · rintro ⟨hx, hev⟩
    have hx2 : x = (2 : ℤ) • (fun i => x i / 2) := funext fun i => by
      show x i = 2 * (x i / 2)
      exact (Int.mul_ediv_cancel' (hev i)).symm
    refine ⟨fun i => x i / 2, ?_, hx2⟩
    rw [hx2] at hx
    exact (two_smul_mem_leechInt_iff _).1 hx
  · rintro ⟨y, hy, rfl⟩
    exact ⟨(two_smul_mem_leechInt_iff y).2 hy, fun i => ⟨y i, rfl⟩⟩

theorem golayLeech_min5 : ∀ w ∈ rowCode golayLeech, w ≠ 0 → 5 ≤ wt w :=
  fun w hw h0 => le_trans (by norm_num) (golayLeech_minWeight w hw h0)

/-- **`N(A₁²⁴)` has 48 roots**: Construction A of `golayLeech` (with `½ x · y`) has exactly the 48 norm-2 vectors
`±2eᵢ`, as for `golayGen` (`golay_roots`). -/
theorem constrA_golayLeech_roots : {y : Fin 24 → ℤ | y ∈ constrA golayLeech ∧ y ⬝ᵥ y = 4}.ncard = 48 := by
  have h : {y : Fin 24 → ℤ | y ∈ constrA golayLeech ∧ y ⬝ᵥ y = 4} =
      {y : Fin 24 → ℤ | y ∈ constrA golayGen ∧ y ⬝ᵥ y = 4} := by
    ext y
    exact (norm4_iff golayLeech golayLeech_min5 y).trans (golay_norm4_iff y).symm
  rw [h]
  exact golay_roots

/-- **`Λ₀` contains none of the 48 roots** of `N(A₁²⁴)`: `±2eᵢ` has coordinate sum `±2 ≢ 0 (mod 4)`. -/
theorem leechHalf_no_roots (y : Fin 24 → ℤ) (hy : y ∈ leechHalf) : y ⬝ᵥ y ≠ 4 := by
  intro h4
  obtain ⟨i, rfl | rfl⟩ := (norm4_iff golayLeech golayLeech_min5 y).1 ⟨hy.1, h4⟩
  · have h := hy.2
    rw [Finset.sum_pi_single'] at h
    simp at h
  · have h := hy.2
    rw [Finset.sum_pi_single'] at h
    simp at h

/-- The `N(A₁²⁴)` row of the Niemeier table (`RH.Rank24Ladder.a1Class`, glue `M₂₄`): its root count is the number of
norm-2 vectors of Construction A of the code of `√8 Λ`. -/
theorem a1Class_roots :
    RH.Rank24Ladder.a1Class ∈ RH.Rank24Ladder.niemeier ∧
      RH.Rank24Ladder.a1Class.rootCount = {y : Fin 24 → ℤ | y ∈ constrA golayLeech ∧ y ⬝ᵥ y = 4}.ncard := by
  refine ⟨by simp [RH.Rank24Ladder.niemeier], ?_⟩
  rw [constrA_golayLeech_roots]
  decide

/-- **`Λ` and `N(A₁²⁴)` are 2-neighbours.** `Λ₀ = {y ∈ constrA golayLeech : Σ y ≡ 0 (mod 4)}` has index 2 in
Construction A of the tree's Golay code (moved by `σ`), which is `N(A₁²⁴)` with `½ x · y`; `2Λ₀` is the even part of
`√8 Λ`, of index 2 there; `y ↦ 2y` carries `½ y · y'` to `(2y) · (2y')/8`; and `Λ₀` misses all 48 roots of `N(A₁²⁴)`.
On the rank-24 rung this is the Leech–`A₁²⁴` edge of the 2-neighbour graph (`RH.Rank24Ladder.leech_a1_reciprocity`). -/
theorem leech_a1_neighbours :
    leechHalf ≤ constrA golayLeech ∧ leechHalf.relIndex (constrA golayLeech) = 2 ∧
      (∀ x, x ∈ leechInt ∧ x ∈ leechEven ↔ ∃ y ∈ leechHalf, x = (2 : ℤ) • y) ∧
      leechEven.relIndex leechInt = 2 ∧
      (∀ y y' : Fin 24 → ℤ, ((2 : ℤ) • y) ⬝ᵥ ((2 : ℤ) • y') / 8 = (y ⬝ᵥ y') / 2) ∧
      (∀ y ∈ leechHalf, y ⬝ᵥ y ≠ 4) ∧
      {y : Fin 24 → ℤ | y ∈ constrA golayLeech ∧ y ⬝ᵥ y = 4}.ncard = 48 := by
  refine ⟨fun _ h => h.1, leechHalf_relIndex, leechInt_even_iff, leechEven_relIndex, fun y y' => ?_,
    leechHalf_no_roots, constrA_golayLeech_roots⟩
  rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc]
  omega

/-! ## 7. The 196560 minimal vectors -/

/-- The minimal vectors of `√8 Λ`: `x · x = 32`, norm 4 in `Λ`. -/
def leechMin : Set (Fin 24 → ℤ) := {x | x ∈ leechInt ∧ x ⬝ᵥ x = 32}

theorem zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by revert a; decide

@[simp] theorem val_zero2 : (0 : ZMod 2).val = 0 := rfl
@[simp] theorem val_one2 : (1 : ZMod 2).val = 1 := rfl

theorem leechM_23_apply (i : Fin 24) : leechM 23 i = if i = 0 then -3 else 1 := by
  fin_cases i <;> rfl

theorem sum_val_dvd {w : Fin 24 → ZMod 2} (hw : w ∈ rowCode golayLeech) : (4 : ℤ) ∣ ∑ i, ((w i).val : ℤ) := by
  have h4 := golayLeech_doublyEven w hw
  rw [wt_eq_sum_val] at h4
  rw [← Nat.cast_sum]
  exact Int.natCast_dvd_natCast.2 h4

/-- `(−3, 1, …, 1)` with the `−3` at `k`: a vector of `√8 Λ`. -/
def leechA (k : Fin 24) : Fin 24 → ℤ := fun i => if i = k then -3 else 1

theorem leechA_mem (k : Fin 24) : leechA k ∈ leechInt := by
  have hy : (Pi.single 0 2 - Pi.single k 2 : Fin 24 → ℤ) ∈ leechHalf := by
    refine ⟨sub_mem (two_single_mem _ 0) (two_single_mem _ k), ?_⟩
    simp [Finset.sum_sub_distrib]
  have h1 : leechA k = leechM 23 + (2 : ℤ) • (Pi.single 0 2 - Pi.single k 2 : Fin 24 → ℤ) := by
    funext i
    rw [Pi.add_apply, leechM_23_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    unfold leechA
    rcases eq_or_ne i k with rfl | hik <;> rcases eq_or_ne i 0 with rfl | hi0 <;> simp [Pi.single_apply, *]
  rw [h1]
  exact add_mem leechM_23_mem ((two_smul_mem_leechInt_iff _).2 hy)

/-- Shape `(∓3, ±1²³)`: `±3` at `k`, the signs read off the word `w = v G'` (`−1` where `w = 1`; `+3` if `w_k = 1`). -/
def oddVec (p : Fin 24 × (Fin 12 → ZMod 2)) : Fin 24 → ℤ := fun i =>
  if i = p.1 then (if (p.2 ᵥ* golayLeech) i = 0 then -3 else 3) else (if (p.2 ᵥ* golayLeech) i = 0 then 1 else -1)

theorem oddVec_mem (p : Fin 24 × (Fin 12 → ZMod 2)) : oddVec p ∈ leechMin := by
  obtain ⟨k, v⟩ := p
  have hw : v ᵥ* golayLeech ∈ rowCode golayLeech := ⟨v, rfl⟩
  let y : Fin 24 → ℤ := fun i => (if i = k then 3 else -1) * (((v ᵥ* golayLeech) i).val : ℤ)
  have hred : redN 24 y = v ᵥ* golayLeech := by
    funext i
    rw [redN_apply]
    simp only [y]
    by_cases hik : i = k
    · simp only [hik, if_true]
      rcases zmod2_cases ((v ᵥ* golayLeech) k) with h | h <;> rw [h] <;> decide
    · simp only [hik, if_false]
      rcases zmod2_cases ((v ᵥ* golayLeech) i) with h | h <;> rw [h] <;> decide
  have hy : y ∈ leechHalf := by
    refine ⟨show redN 24 y ∈ rowCode golayLeech by rw [hred]; exact hw, ?_⟩
    have e : ∀ i, y i = -(((v ᵥ* golayLeech) i).val : ℤ) +
        if i = k then 4 * (((v ᵥ* golayLeech) k).val : ℤ) else 0 := fun i => by
      by_cases hik : i = k
      · subst hik
        simp only [y, if_true]
        ring
      · simp [y, hik]
    rw [Finset.sum_congr rfl fun i _ => e i, Finset.sum_add_distrib, Finset.sum_neg_distrib, Finset.sum_ite_eq']
    simp only [Finset.mem_univ, if_true]
    exact dvd_add (dvd_neg.2 (sum_val_dvd hw)) (dvd_mul_right _ _)
  have h1 : oddVec (k, v) = leechA k + (2 : ℤ) • y := by
    funext i
    simp only [oddVec, leechA, Pi.add_apply, Pi.smul_apply, smul_eq_mul, y]
    by_cases hik : i = k
    · simp only [hik, if_true]
      rcases zmod2_cases ((v ᵥ* golayLeech) k) with h | h <;> rw [h] <;> decide
    · simp only [hik, if_false]
      rcases zmod2_cases ((v ᵥ* golayLeech) i) with h | h <;> rw [h] <;> decide
  refine ⟨?_, ?_⟩
  · rw [h1]
    exact add_mem (leechA_mem k) ((two_smul_mem_leechInt_iff _).2 hy)
  · have e : ∀ i, oddVec (k, v) i * oddVec (k, v) i = 1 + if i = k then 8 else 0 := fun i => by
      unfold oddVec
      split_ifs <;> norm_num
    simp only [dotProduct, e, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    simp

/-- Shape `(±4², 0²²)`: `±4` at `i < j`. -/
def fourVec (p : {q : Fin 24 × Fin 24 × Bool × Bool // q.1 < q.2.1}) : Fin 24 → ℤ :=
  Pi.single p.1.1 (if p.1.2.2.1 then 4 else -4) + Pi.single p.1.2.1 (if p.1.2.2.2 then 4 else -4)

theorem single_two_mem (i : Fin 24) (b : Bool) :
    (Pi.single i (if b then 2 else -2) : Fin 24 → ℤ) ∈ constrA golayLeech := by
  cases b
  · have : (Pi.single i (-2) : Fin 24 → ℤ) = -Pi.single i 2 := by rw [Pi.single_neg]
    simp only [Bool.false_eq_true, if_false]
    rw [this]
    exact neg_mem (two_single_mem golayLeech i)
  · simpa using two_single_mem golayLeech i

theorem fourVec_mem (p : {q : Fin 24 × Fin 24 × Bool × Bool // q.1 < q.2.1}) : fourVec p ∈ leechMin := by
  obtain ⟨⟨i, j, a, b⟩, hij⟩ := p
  have hne : i ≠ j := ne_of_lt hij
  let y : Fin 24 → ℤ := Pi.single i (if a then 2 else -2) + Pi.single j (if b then 2 else -2)
  have h1 : fourVec ⟨(i, j, a, b), hij⟩ = (2 : ℤ) • y := by
    funext l
    simp only [fourVec, y, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
    split_ifs <;> simp_all
  have hy : y ∈ leechHalf := by
    refine ⟨add_mem (single_two_mem i a) (single_two_mem j b), ?_⟩
    simp only [y, Pi.add_apply, Finset.sum_add_distrib, Finset.sum_pi_single', Finset.mem_univ, if_true]
    cases a <;> cases b <;> decide
  refine ⟨by rw [h1]; exact (two_smul_mem_leechInt_iff _).2 hy, ?_⟩
  have hf' : fourVec ⟨(i, j, a, b), hij⟩ =
      Pi.single i (if a then (4 : ℤ) else -4) + Pi.single j (if b then 4 else -4) := rfl
  have hfi : fourVec ⟨(i, j, a, b), hij⟩ i = if a then 4 else -4 := by
    rw [hf', Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hne, add_zero]
  have hfj : fourVec ⟨(i, j, a, b), hij⟩ j = if b then 4 else -4 := by
    rw [hf', Pi.add_apply, Pi.single_eq_of_ne hne.symm, Pi.single_eq_same, zero_add]
  have h0 : ∀ l, l ≠ i ∧ l ≠ j → fourVec ⟨(i, j, a, b), hij⟩ l * fourVec ⟨(i, j, a, b), hij⟩ l = 0 := by
    rintro l ⟨hli, hlj⟩
    rw [hf', Pi.add_apply, Pi.single_eq_of_ne hli, Pi.single_eq_of_ne hlj]
    simp
  rw [dotProduct, Fintype.sum_eq_add i j hne h0, hfi, hfj]
  cases a <;> cases b <;> decide

/-- The octad-sign data: a message `v` whose word `w = v G'` has weight 8, and a sign word `s ≤ w` of even weight. -/
abbrev OctSign := {p : (Fin 12 → ZMod 2) × (Fin 24 → ZMod 2) //
  wt (p.1 ᵥ* golayLeech) = 8 ∧ (∀ i, (p.1 ᵥ* golayLeech) i = 0 → p.2 i = 0) ∧ Even (wt p.2)}

/-- Shape `(±2⁸, 0¹⁶)`: `±2` on the octad `w = v G'`, `−` where `s = 1`. -/
def octVec (p : OctSign) : Fin 24 → ℤ := fun i =>
  if (p.1.1 ᵥ* golayLeech) i = 0 then 0 else if p.1.2 i = 0 then 2 else -2

theorem octVec_mem (p : OctSign) : octVec p ∈ leechMin := by
  obtain ⟨⟨v, s⟩, hwt, hsw, hev⟩ := p
  have hw : v ᵥ* golayLeech ∈ rowCode golayLeech := ⟨v, rfl⟩
  let y : Fin 24 → ℤ := fun i => (((v ᵥ* golayLeech) i).val : ℤ) - 2 * ((s i).val : ℤ)
  have hred : redN 24 y = v ᵥ* golayLeech := by
    funext i
    rw [redN_apply]
    simp only [y]
    push_cast
    rw [show (2 : ZMod 2) = 0 by decide, zero_mul, sub_zero, ZMod.natCast_zmod_val]
  have hsum : ∑ i, y i = 8 - 2 * (wt s : ℤ) := by
    simp only [y, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [← Nat.cast_sum, ← Nat.cast_sum, ← wt_eq_sum_val, ← wt_eq_sum_val, hwt]
    norm_num
  have hy : y ∈ leechHalf := by
    refine ⟨show redN 24 y ∈ rowCode golayLeech by rw [hred]; exact hw, ?_⟩
    rw [hsum]
    obtain ⟨t, ht⟩ := hev
    rw [ht]
    push_cast
    exact ⟨2 - t, by ring⟩
  have h1 : octVec ⟨(v, s), hwt, hsw, hev⟩ = (2 : ℤ) • y := by
    funext i
    simp only [octVec, Pi.smul_apply, smul_eq_mul, y]
    rcases zmod2_cases ((v ᵥ* golayLeech) i) with h | h
    · have hs0 : s i = 0 := hsw i h
      simp only [h, hs0, if_true, val_zero2]
      norm_num
    · rcases zmod2_cases (s i) with h' | h' <;> simp [h, h']
  refine ⟨by rw [h1]; exact (two_smul_mem_leechInt_iff _).2 hy, ?_⟩
  have e : ∀ i, octVec ⟨(v, s), hwt, hsw, hev⟩ i * octVec ⟨(v, s), hwt, hsw, hev⟩ i =
      4 * (((v ᵥ* golayLeech) i).val : ℤ) := fun i => by
    unfold octVec
    rcases zmod2_cases ((v ᵥ* golayLeech) i) with h | h <;> simp only [h] <;> split_ifs <;> simp_all
  rw [dotProduct, Finset.sum_congr rfl fun i _ => e i, ← Finset.mul_sum, ← Nat.cast_sum, ← wt_eq_sum_val, hwt]
  norm_num

/-- An odd vector with `x · x = 32` has one coordinate `±3`, the others `±1`. -/
theorem odd_shape {x : Fin 24 → ℤ} (hodd : ∀ i, Odd (x i)) (h32 : x ⬝ᵥ x = 32) :
    ∃ k, x k * x k = 9 ∧ ∀ i, i ≠ k → x i * x i = 1 := by
  obtain ⟨t, ht⟩ : ∃ t : Fin 24 → ℤ, ∀ i, t i = x i * x i - 1 := ⟨_, fun i => rfl⟩
  have ht0 : ∀ i, 0 ≤ t i := fun i => by
    obtain ⟨a, ha⟩ := hodd i
    rw [ht, ha]
    rcases le_or_gt 0 a with h | h <;> nlinarith
  have ht8 : ∀ i, (8 : ℤ) ∣ t i := fun i => by
    obtain ⟨a, ha⟩ := hodd i
    obtain ⟨b, hb⟩ := Int.even_mul_succ_self a
    rw [ht, ha]
    exact ⟨b, by nlinarith⟩
  have hsum : ∑ i, t i = 8 := by
    simp only [ht, Finset.sum_sub_distrib]
    have h1 : ∑ i, x i * x i = 32 := h32
    rw [h1]
    simp
  obtain ⟨k, hk⟩ : ∃ k, t k ≠ 0 := by
    by_contra h
    push Not at h
    simp [h] at hsum
  have hsplit := Finset.add_sum_erase Finset.univ t (Finset.mem_univ k)
  have hrest : 0 ≤ ∑ i ∈ Finset.univ.erase k, t i := Finset.sum_nonneg fun i _ => ht0 i
  have hk8 := ht8 k
  have hk0 := ht0 k
  have htk : t k = 8 := by omega
  have hrest0 : ∑ i ∈ Finset.univ.erase k, t i = 0 := by omega
  refine ⟨k, by rw [ht] at htk; linarith, fun i hi => ?_⟩
  have := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => ht0 j).1 hrest0 i (Finset.mem_erase.2 ⟨hi, Finset.mem_univ _⟩)
  rw [ht] at this
  linarith

theorem leechMin_odd {x : Fin 24 → ℤ} (hx : x ∈ leechMin) (h0 : ¬ (2 : ℤ) ∣ x 0) : ∃ p, oddVec p = x := by
  obtain ⟨hxL, h32⟩ := hx
  have hodd : ∀ i, Odd (x i) := fun i => by
    rw [← Int.not_even_iff_odd, ← ZMod.intCast_eq_zero_iff_even, leechInt_mod_two hxL i,
      ZMod.intCast_eq_zero_iff_even]
    exact fun h => h0 (even_iff_two_dvd.1 h)
  obtain ⟨k, hk9, hk1⟩ := odd_shape hodd h32
  have hd : leechA k - x ∈ leechInt := sub_mem (leechA_mem k) hxL
  have hdev : leechA k - x ∈ leechEven := fun i => by
    obtain ⟨a, ha⟩ := hodd i
    simp only [leechA, Pi.sub_apply, ha]
    split_ifs
    · exact ⟨-a - 2, by ring⟩
    · exact ⟨-a, by ring⟩
  obtain ⟨y, hy, hdy⟩ := (leechInt_even_iff _).1 ⟨hd, hdev⟩
  obtain ⟨v, hv⟩ := hy.1
  refine ⟨(k, v), funext fun i => ?_⟩
  have hvi : (v ᵥ* golayLeech) i = ((y i : ℤ) : ZMod 2) := congrFun hv i
  have hdi : leechA k i - x i = 2 * y i := congrFun hdy i
  simp only [oddVec]
  by_cases hik : i = k
  · rw [if_pos hik]
    rw [hik] at hvi hdi ⊢
    simp only [leechA, if_true] at hdi
    rcases (mul_self_eq_mul_self_iff (b := (3 : ℤ))).1 (by rw [hk9]; norm_num) with h3 | h3
    · rw [show y k = -3 by omega] at hvi
      have : (v ᵥ* golayLeech) k = 1 := by rw [hvi]; decide
      rw [this, h3]
      decide
    · rw [show y k = 0 by omega] at hvi
      have : (v ᵥ* golayLeech) k = 0 := by rw [hvi]; decide
      rw [this, h3]
      decide
  · rw [if_neg hik]
    simp only [leechA, hik, if_false] at hdi
    rcases mul_self_eq_one_iff.1 (hk1 i hik) with h1 | h1
    · rw [show y i = 0 by omega] at hvi
      have : (v ᵥ* golayLeech) i = 0 := by rw [hvi]; decide
      rw [this, h1]
      decide
    · rw [show y i = 1 by omega] at hvi
      have : (v ᵥ* golayLeech) i = 1 := by rw [hvi]; decide
      rw [this, h1]
      decide

theorem leechMin_even {x : Fin 24 → ℤ} (hx : x ∈ leechMin) (h0 : (2 : ℤ) ∣ x 0) :
    (∃ p, fourVec p = x) ∨ (∃ p, octVec p = x) := by
  obtain ⟨hxL, h32⟩ := hx
  have hev : x ∈ leechEven := fun i => by
    have h := leechInt_mod_two hxL i
    have h0' : ((x 0 : ℤ) : ZMod 2) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).2 (by exact_mod_cast h0)
    exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1 (h.trans h0')
  obtain ⟨y, hy, rfl⟩ := (leechInt_even_iff _).1 ⟨hxL, hev⟩
  have hy8 : y ⬝ᵥ y = 8 := by
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul] at h32
    linarith
  have hw : redN 24 y ∈ rowCode golayLeech := hy.1
  have hwt8 : (wt (redN 24 y) : ℤ) ≤ 8 := hy8 ▸ wt_le_dot_self y
  have hred : ∀ i, redN 24 y i = ((y i : ℤ) : ZMod 2) := fun i => rfl
  by_cases hw0 : redN 24 y = 0
  · left
    have hev2 : ∀ i, (2 : ℤ) ∣ y i := fun i => by
      have h := congrFun hw0 i
      rw [hred, Pi.zero_apply] at h
      exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1 h
    obtain ⟨z, hz⟩ : ∃ z : Fin 24 → ℤ, ∀ i, y i = 2 * z i := ⟨fun i => y i / 2, fun i =>
      (Int.mul_ediv_cancel' (hev2 i)).symm⟩
    have hzz : ∑ i, z i * z i = 2 := by
      have e : y ⬝ᵥ y = 4 * ∑ i, z i * z i := by
        rw [dotProduct, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by rw [hz i]; ring
      linarith
    have hznn : ∀ i, 0 ≤ z i * z i := fun i => mul_self_nonneg _
    have hzle : ∀ i, z i * z i ≤ 2 := fun i => by
      rw [← hzz]
      exact Finset.single_le_sum (fun j _ => hznn j) (Finset.mem_univ i)
    have hz1 : ∀ i, z i = 0 ∨ z i = 1 ∨ z i = -1 := fun i => by
      have h1 := hzle i
      have h2 : -1 ≤ z i ∧ z i ≤ 1 := ⟨by nlinarith, by nlinarith⟩
      omega
    have hsq : ∀ i, z i * z i = if z i = 0 then 0 else 1 := fun i => by
      rcases hz1 i with h | h | h <;> simp [h]
    have hcard : (Finset.univ.filter fun i => z i ≠ 0).card = 2 := by
      have : ∑ i, z i * z i = ((Finset.univ.filter fun i => z i ≠ 0).card : ℤ) := by
        rw [Finset.sum_congr rfl fun i _ => hsq i, Finset.card_filter]
        push_cast
        exact Finset.sum_congr rfl fun i _ => by by_cases h : z i = 0 <;> simp [h]
      omega
    obtain ⟨i, j, hij, hset⟩ := Finset.card_eq_two.1 hcard
    have hzi : z i ≠ 0 := by
      have : i ∈ Finset.univ.filter fun i => z i ≠ 0 := by rw [hset]; simp
      simpa using this
    have hzj : z j ≠ 0 := by
      have : j ∈ Finset.univ.filter fun i => z i ≠ 0 := by rw [hset]; simp
      simpa using this
    have hzl : ∀ l, l ≠ i → l ≠ j → z l = 0 := fun l hli hlj => by
      by_contra h
      have : l ∈ Finset.univ.filter fun i => z i ≠ 0 := by simpa using h
      rw [hset] at this
      simp [hli, hlj] at this
    have key : ∀ (a b : Fin 24) (hab : a < b), a ≠ b → z a ≠ 0 → z b ≠ 0 → (∀ l, l ≠ a → l ≠ b → z l = 0) →
        fourVec ⟨(a, b, decide (z a = 1), decide (z b = 1)), hab⟩ = (2 : ℤ) • y := by
      intro a b hab hne hza hzb hzl'
      funext l
      simp only [fourVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hz l]
      by_cases hla : l = a
      · subst hla
        rw [Pi.single_eq_same, Pi.single_eq_of_ne hne]
        rcases hz1 l with h | h | h
        · exact absurd h hza
        · simp [h]
        · simp [h]
      · by_cases hlb : l = b
        · subst hlb
          rw [Pi.single_eq_of_ne hla, Pi.single_eq_same]
          rcases hz1 l with h | h | h
          · exact absurd h hzb
          · simp [h]
          · simp [h]
        · rw [Pi.single_eq_of_ne hla, Pi.single_eq_of_ne hlb, hzl' l hla hlb]
          simp
    rcases lt_or_gt_of_ne hij with hlt | hlt
    · exact ⟨_, key i j hlt hij hzi hzj hzl⟩
    · exact ⟨_, key j i hlt hij.symm hzj hzi fun l h1 h2 => hzl l h2 h1⟩
  · right
    have hwt : wt (redN 24 y) = 8 := by
      have := golayLeech_minWeight _ hw hw0
      omega
    obtain ⟨v, hv⟩ := hw
    have hv' : v ᵥ* golayLeech = redN 24 y := hv
    have hu0 : ∀ i, 0 ≤ y i * y i - ((redN 24 y i).val : ℤ) := fun i => by
      rcases zmod2_cases (redN 24 y i) with h | h
      · rw [h]
        simp only [val_zero2, Nat.cast_zero, sub_zero]
        exact mul_self_nonneg _
      · rw [h]
        have hne : y i ≠ 0 := by
          intro h'
          rw [hred, h'] at h
          exact absurd h (by decide)
        simp only [val_one2, Nat.cast_one]
        nlinarith [mul_self_pos.2 hne]
    have husum : ∑ i, (y i * y i - ((redN 24 y i).val : ℤ)) = 0 := by
      rw [Finset.sum_sub_distrib, ← Nat.cast_sum, ← wt_eq_sum_val, hwt]
      have : ∑ i, y i * y i = 8 := hy8
      rw [this]
      norm_num
    have hu : ∀ i, y i * y i = ((redN 24 y i).val : ℤ) := fun i => by
      have := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hu0 j).1 husum i (Finset.mem_univ _)
      linarith
    let s : Fin 24 → ZMod 2 := fun i => if y i = -1 then 1 else 0
    have hyval : ∀ i, y i = ((redN 24 y i).val : ℤ) - 2 * ((s i).val : ℤ) := fun i => by
      have h := hu i
      rcases zmod2_cases (redN 24 y i) with hw' | hw'
      · rw [hw'] at h ⊢
        simp only [val_zero2, Nat.cast_zero] at h
        have : y i = 0 := mul_self_eq_zero.1 h
        simp [s, this]
      · rw [hw'] at h ⊢
        simp only [val_one2, Nat.cast_one] at h
        rcases mul_self_eq_one_iff.1 h with h1 | h1 <;> simp [s, h1]
    have hsw : ∀ i, redN 24 y i = 0 → s i = 0 := fun i h => by
      have := hyval i
      rw [h] at this
      simp only [val_zero2, Nat.cast_zero, zero_sub] at this
      rcases zmod2_cases (s i) with hs | hs
      · exact hs
      · rw [hs] at this
        simp only [val_one2, Nat.cast_one, mul_one] at this
        simp [s, this]
    have hsev : Even (wt s) := by
      have hsum : ∑ i, y i = 8 - 2 * (wt s : ℤ) := by
        rw [Finset.sum_congr rfl fun i _ => hyval i, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Nat.cast_sum,
          ← Nat.cast_sum, ← wt_eq_sum_val, ← wt_eq_sum_val, hwt]
        norm_num
      have h4 := hy.2
      rw [hsum] at h4
      rw [Nat.even_iff]
      omega
    refine ⟨⟨(v, s), by rw [hv']; exact hwt, fun i h => hsw i (by rw [← hv']; exact h), hsev⟩, ?_⟩
    funext i
    simp only [octVec, hv', Pi.smul_apply, smul_eq_mul]
    rw [hyval i]
    rcases zmod2_cases (redN 24 y i) with hw' | hw'
    · simp [hw', hsw i hw']
    · rcases zmod2_cases (s i) with hs | hs <;> simp [hw', hs]

theorem leechMin_cases {x : Fin 24 → ℤ} (hx : x ∈ leechMin) :
    (∃ p, oddVec p = x) ∨ (∃ p, fourVec p = x) ∨ (∃ p, octVec p = x) := by
  by_cases h0 : (2 : ℤ) ∣ x 0
  · exact Or.inr (leechMin_even hx h0)
  · exact Or.inl (leechMin_odd hx h0)

theorem oddVec_injective : Function.Injective oddVec := by
  rintro ⟨k, v⟩ ⟨k', v'⟩ h
  have hval : ∀ i, oddVec (k, v) i = oddVec (k', v') i := fun i => congrFun h i
  have hkk : k = k' := by
    by_contra hne
    have := hval k
    simp only [oddVec, if_true, hne, if_false] at this
    split_ifs at this <;> norm_num at this
  subst hkk
  have hw : v ᵥ* golayLeech = v' ᵥ* golayLeech := by
    funext i
    have := hval i
    simp only [oddVec] at this
    rcases zmod2_cases ((v ᵥ* golayLeech) i) with h1 | h1 <;>
      rcases zmod2_cases ((v' ᵥ* golayLeech) i) with h2 | h2 <;> rw [h1, h2] <;> rw [h1, h2] at this <;>
      by_cases hik : i = k <;> simp [hik] at this
  have hvv : v = v' := vecMul_injective golayLeech golayLeechR golayLeech_R hw
  rw [hvv]

theorem fourVec_support (p : {q : Fin 24 × Fin 24 × Bool × Bool // q.1 < q.2.1}) (l : Fin 24) :
    fourVec p l ≠ 0 ↔ l = p.1.1 ∨ l = p.1.2.1 := by
  obtain ⟨⟨i, j, a, b⟩, hij⟩ := p
  have hne : i ≠ j := ne_of_lt hij
  simp only [fourVec, Pi.add_apply]
  by_cases hli : l = i
  · subst hli
    rw [Pi.single_eq_same, Pi.single_eq_of_ne hne]
    cases a <;> simp
  · by_cases hlj : l = j
    · subst hlj
      rw [Pi.single_eq_of_ne hli, Pi.single_eq_same]
      cases b <;> simp [hli]
    · rw [Pi.single_eq_of_ne hli, Pi.single_eq_of_ne hlj]
      simp [hli, hlj]

theorem fourVec_injective : Function.Injective fourVec := by
  rintro ⟨⟨i, j, a, b⟩, hij⟩ ⟨⟨i', j', a', b'⟩, hij'⟩ h
  have hs : ∀ l, (l = i ∨ l = j) ↔ (l = i' ∨ l = j') := fun l => by
    rw [← fourVec_support ⟨(i, j, a, b), hij⟩ l, ← fourVec_support ⟨(i', j', a', b'), hij'⟩ l, h]
  have hi := (hs i).1 (Or.inl rfl)
  have hj := (hs j).1 (Or.inr rfl)
  have hi' := (hs i').2 (Or.inl rfl)
  have hj' := (hs j').2 (Or.inr rfl)
  have hij0 : i < j := hij
  have hij0' : i' < j' := hij'
  have hii : i = i' := by
    rcases hi with h1 | h1
    · exact h1
    · rcases hi' with h2 | h2
      · exact h2.symm
      · exfalso
        have hlt : i < i :=
          calc i < j := hij0
            _ = i' := h2.symm
            _ < j' := hij0'
            _ = i := h1.symm
        exact lt_irrefl _ hlt
  have hjj : j = j' := by
    rcases hj with h3 | h3
    · exfalso
      have hlt : i < i := by
        calc i < j := hij0
          _ = i' := h3
          _ = i := hii.symm
      exact lt_irrefl _ hlt
    · exact h3
  subst hii hjj
  have hne : i ≠ j := ne_of_lt hij
  have hvi := congrFun h i
  have hvj := congrFun h j
  simp only [fourVec, Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hne, Pi.single_eq_of_ne hne.symm,
    add_zero, zero_add] at hvi hvj
  have haa : a = a' := by cases a <;> cases a' <;> simp_all
  have hbb : b = b' := by cases b <;> cases b' <;> simp_all
  subst haa hbb
  rfl

theorem octVec_injective : Function.Injective octVec := by
  rintro ⟨⟨v, s⟩, h1⟩ ⟨⟨v', s'⟩, h2⟩ h
  have hval : ∀ l, octVec ⟨(v, s), h1⟩ l = octVec ⟨(v', s'), h2⟩ l := fun l => congrFun h l
  have hw : v ᵥ* golayLeech = v' ᵥ* golayLeech := funext fun l => by
    have := hval l
    simp only [octVec] at this
    rcases zmod2_cases ((v ᵥ* golayLeech) l) with a | a <;>
      rcases zmod2_cases ((v' ᵥ* golayLeech) l) with b | b
    · rw [a, b]
    · rw [a, b] at this
      simp only [if_true, one_ne_zero, if_false] at this
      split_ifs at this <;> norm_num at this
    · rw [a, b] at this
      simp only [if_true, one_ne_zero, if_false] at this
      split_ifs at this <;> norm_num at this
    · rw [a, b]
  have hvv : v = v' := vecMul_injective golayLeech golayLeechR golayLeech_R hw
  subst hvv
  have hss : s = s' := funext fun l => by
    rcases zmod2_cases ((v ᵥ* golayLeech) l) with a | a
    · exact (h1.2.1 l a).trans (h2.2.1 l a).symm
    · have := hval l
      simp only [octVec, a, one_ne_zero, if_false] at this
      rcases zmod2_cases (s l) with c | c <;> rcases zmod2_cases (s' l) with d | d <;> simp_all
  subst hss
  rfl

theorem card_even_subsets {α : Type*} [DecidableEq α] (O : Finset α) (hO : O.card = 8) :
    (O.powerset.filter fun T => Even T.card).card = 128 := by
  have h : O.powerset.filter (fun T => Even T.card) =
      ((Finset.range 9).filter Even).biUnion fun k => O.powersetCard k := by
    ext T
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_biUnion, Finset.mem_range,
      Finset.mem_powersetCard]
    constructor
    · rintro ⟨hT, he⟩
      exact ⟨T.card, ⟨by have := Finset.card_le_card hT; omega, he⟩, hT, rfl⟩
    · rintro ⟨k, ⟨_, hk⟩, hT, rfl⟩
      exact ⟨hT, hk⟩
  rw [h, Finset.card_biUnion]
  · simp only [Finset.card_powersetCard, hO]
    decide
  · intro i _ j _ hij
    exact Finset.disjoint_left.2 fun T hi hj =>
      hij ((Finset.mem_powersetCard.1 hi).2.symm.trans (Finset.mem_powersetCard.1 hj).2)

/-- For a word `w` of weight 8, the sign words `s ≤ w` of even weight number `2⁷ = 128`. -/
theorem card_signs (w : Fin 24 → ZMod 2) (hw : wt w = 8) :
    (Finset.univ.filter fun s : Fin 24 → ZMod 2 => (∀ i, w i = 0 → s i = 0) ∧ Even (wt s)).card = 128 := by
  rw [← card_even_subsets (RH.CodeDescent.supp w) hw]
  refine Finset.card_nbij' (fun s => RH.CodeDescent.supp s) (fun T i => if i ∈ T then 1 else 0) ?_ ?_ ?_ ?_
  · intro s hs
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hs
    simp only [Finset.coe_filter, Finset.mem_powerset, Set.mem_setOf_eq]
    refine ⟨fun i hi => ?_, hs.2⟩
    simp only [RH.CodeDescent.supp, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact fun h0 => hi (hs.1 i h0)
  · intro T hT
    simp only [Finset.coe_filter, Finset.mem_powerset, Set.mem_setOf_eq] at hT
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq]
    have hsupp : RH.CodeDescent.supp (fun i => if i ∈ T then (1 : ZMod 2) else 0) = T := by
      ext i
      by_cases h : i ∈ T <;> simp [RH.CodeDescent.supp, h]
    refine ⟨fun i h0 => ?_, ?_⟩
    · have hiT : i ∉ T := fun hi => by
        have := hT.1 hi
        simp [RH.CodeDescent.supp, h0] at this
      simp [hiT]
    · rw [RH.CodeDescent.wt_eq_card_supp, hsupp]
      exact hT.2
  · intro s _
    funext i
    rcases zmod2_cases (s i) with h | h <;> simp [RH.CodeDescent.supp, h]
  · intro T _
    ext i
    by_cases h : i ∈ T <;> simp [RH.CodeDescent.supp, h]

theorem card_oddDom : Fintype.card (Fin 24 × (Fin 12 → ZMod 2)) = 98304 := by
  simp [Fintype.card_prod, Fintype.card_fun, ZMod.card]

theorem card_fourDom : Fintype.card {q : Fin 24 × Fin 24 × Bool × Bool // q.1 < q.2.1} = 1104 := by
  rw [Fintype.card_subtype]
  decide +kernel

theorem card_OctSign : Fintype.card OctSign = 97152 := by
  rw [Fintype.card_subtype, Finset.card_filter, ← Finset.univ_product_univ, Finset.sum_product]
  have inner : ∀ v : Fin 12 → ZMod 2,
      (∑ s : Fin 24 → ZMod 2, if wt (v ᵥ* golayLeech) = 8 ∧ (∀ i, (v ᵥ* golayLeech) i = 0 → s i = 0) ∧
        Even (wt s) then 1 else 0) = if wt (v ᵥ* golayLeech) = 8 then 128 else 0 := fun v => by
    by_cases h : wt (v ᵥ* golayLeech) = 8
    · simp only [h, true_and, if_true]
      rw [← Finset.card_filter]
      exact card_signs _ h
    · simp only [h, false_and, if_false, Finset.sum_const_zero]
  have h759 : (Finset.univ.filter fun v : Fin 12 → ZMod 2 => wt (v ᵥ* golayLeech) = 8).card = 759 := by
    have h := golayLeech_wcount 8
    unfold wcount at h
    rw [h]
    rfl
  rw [Finset.sum_congr rfl fun v _ => inner v, ← Finset.sum_filter, Finset.sum_const, h759, smul_eq_mul]

theorem oddVec_zero_odd (p : Fin 24 × (Fin 12 → ZMod 2)) : ¬ (2 : ℤ) ∣ oddVec p 0 := by
  simp only [oddVec]
  split_ifs <;> decide

theorem fourVec_zero_even (p : {q : Fin 24 × Fin 24 × Bool × Bool // q.1 < q.2.1}) : (2 : ℤ) ∣ fourVec p 0 := by
  simp only [fourVec, Pi.add_apply, Pi.single_apply]
  split_ifs <;> decide

theorem octVec_zero_even (p : OctSign) : (2 : ℤ) ∣ octVec p 0 := by
  simp only [octVec]
  split_ifs <;> decide

theorem octVec_ne_four (p : OctSign) (l : Fin 24) : octVec p l ≠ 4 ∧ octVec p l ≠ -4 := by
  simp only [octVec]
  split_ifs <;> decide

theorem fourVec_at (p : {q : Fin 24 × Fin 24 × Bool × Bool // q.1 < q.2.1}) :
    fourVec p p.1.1 = 4 ∨ fourVec p p.1.1 = -4 := by
  obtain ⟨⟨i, j, a, b⟩, hij⟩ := p
  simp only [fourVec, Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne (ne_of_lt hij), add_zero]
  cases a <;> simp

/-- **`√8 Λ` has 196560 minimal vectors**: `98304` of shape `(∓3, ±1²³)` (one per coordinate and Golay word),
`1104` of shape `(±4², 0²²)`, `97152 = 759 · 128` of shape `(±2⁸, 0¹⁶)` (an octad and an even set of minus signs). -/
theorem leechMin_ncard : leechMin.ncard = 196560 := by
  have heq : leechMin = Set.range oddVec ∪ Set.range fourVec ∪ Set.range octVec := by
    ext x
    constructor
    · intro hx
      rcases leechMin_cases hx with h | h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr h)
      · exact Or.inr h
    · rintro ((⟨p, rfl⟩ | ⟨p, rfl⟩) | ⟨p, rfl⟩)
      exacts [oddVec_mem p, fourVec_mem p, octVec_mem p]
  have d1 : Disjoint (Set.range oddVec) (Set.range fourVec) := by
    rw [Set.disjoint_left]
    rintro x ⟨p, rfl⟩ ⟨q, hq⟩
    exact oddVec_zero_odd p (hq ▸ fourVec_zero_even q)
  have d2 : Disjoint (Set.range oddVec ∪ Set.range fourVec) (Set.range octVec) := by
    rw [Set.disjoint_left]
    rintro x (⟨p, rfl⟩ | ⟨p, rfl⟩) ⟨q, hq⟩
    · exact oddVec_zero_odd p (hq ▸ octVec_zero_even q)
    · have h4 := fourVec_at p
      have h5 := octVec_ne_four q p.1.1
      rw [hq] at h5
      rcases h4 with h | h
      · exact h5.1 h
      · exact h5.2 h
  rw [heq, Set.ncard_union_eq d2, Set.ncard_union_eq d1, Set.ncard_range_of_injective oddVec_injective,
    Set.ncard_range_of_injective fourVec_injective, Set.ncard_range_of_injective octVec_injective,
    Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, card_oddDom, card_fourDom,
    card_OctSign]

theorem leechVec_injective : Function.Injective leechVec := by
  intro x x' h
  have h' := sub_eq_zero.2 h
  by_contra hne
  have hsub : leechVec x - leechVec x' = leechVec (x - x') := by
    unfold leechVec
    rw [← smul_sub]
    congr 1
    ext j
    simp
  rw [hsub] at h'
  exact leechVec_ne_zero (sub_ne_zero.2 hne) h'

/-- **The second shell of `Λ`**: `Λ` has exactly 196560 vectors of norm 4. -/
theorem leech_shell_two : {v : EuclideanSpace ℝ (Fin 24) | v ∈ Λ ∧ ‖v‖ ^ 2 = 4}.ncard = 196560 := by
  have heq : {v : EuclideanSpace ℝ (Fin 24) | v ∈ Λ ∧ ‖v‖ ^ 2 = 4} = leechVec '' leechMin := by
    ext v
    constructor
    · rintro ⟨hv, h4⟩
      obtain ⟨x, hx, rfl⟩ := (mem_Λ_iff v).1 hv
      refine ⟨x, ⟨hx, ?_⟩, rfl⟩
      rw [norm_sq_leechVec] at h4
      have : ((x ⬝ᵥ x : ℤ) : ℝ) = 32 := by linarith
      exact_mod_cast this
    · rintro ⟨x, ⟨hx, h32⟩, rfl⟩
      refine ⟨(mem_Λ_iff _).2 ⟨x, hx, rfl⟩, ?_⟩
      rw [norm_sq_leechVec, h32]
      norm_num
  rw [heq, Set.ncard_image_of_injective _ leechVec_injective, leechMin_ncard]

/-- **The theta series at `q²`**: the 196560 vectors of norm 4 of the ported `Λ` are the `q²` coefficient of the tree's
`Θ_Λ = E₁₂ − (65520/691)Δ` (`RH.LeechLock.leech_coeff_thermo47`). -/
theorem theta_coeff_two :
    (UpperHalfPlane.qExpansion 1 RH.LeechLock.ThetaLeech).coeff 2 =
      (({v : EuclideanSpace ℝ (Fin 24) | v ∈ Λ ∧ ‖v‖ ^ 2 = 4}.ncard : ℕ) : ℂ) := by
  rw [leech_shell_two, RH.LeechLock.leech_coeff_thermo47.2.1]
  norm_num

end RH.LeechLattice
