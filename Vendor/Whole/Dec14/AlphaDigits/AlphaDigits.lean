import Mathlib.NumberTheory.Zsqrtd.Basic
import Vendor.Whole.Dec14.GapSurvival.GapSurvival

/-!
# The α fixed point with its digits, from `B₂(167)`

Tom, 2026-12-14: "Yes, build them". The full α map of Chapter 6 (`06_alpha/chapter.md`), written fresh from the thesis
text and the built tree:
`β ↦ (N_{B₆} − b) + Tr[B(βI − B)⁻¹] + δ`, `B = B₂(167)`, `δ = Σ_{k=1}^{8} c_k/240^k`.

* **§1 The invariants** (Theorem 6.5, lines 1484–1502). From the tree's `B167`: the walk counts `σ_k = Tr B^k`
  (`sigma_values`, `k ≤ 16`), the class number `H = 15` (`classH_eq`), the photon eigenvalue `n_c = 3`
  (`photon_eigen`, `nc_eq`), `N_{B₆} = Tr T₆₄ = 144` (`NB6_eq`, Hecke's recursion at `q = 2`), the golden pair: an
  integer `B`-invariant plane on which `B` acts by `x² + x − 1` (`golden_invariant`, `golden_poly`), its trace `r = −1`
  and `b = |r² − 8| = 7` (`rGolden_eq`, `bFrust_eq`). Framework integers, not read off `B₂(167)`: `S = 5`, `Z_A = 12`
  and the base `240 = |Φ(E₈)|` (`S`, `ZA`, `base240`); `Z_A² = N_{B₆}` holds (`ZA_sq`). The backbone
  `137 = N_{B₆} − b = σ₁σ₃ + 1 = 4·34 + 1` (`backbone`).
* **§2 The corner matrix and the digits** (§6.4.2, §6.4.5, Theorem 6.5 (i)–(ii)). `A`'s columns are the eight corner
  functionals of `g(z) = Σ c_k z^k` on `z, …, z⁸`: `g(±1)`, `g'(±1)`, `Re g(i)`, `Im g(i)` (in `ℤ[i]`) and the two
  mod-3 coefficient sums (`corner`, `cornerA`, `cornerA_mulVec`). The right-hand side is
  `(2^S, σ₁σ₃ + 1 − H, n_c^S, −S^{σ₁}, −(Z_A² + 1), −n_c b², σ₁ b, −S³) = (32, 122, 243, −625, −145, −147, 28, −125)`
  (`rhs_eq`). `det A = −768 = −n_c·2⁸ = −48σ₁²` (`det_cornerA`, by an `LU` certificate), `A c = rhs` for
  `c = (1, −2, 16, −8, −97, 113, 35, −26)` (`digits_solve`), and `c` is the only solution over `ℚ` (from `det A ≠ 0`,
  `digits_unique_rat`) and so over `ℤ` (`digits_unique_int`); also `M A = 768 I` for an integer `M`
  (`leftInv_mul`). The digits are walk-count polynomials (Route 2, lines 988–998: `route_two`). `δ = 22747610304954587
  /5503765708800000000 = g(1/240)`, `0 < δ < 1/200` (`delta_eq`, `delta_eq_gval`, `delta_pos`, `delta_lt`).
* **§3 The full fixed point** (§6.1.1, Theorem 6.5 (iii)). `f(β) = 137 + δ + Σ λ_i/(β − λ_i)` over the spectrum of
  `B₂(167)` (`RH.GapSurvival.spec167`), equal to `(N_{B₆} − b) + Tr[B(βI − B)⁻¹] + δ` (`alphaFull_eq_trace`). It
  maps `[135, 138]` into itself with `K ≤ 5/1936` (`alphaFull_maps`, `alphaFull_lipschitz`); its fixed point is unique
  on `[135, 138]` and on all of `β > 3` (the walk series `Σ σ_k β^{−k}` is strictly decreasing: `resolvent_hasSum`,
  `resolvent_strictAnti`). The enclosure is exact: `f(β) = 137 + δ + Σ_{k≤15} σ_k β^{−k} + T₁₅(β)`,
  `0 ≤ T₁₅(β) ≤ σ₁₆/(β¹⁵(β − 3))` (`alphaFull_lower`, `alphaFull_upper`), evaluated at two rationals by the kernel:
  `137.035999083999997850019 < α⁻¹ < 137.035999083999997850020` (`alpha_fixed_point`, `alpha_theorem`).

No floating point, no fitted number: the digits are the unique solution of `A c = rhs`, every `rhs` entry a named
invariant. Data entered here: the golden plane `goldenV`, the `LU` factors, the left inverse (all checked by the
kernel), and the two window endpoints.
-/

set_option autoImplicit false

namespace RH.AlphaDigits

open Real Matrix
open RH.Thesis.Framework.Brandt (B167)
open RH.GapSurvival (heckeMat spec167 BR P167 Q167 Q_mul_P B167_diag abs_spec167_le spec167_le alphaMap
  alphaMap_lipschitz contraction167_le banach_Icc alpha167 alpha167_eq_trace trace_conj sum_const_fin15
  trace_p6_two abs_term_le)

/-! ## 1. The invariants of `B₂(167)` -/

/-- `σ_k = Tr B₂(167)^k`, the closed `k`-walks of the 2-isogeny graph at 167. -/
def sigma (k : ℕ) : ℤ := (B167 ^ k).trace

/-- **The walk counts `σ₀, …, σ₁₆`**, read off the matrix by the kernel. -/
theorem sigma_values :
    sigma 0 = 15 ∧ sigma 1 = 4 ∧ sigma 2 = 50 ∧ sigma 3 = 34 ∧ sigma 4 = 278 ∧ sigma 5 = 284 ∧
      sigma 6 = 1844 ∧ sigma 7 = 2440 ∧ sigma 8 = 13342 ∧ sigma 9 = 21454 ∧ sigma 10 = 101710 ∧
      sigma 11 = 190513 ∧ sigma 12 = 804644 ∧ sigma 13 = 1697726 ∧ sigma 14 = 6551518 ∧
      sigma 15 = 15148994 ∧ sigma 16 = 54582398 := by
  decide +kernel

theorem sigma_one : sigma 1 = 4 := sigma_values.2.1
theorem sigma_two : sigma 2 = 50 := sigma_values.2.2.1
theorem sigma_three : sigma 3 = 34 := sigma_values.2.2.2.1

/-- `H`: the class number, the number of supersingular classes at 167, the size of `B₂(167)`. -/
def classH : ℤ := Fintype.card (Fin 15)

/-- `H = 15 = σ₀`. -/
theorem classH_eq : classH = 15 ∧ classH = sigma 0 := by
  refine ⟨by simp [classH], ?_⟩
  simp [classH, sigma, Matrix.trace_one]

/-- `n_c`: the photon eigenvalue, the common row sum of `B₂(167)`. -/
def nc : ℤ := ∑ j, B167 0 j

/-- **The photon**: `B₂(167)·𝟏 = n_c·𝟏`. -/
theorem photon_eigen : B167 *ᵥ (fun _ => (1 : ℤ)) = fun _ => nc := by decide +kernel

theorem nc_eq : nc = 3 := by decide +kernel

/-- `N_{B₆} = Tr T₆₄`, `T₆₄ = T_{2⁶}` by Hecke's recursion `T_{2^{k+1}} = B T_{2^k} − 2 T_{2^{k−1}}`. -/
def NB6 : ℤ := (heckeMat (2 : ℤ) B167 6).trace

theorem NB6_eq : NB6 = 144 := trace_p6_two

/-! ### The golden pair

`P(x) = det(xI − B₂(167)) = (x − 3)(x² + x − 1)Q₁₂(x)` (Sage; `Q₁₂` irreducible, not proved here). The golden factor is
seen in the tree's matrix through an integer invariant plane: `v₁ = e₄ − e₆`, `v₂ = B v₁ = e₈ − e₇`, `B v₂ = v₁ − v₂`.
On it `B` acts by `G = [[0, 1], [1, −1]]`, characteristic polynomial `x² + x − 1`, roots `1/φ` and `−φ`. -/

/-- The golden plane, spanned by the two columns. -/
def goldenV : Matrix (Fin 15) (Fin 2) ℤ :=
  !![0, 0; 0, 0; 0, 0; 0, 0; 1, 0; 0, 0; -1, 0; 0, -1; 0, 1; 0, 0; 0, 0; 0, 0; 0, 0; 0, 0; 0, 0]

/-- `B₂(167)` on the golden plane. -/
def goldenG : Matrix (Fin 2) (Fin 2) ℤ := !![0, 1; 1, -1]

/-- **The plane is invariant**: `B V = V G`. -/
theorem golden_invariant : B167 * goldenV = goldenV * goldenG := by decide +kernel

/-- The two columns are independent (a nonzero `2 × 2` minor). -/
theorem golden_independent : goldenV 4 0 * goldenV 7 1 - goldenV 4 1 * goldenV 7 0 ≠ 0 := by decide

/-- **`B` acts by `x² + x − 1`**: `G² + G − 1 = 0`, and `(B² + B − 1) V = 0`. -/
theorem golden_poly : goldenG ^ 2 + goldenG - 1 = 0 ∧ (B167 ^ 2 + B167 - 1) * goldenV = 0 := by
  constructor <;> decide +kernel

/-- `r`: the trace of the golden pair, `1/φ + (−φ)`. -/
def rGolden : ℤ := goldenG.trace

/-- `b = |r² − 8|` (Theorem 6.5; §6.2.3: `r² − 8` is the auxiliary discriminant of `μ² − rμ + 2`). -/
def bFrust : ℤ := |rGolden ^ 2 - 8|

theorem goldenG_det : goldenG.det = -1 := by
  rw [Matrix.det_fin_two]; decide

theorem rGolden_eq : rGolden = -1 := by decide

theorem bFrust_eq : bFrust = 7 := by decide

/-! ### Framework integers

Theorem 6.5 (lines 1486–1487): "`n_c = 3` the photon eigenvalue, and `S = 5`, `Z_A = 12` (Chapters 4–5)"; line 1542:
"its inputs are `B₂(167)`, the framework constants `S`, `n_c`, `Z_A`, and the corner matrix"; line 50: "Every input is
read off `B₂(167)` except the base `240 = |Φ(E₈)|`". So `S`, `Z_A` and `240` are definitions here, not derived. -/

/-- `S = 5`, the framework integer (Chapter 4, line 284). -/
def S : ℕ := 5

/-- `Z_A = 12`, the FCC kissing number (Chapter 4, line 7446). -/
def ZA : ℤ := 12

/-- The base `240 = |Φ(E₈)|`, the `E₈` root count (§6.4.1). -/
def base240 : ℕ := 240

/-- `Z_A² = N_{B₆} = Tr T₆₄ = 144`: the one `Z_A` enters the right-hand side through is a `B₂(167)` invariant. -/
theorem ZA_sq : ZA ^ 2 = NB6 := by rw [NB6_eq]; rfl

/-- Two facts the thesis quotes about `S` (Chapter 4, lines 7352–7353), stated, not used to define it: the
discriminant of the golden factor is `r² − 4 det G = 5`, and `n_c² + σ₁² = S²`. -/
theorem S_facts : rGolden ^ 2 - 4 * goldenG.det = S ∧ nc ^ 2 + sigma 1 ^ 2 = (S : ℤ) ^ 2 := by
  rw [rGolden_eq, goldenG_det, nc_eq, sigma_one]; decide

/-- **The backbone**: `N_{B₆} − b = 144 − 7 = 137 = σ₁σ₃ + 1 = 4·34 + 1`, and `σ₁σ₃ + 1 − H = 122`. -/
theorem backbone : NB6 - bFrust = 137 ∧ sigma 1 * sigma 3 + 1 = 137 ∧ sigma 1 = 4 ∧ sigma 3 = 34 ∧
    sigma 1 * sigma 3 + 1 - classH = 122 := by
  rw [NB6_eq, bFrust_eq, sigma_one, sigma_three, classH_eq.1]; decide

/-- **The right-hand side**, eight named invariants:
`(2^S, σ₁σ₃ + 1 − H, n_c^S, −S^{σ₁}, −(Z_A² + 1), −n_c b², σ₁ b, −S³)`. -/
def rhs : Fin 8 → ℤ :=
  ![2 ^ S, sigma 1 * sigma 3 + 1 - classH, nc ^ S, -(S : ℤ) ^ (sigma 1).toNat, -(ZA ^ 2 + 1), -nc * bFrust ^ 2,
    sigma 1 * bFrust, -(S : ℤ) ^ 3]

theorem rhs_eq : rhs = ![32, 122, 243, -625, -145, -147, 28, -125] := by decide +kernel

/-- The slot `−(Z_A² + 1)` is `−(N_{B₆} + 1) = −(Tr T₆₄ + 1)`, and `σ₁σ₃ + 1 − H = g(−1) = 137 − H` (§6.4.2's table). -/
theorem rhs_slots : rhs 4 = -(NB6 + 1) ∧ rhs 1 = (NB6 - bFrust) - classH := by
  rw [rhs_eq, NB6_eq, bFrust_eq, classH_eq.1]; decide

/-! ## 2. The corner matrix and the digits -/

section Corner

variable {R : Type*} [CommRing R]

/-- The digit polynomial `g(z) = Σ_{k=1}^{8} c_k z^k`. -/
def gval (c : Fin 8 → R) (z : R) : R := ∑ k : Fin 8, c k * z ^ (k.val + 1)

/-- Its derivative `g'(z) = Σ_{k=1}^{8} k c_k z^{k−1}`. -/
def gder (c : Fin 8 → R) (z : R) : R := ∑ k : Fin 8, ((k.val + 1 : ℕ) : R) * c k * z ^ k.val

/-- The mod-3 coefficient sum `Σ_{k ≡ j (mod 3)} c_k`. -/
def mod3 (c : Fin 8 → R) (j : ℕ) : R := ∑ k : Fin 8, if (k.val + 1) % 3 = j then c k else 0

end Corner

/-- The time corner `i ∈ ℤ[i]`. -/
def gi : ℤ√(-1) := ⟨0, 1⟩

/-- **The eight corner functionals**, in the order of the right-hand side: `g(1)`, `g(−1)`, `g'(1)`, `g'(−1)`,
`Re g(i)`, `Im g(i)`, and the mod-3 sums over `k ≡ 1` and `k ≡ 2`. -/
def corner (c : Fin 8 → ℤ) : Fin 8 → ℤ :=
  ![gval c 1, gval c (-1), gder c 1, gder c (-1), (gval (fun k => (c k : ℤ√(-1))) gi).re,
    (gval (fun k => (c k : ℤ√(-1))) gi).im, mod3 c 1, mod3 c 2]

/-- **The corner matrix `A`**: column `k` is the corner functionals applied to `z^k`. -/
def cornerA : Matrix (Fin 8) (Fin 8) ℤ := Matrix.of fun i k => corner (Pi.single k 1) i

theorem cornerA_eq : cornerA = !![1, 1, 1, 1, 1, 1, 1, 1;
    -1, 1, -1, 1, -1, 1, -1, 1;
    1, 2, 3, 4, 5, 6, 7, 8;
    1, -2, 3, -4, 5, -6, 7, -8;
    0, -1, 0, 1, 0, -1, 0, 1;
    1, 0, -1, 0, 1, 0, -1, 0;
    1, 0, 0, 1, 0, 0, 1, 0;
    0, 1, 0, 0, 1, 0, 0, 1] := by
  decide +kernel

theorem gi_pows : gi ^ 1 = ⟨0, 1⟩ ∧ gi ^ 2 = ⟨-1, 0⟩ ∧ gi ^ 3 = ⟨0, -1⟩ ∧ gi ^ 4 = ⟨1, 0⟩ ∧ gi ^ 5 = ⟨0, 1⟩ ∧
    gi ^ 6 = ⟨-1, 0⟩ ∧ gi ^ 7 = ⟨0, -1⟩ ∧ gi ^ 8 = ⟨1, 0⟩ := by
  decide +kernel

/-- **`A` is the corner map**: `A c` is the eight corner functionals of `g(z) = Σ c_k z^k`. -/
theorem cornerA_mulVec (c : Fin 8 → ℤ) : cornerA *ᵥ c = corner c := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := gi_pows
  rw [cornerA_eq]
  ext i
  fin_cases i <;>
    simp [corner, gval, gder, mod3, mulVec, dotProduct, Fin.sum_univ_eight, h1, h2, h3, h4, h5, h6, h7, h8]

/-- The `LU` factors of `A` with its rows `5` and `6` exchanged (Sage's partial pivoting). -/
def Lcert : Matrix (Fin 8) (Fin 8) ℚ :=
  !![1, 0, 0, 0, 0, 0, 0, 0;
    -1, 1, 0, 0, 0, 0, 0, 0;
    1, 1/2, 1, 0, 0, 0, 0, 0;
    1, -3/2, 1, 1, 0, 0, 0, 0;
    1, -1/2, -1, -1/2, 1, 0, 0, 0;
    0, -1/2, 0, -1/2, 0, 1, 0, 0;
    1, -1/2, -1/2, -1/2, 1/4, 1/2, 1, 0;
    0, 1/2, 0, 1/4, 1/4, -1/4, -1/2, 1]

def Ucert : Matrix (Fin 8) (Fin 8) ℚ :=
  !![1, 1, 1, 1, 1, 1, 1, 1;
    0, 2, 0, 2, 0, 2, 0, 2;
    0, 0, 2, 2, 4, 4, 6, 6;
    0, 0, 0, -4, 0, -8, 0, -12;
    0, 0, 0, 0, 4, 0, 4, 0;
    0, 0, 0, 0, 0, -4, 0, -4;
    0, 0, 0, 0, 0, 0, 2, -1;
    0, 0, 0, 0, 0, 0, 0, 3/2]

theorem cornerA_LU :
    (cornerA.map (Int.cast : ℤ → ℚ)).submatrix (Equiv.swap (4 : Fin 8) 5) id = Lcert * Ucert := by
  rw [cornerA_eq]; decide +kernel

theorem Lcert_lower : Lcert.IsLowerTriangular := by
  have h : ∀ i j : Fin 8, i < j → Lcert i j = 0 := by
    intro i j; fin_cases i <;> fin_cases j <;> simp [Lcert]
  intro i j hij
  exact h i j (by simpa using hij)

theorem Ucert_upper : Ucert.IsUpperTriangular := by
  have h : ∀ i j : Fin 8, j < i → Ucert i j = 0 := by
    intro i j; fin_cases i <;> fin_cases j <;> simp [Ucert]
  intro i j hij
  exact h i j hij

theorem cornerA_map_det : (cornerA.map (Int.cast : ℤ → ℚ)).det = ((cornerA.det : ℤ) : ℚ) :=
  (RingHom.map_det (Int.castRingHom ℚ) cornerA).symm

/-- **`det A = −768 = −n_c·2⁸ = −48σ₁²`** (§6.4.2, Theorem 6.5 (i)). -/
theorem det_cornerA : cornerA.det = -768 ∧ (-768 : ℤ) = -nc * 2 ^ 8 ∧ (-768 : ℤ) = -48 * sigma 1 ^ 2 := by
  refine ⟨?_, by rw [nc_eq]; norm_num, by rw [sigma_one]; norm_num⟩
  have hL : Lcert.det = 1 := by
    rw [det_of_isLowerTriangular _ Lcert_lower]; simp [Fin.prod_univ_eight, Lcert]
  have hU : Ucert.det = 768 := by
    rw [det_of_isUpperTriangular Ucert_upper]; simp [Fin.prod_univ_eight, Ucert]; norm_num
  have hp := Matrix.det_permute (Equiv.swap (4 : Fin 8) 5) (cornerA.map (Int.cast : ℤ → ℚ))
  rw [cornerA_LU, det_mul, hL, hU, Equiv.Perm.sign_swap (by decide), cornerA_map_det] at hp
  simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one] at hp
  have : ((cornerA.det : ℤ) : ℚ) = -768 := by linarith
  exact_mod_cast this

/-- **The digits** `c = (1, −2, 16, −8, −97, 113, 35, −26)`. -/
def digits : Fin 8 → ℤ := ![1, -2, 16, -8, -97, 113, 35, -26]

/-- **`A c = rhs`**. -/
theorem digits_solve : cornerA *ᵥ digits = rhs := by
  rw [cornerA_eq, rhs_eq]; decide +kernel

/-- The same, read as the corner values of `g(z) = Σ c_k z^k`: `g(1) = 32`, `g(−1) = 122`, `g'(1) = 243`,
`g'(−1) = −625`, `Re g(i) = −145`, `Im g(i) = −147`, mod-3 sums `28`, `−125`. -/
theorem digits_corner : corner digits = rhs := by rw [← cornerA_mulVec, digits_solve]

/-- **Uniqueness over `ℚ`, from `det A ≠ 0`**: `c` is the only rational solution of `A x = rhs`. -/
theorem digits_unique_rat (x : Fin 8 → ℚ) (hx : cornerA.map (Int.cast : ℤ → ℚ) *ᵥ x = fun i => (rhs i : ℚ)) :
    x = fun i => (digits i : ℚ) := by
  have hdet : (cornerA.map (Int.cast : ℤ → ℚ)).det ≠ 0 := by
    rw [cornerA_map_det, det_cornerA.1]; norm_num
  have hU : IsUnit (cornerA.map (Int.cast : ℤ → ℚ)) :=
    (Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hdet)
  refine Matrix.mulVec_injective_iff_isUnit.2 hU ?_
  rw [hx]
  funext i
  have h := congrFun digits_solve i
  simp only [mulVec, dotProduct, Matrix.map_apply] at h ⊢
  exact_mod_cast h.symm

/-- **Uniqueness over `ℤ`**: `c` is the only integer solution. -/
theorem digits_unique_int (x : Fin 8 → ℤ) (hx : cornerA *ᵥ x = rhs) : x = digits := by
  have h := digits_unique_rat (fun i => (x i : ℚ)) (by
    funext i
    have h := congrFun hx i
    simp only [mulVec, dotProduct, Matrix.map_apply] at h ⊢
    exact_mod_cast h)
  funext i
  exact_mod_cast congrFun h i

theorem digits_existsUnique : ∃! x : Fin 8 → ℤ, cornerA *ᵥ x = rhs :=
  ⟨digits, digits_solve, digits_unique_int⟩

/-- The integer left inverse `M = 768 A⁻¹` (§6.4.5). -/
def leftInv : Matrix (Fin 8) (Fin 8) ℤ :=
  !![-96, -480, -32, -96, -192, 0, 512, 256;
    96, 96, -64, 0, -192, -192, 256, 512;
    672, -96, -64, 0, 192, -192, -512, -256;
    576, 576, -32, 96, 384, 192, -256, -512;
    288, 288, 32, 96, 192, 384, -512, -256;
    96, 96, 64, 0, -192, 192, -256, -512;
    -480, -96, 64, 0, -192, -192, 512, 256;
    -384, -384, 32, -96, 0, -192, 256, 512]

/-- **`M A = 768 I`**, and `M rhs = 768 c`: a second certificate of uniqueness, with no determinant. -/
theorem leftInv_mul : leftInv * cornerA = (768 : ℤ) • (1 : Matrix (Fin 8) (Fin 8) ℤ) ∧
    leftInv *ᵥ rhs = (768 : ℤ) • digits := by
  rw [cornerA_eq, rhs_eq]; constructor <;> decide +kernel

/-- **`δ = Σ_{k=1}^{8} c_k/240^k`**. -/
def delta : ℚ := ∑ k : Fin 8, (digits k : ℚ) / (base240 : ℚ) ^ (k.val + 1)

/-- **`δ = 22747610304954587/5503765708800000000`** (Theorem 6.5 (ii)). -/
theorem delta_eq : delta = 22747610304954587 / 5503765708800000000 := by decide +kernel

/-- `δ = g(1/240)` (§6.4.1). -/
theorem delta_eq_gval : delta = gval (fun k => (digits k : ℚ)) (1 / 240) := by
  unfold delta gval base240
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [_root_.one_div_pow, mul_one_div, Nat.cast_ofNat]

theorem delta_pos : 0 < delta := by rw [delta_eq]; norm_num

theorem delta_lt : delta < 1 / 200 := by rw [delta_eq]; norm_num

/-! ### Route 2: each digit a walk-count polynomial (lines 988–998) -/

/-- `σ₁^{(b)} = σ₁ − n_c − r`: the trace of `B₂(167)` off the photon and the golden pair, i.e. on the factor `Q₁₂`
(orbit b, the newform `167.2.a.b`). -/
def sigma1b : ℤ := sigma 1 - nc - rGolden

/-- `L₈ = Tr G⁸ = (1/φ)⁸ + φ⁸`, the golden pair's eighth power sum, the eighth Lucas number. -/
def L8 : ℤ := (goldenG ^ 8).trace

theorem sigma1b_eq : sigma1b = 2 := by decide +kernel

theorem L8_eq : L8 = 47 := by decide +kernel

/-- **Route 2**: `c₁ = σ₁^{(b)}/2`, `c₂ = −σ₁^{(b)}`, `c₃ = σ₁²`, `c₄ = −σ₁σ₁^{(b)}`, `c₅ = −(σ₂ + L₈)`,
`c₆ = σ₁σ₃ + 1 − 2e₁σ₁`, `c₇ = S b`, `c₈ = −σ₁^{(b)}(e₁σ₁ + 1)`, with `e₁ = n_c` the Eisenstein eigenvalue. -/
theorem route_two : digits = ![sigma1b / 2, -sigma1b, sigma 1 ^ 2, -(sigma 1 * sigma1b), -(sigma 2 + L8),
    sigma 1 * sigma 3 + 1 - 2 * nc * sigma 1, (S : ℤ) * bFrust, -(sigma1b * (nc * sigma 1 + 1))] := by
  decide +kernel

/-- **The digit sums** (§6.4.2–6.4.3): `Σ c_k = 32` (even) and `Σ c_k² = 24404`, so `c ∈ D₈ ⊂ E₈`; the even-index sum
`77` and the odd-index sum `−45` give `137 = H + 77 + 45`. -/
theorem digit_sums : ∑ k, digits k = 32 ∧ ∑ k, digits k ^ 2 = 24404 ∧
    digits 1 + digits 3 + digits 5 + digits 7 = 77 ∧ digits 0 + digits 2 + digits 4 + digits 6 = -45 ∧
    classH + 77 + 45 = 137 := by
  decide +kernel

/-! ## 3. The full fixed point

`f(β) = 137 + δ + Σ_i λ_i/(β − λ_i)`, the 15 real eigenvalues `λ_i = spec167 i` of `B₂(167)` (`RH.GapSurvival`,
through its mass-symmetrisation). For `β > 3` it is `(N_{B₆} − b) + Tr[B(βI − B)⁻¹] + δ`. The enclosure uses the walk
series: `λ/(β − λ) = Σ_{k=1}^{N} (λ/β)^k + λ^{N+1}/(β^N(β − λ))`, summed over the spectrum with `Σ_i λ_i^k = σ_k`, and
for odd `N` the remainder lies in `[0, σ_{N+1}/(β^N(β − 3))]`. -/

section Fixed

/-- **The α map with its digits**: `f(β) = 137 + δ + Σ_i λ_i/(β − λ_i)`. -/
noncomputable def alphaFull (β : ℝ) : ℝ := alphaMap (137 + (delta : ℝ)) spec167 β

theorem alphaFull_eq (β : ℝ) : alphaFull β = alpha167 β + delta := by
  unfold alphaFull alpha167 alphaMap; ring

/-- **It is Chapter 6's map**: for `β > 3`, `f(β) = (N_{B₆} − b) + Tr[B(βI − B)⁻¹] + δ`. -/
theorem alphaFull_eq_trace {β : ℝ} (hβ : 3 < β) :
    alphaFull β = ((NB6 - bFrust : ℤ) : ℝ) + (BR * (β • (1 : Matrix (Fin 15) (Fin 15) ℝ) - BR)⁻¹).trace + delta := by
  rw [alphaFull_eq, alpha167_eq_trace hβ, backbone.1]; push_cast; ring

theorem delta_pos_real : (0 : ℝ) < delta := by exact_mod_cast delta_pos

theorem delta_lt_real : (delta : ℝ) < 1 / 200 := by
  have h : ((delta : ℚ) : ℝ) < ((1 / 200 : ℚ) : ℝ) := Rat.cast_lt.2 delta_lt
  simpa using h

theorem abs_resolvent_le {β : ℝ} (hβ : 135 ≤ β) : |∑ i, spec167 i / (β - spec167 i)| ≤ 15 * (3 / 132) :=
  (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum fun i _ => abs_term_le (abs_spec167_le i) hβ).trans (sum_const_fin15 _).le)

/-- **`f` maps `[135, 138]` into itself**: `|Tr[B(βI − B)⁻¹]| ≤ 45/132` and `0 < δ < 1/200`. -/
theorem alphaFull_maps (β : ℝ) (hβ : β ∈ Set.Icc (135 : ℝ) 138) : alphaFull β ∈ Set.Icc (135 : ℝ) 138 := by
  have h := abs_le.1 (abs_resolvent_le hβ.1)
  have h0 := delta_pos_real
  have h1 := delta_lt_real
  unfold alphaFull alphaMap
  constructor <;> linarith [h.1, h.2]

/-- **`f` contracts on `[135, ∞)`** with `K ≤ 5/1936` (the digits shift `f` by a constant). -/
theorem alphaFull_lipschitz {x y : ℝ} (hx : 135 ≤ x) (hy : 135 ≤ y) :
    |alphaFull x - alphaFull y| ≤ 5 / 1936 * |x - y| :=
  (alphaMap_lipschitz _ spec167 (fun i => by linarith [spec167_le i]) hx hy).trans
    (mul_le_mul_of_nonneg_right contraction167_le (abs_nonneg _))

/-! ### The walk series -/

theorem BR_pow (k : ℕ) : BR ^ k = P167 * diagonal (fun i => spec167 i ^ k) * Q167 := by
  have hPQ : P167 * Q167 = 1 := mul_eq_one_comm.1 Q_mul_P
  induction k with
  | zero => simp [hPQ]
  | succ k ih =>
    rw [pow_succ, ih, B167_diag]
    have e : P167 * diagonal (fun i => spec167 i ^ k) * Q167 * (P167 * diagonal spec167 * Q167)
        = P167 * (diagonal (fun i => spec167 i ^ k) * diagonal spec167) * Q167 := by
      simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Q167 P167, Q_mul_P, Matrix.one_mul]
    rw [e, diagonal_mul_diagonal]
    congr 2

/-- **The power sums of the spectrum are the walk counts**: `Σ_i λ_i^k = σ_k = Tr B₂(167)^k`. -/
theorem sum_pow_spec167 (k : ℕ) : ∑ i, spec167 i ^ k = (sigma k : ℝ) := by
  have h1 : (BR ^ k).trace = ∑ i, spec167 i ^ k := by
    rw [BR_pow, trace_conj _ _ _ Q_mul_P, Matrix.trace_diagonal]
  have h2 : (BR ^ k).trace = (sigma k : ℝ) := by
    have : BR ^ k = (B167 ^ k).map (Int.castRingHom ℝ) := (Matrix.map_pow B167 (Int.castRingHom ℝ) k).symm
    rw [this]
    simp [sigma, Matrix.trace, Matrix.diag]
  rw [← h1, h2]

/-- `λ/(β − λ) = Σ_{k=1}^{N} (λ/β)^k + (λ/β)^N · λ/(β − λ)`. -/
theorem geom_split {lam β : ℝ} (hβ : β ≠ 0) (hl : β - lam ≠ 0) (N : ℕ) :
    lam / (β - lam) = ∑ k ∈ Finset.range N, (lam / β) ^ (k + 1) + (lam / β) ^ N * (lam / (β - lam)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, add_assoc]
    conv_lhs => rw [ih]
    congr 1
    rw [pow_succ]
    field_simp
    ring

/-- For odd `N` the remainder `λ^{N+1}/(β^N(β − λ))` lies in `[0, λ^{N+1}/(β^N(β − 3))]`. -/
theorem tail_term {lam β : ℝ} (hl : |lam| ≤ 3) (hβ : 3 < β) {N : ℕ} (hN : Odd N) :
    0 ≤ (lam / β) ^ N * (lam / (β - lam)) ∧
      (lam / β) ^ N * (lam / (β - lam)) ≤ lam ^ (N + 1) / (β ^ N * (β - 3)) := by
  have h1 : lam ≤ 3 := (le_abs_self _).trans hl
  have hb : 0 < β := by linarith
  have hbl : 0 < β - lam := by linarith
  have hb3 : 0 < β - 3 := by linarith
  have e : (lam / β) ^ N * (lam / (β - lam)) = lam ^ (N + 1) / (β ^ N * (β - lam)) := by
    rw [div_pow, div_mul_div_comm, pow_succ]
  have hev : 0 ≤ lam ^ (N + 1) := hN.add_one.pow_nonneg lam
  rw [e]
  exact ⟨div_nonneg hev (by positivity),
    div_le_div_of_nonneg_left hev (by positivity) (mul_le_mul_of_nonneg_left (by linarith) (by positivity))⟩

/-- **The walk-series expansion of `f`**: `f(β) = 137 + δ + Σ_{k=1}^{N} σ_k/β^k + T_N(β)`. -/
theorem alphaFull_expand {β : ℝ} (hβ : 3 < β) (N : ℕ) :
    alphaFull β = 137 + delta + ∑ k ∈ Finset.range N, (sigma (k + 1) : ℝ) / β ^ (k + 1) +
      ∑ i, (spec167 i / β) ^ N * (spec167 i / (β - spec167 i)) := by
  have hβ0 : β ≠ 0 := by linarith
  unfold alphaFull alphaMap
  rw [Finset.sum_congr rfl fun i _ => geom_split (lam := spec167 i) hβ0 (by linarith [spec167_le i]) N,
    Finset.sum_add_distrib, Finset.sum_comm]
  have : ∀ k : ℕ, ∑ i, (spec167 i / β) ^ (k + 1) = (sigma (k + 1) : ℝ) / β ^ (k + 1) := fun k => by
    rw [← sum_pow_spec167, Finset.sum_div]; exact Finset.sum_congr rfl fun i _ => div_pow _ _ _
  simp only [this]; ring

theorem alphaFull_lower {β : ℝ} (hβ : 3 < β) {N : ℕ} (hN : Odd N) :
    137 + delta + ∑ k ∈ Finset.range N, (sigma (k + 1) : ℝ) / β ^ (k + 1) ≤ alphaFull β := by
  rw [alphaFull_expand hβ N]
  have : 0 ≤ ∑ i, (spec167 i / β) ^ N * (spec167 i / (β - spec167 i)) :=
    Finset.sum_nonneg fun i _ => (tail_term (abs_spec167_le i) hβ hN).1
  linarith

theorem alphaFull_upper {β : ℝ} (hβ : 3 < β) {N : ℕ} (hN : Odd N) :
    alphaFull β ≤ 137 + delta + ∑ k ∈ Finset.range N, (sigma (k + 1) : ℝ) / β ^ (k + 1) +
      (sigma (N + 1) : ℝ) / (β ^ N * (β - 3)) := by
  rw [alphaFull_expand hβ N]
  have : ∑ i, (spec167 i / β) ^ N * (spec167 i / (β - spec167 i)) ≤ (sigma (N + 1) : ℝ) / (β ^ N * (β - 3)) :=
    calc _ ≤ ∑ i, spec167 i ^ (N + 1) / (β ^ N * (β - 3)) :=
          Finset.sum_le_sum fun i _ => (tail_term (abs_spec167_le i) hβ hN).2
      _ = _ := by rw [← Finset.sum_div, sum_pow_spec167]
  linarith

/-! ### The kernel-checked window -/

/-- The truncated walk series at a rational point: `137 + δ + Σ_{k=1}^{N} σ_k/β^k`. -/
def walkTrunc (β : ℚ) (N : ℕ) : ℚ := 137 + delta + ∑ k ∈ Finset.range N, (sigma (k + 1) : ℚ) / β ^ (k + 1)

/-- The lower end of the window, `137.035999083999997850019`. -/
def winLo : ℚ := 137035999083999997850019 / 10 ^ 21

/-- The upper end of the window, `137.035999083999997850020`. -/
def winHi : ℚ := 137035999083999997850020 / 10 ^ 21

/-- **The sign certificate, lower end**: `f(β_lo) − β_lo ≥ 137 + δ + Σ_{k ≤ 15} σ_k β_lo^{−k} − β_lo > 0`. -/
theorem lo_cert : winLo < walkTrunc winLo 15 := by decide +kernel

/-- **The sign certificate, upper end**: `f(β_hi) − β_hi ≤ 137 + δ + Σ_{k ≤ 15} σ_k β_hi^{−k} + σ₁₆/(β_hi¹⁵(β_hi − 3))
− β_hi < 0`. -/
theorem hi_cert : walkTrunc winHi 15 + (sigma 16 : ℚ) / (winHi ^ 15 * (winHi - 3)) < winHi := by decide +kernel

theorem walkTrunc_cast (β : ℚ) (N : ℕ) :
    ((walkTrunc β N : ℚ) : ℝ) = 137 + (delta : ℝ) + ∑ k ∈ Finset.range N, (sigma (k + 1) : ℝ) / (β : ℝ) ^ (k + 1) := by
  simp [walkTrunc]

theorem winLo_gt : (135 : ℝ) < winLo := by
  have : (135 : ℚ) < winLo := by decide +kernel
  exact_mod_cast this

theorem winHi_gt : (135 : ℝ) < winHi := by
  have : (135 : ℚ) < winHi := by decide +kernel
  exact_mod_cast this

theorem lo_lt_alphaFull : (winLo : ℝ) < alphaFull winLo := by
  have h := alphaFull_lower (β := winLo) (by linarith [winLo_gt]) (N := 15) (by decide)
  have hc : ((winLo : ℚ) : ℝ) < ((walkTrunc winLo 15 : ℚ) : ℝ) := by exact_mod_cast lo_cert
  rw [walkTrunc_cast] at hc
  linarith

theorem alphaFull_lt_hi : alphaFull winHi < winHi := by
  have h := alphaFull_upper (β := winHi) (by linarith [winHi_gt]) (N := 15) (by decide)
  have hc : (((walkTrunc winHi 15 + (sigma 16 : ℚ) / (winHi ^ 15 * (winHi - 3)) : ℚ)) : ℝ) < ((winHi : ℚ) : ℝ) := by
    exact_mod_cast hi_cert
  push_cast at hc
  rw [walkTrunc_cast] at hc
  linarith

/-- A fixed point above a point the map pushes up lies above it (contraction). -/
theorem fixed_gt {a β : ℝ} (ha : 135 ≤ a) (hβ : 135 ≤ β) (hfix : alphaFull β = β) (hfa : a < alphaFull a) :
    a < β := by
  by_contra h
  replace h := not_lt.1 h
  have hl := alphaFull_lipschitz ha hβ
  rw [hfix, abs_of_nonneg (by linarith : (0 : ℝ) ≤ a - β)] at hl
  have := le_abs_self (alphaFull a - β)
  linarith

/-- A fixed point below a point the map pushes down lies below it (contraction). -/
theorem fixed_lt {b β : ℝ} (hb : 135 ≤ b) (hβ : 135 ≤ β) (hfix : alphaFull β = β) (hfb : alphaFull b < b) :
    β < b := by
  by_contra h
  replace h := not_lt.1 h
  have hl := alphaFull_lipschitz hβ hb
  rw [hfix, abs_of_nonneg (by linarith : (0 : ℝ) ≤ β - b)] at hl
  have := le_abs_self (β - alphaFull b)
  linarith

/-! ### Uniqueness on all of `β > 3`: the walk series is strictly decreasing -/

theorem B167_nonneg (i j : Fin 15) : 0 ≤ B167 i j := by
  have h : ∀ p : Fin 15 × Fin 15, 0 ≤ B167 p.1 p.2 := by decide +kernel
  exact h (i, j)

theorem pow_entries_nonneg (k : ℕ) : ∀ i j, 0 ≤ (B167 ^ k) i j := by
  induction k with
  | zero => intro i j; rw [pow_zero, Matrix.one_apply]; split_ifs <;> norm_num
  | succ k ih =>
    intro i j
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg fun l _ => mul_nonneg (ih i l) (B167_nonneg l j)

/-- `σ_k ≥ 0`: `B₂(167)` has nonnegative entries. -/
theorem sigma_nonneg (k : ℕ) : 0 ≤ sigma k := by
  unfold sigma Matrix.trace
  exact Finset.sum_nonneg fun i _ => pow_entries_nonneg k i i

/-- **The resolvent is the walk series**: for `β > 3`, `Σ_i λ_i/(β − λ_i) = Σ_{k ≥ 1} σ_k/β^k`. -/
theorem resolvent_hasSum {β : ℝ} (hβ : 3 < β) :
    HasSum (fun n : ℕ => (sigma (n + 1) : ℝ) / β ^ (n + 1)) (∑ i, spec167 i / (β - spec167 i)) := by
  have hb : 0 < β := by linarith
  have hi : ∀ i ∈ (Finset.univ : Finset (Fin 15)),
      HasSum (fun n : ℕ => (spec167 i / β) ^ (n + 1)) (spec167 i / (β - spec167 i)) := by
    intro i _
    have hr : |spec167 i / β| < 1 := by
      rw [abs_div, abs_of_pos hb, div_lt_one hb]; linarith [abs_spec167_le i]
    have h := (hasSum_geometric_of_abs_lt_one hr).mul_left (spec167 i / β)
    have hne : β - spec167 i ≠ 0 := by linarith [spec167_le i]
    have e1 : (fun n : ℕ => (spec167 i / β) ^ (n + 1)) = fun n => spec167 i / β * (spec167 i / β) ^ n := by
      funext n; rw [pow_succ']
    have e2 : spec167 i / (β - spec167 i) = spec167 i / β * (1 - spec167 i / β)⁻¹ := by
      rw [one_sub_div hb.ne', inv_div, div_mul_div_comm, mul_comm β, mul_div_mul_right _ _ hb.ne']
    rw [e1, e2]
    exact h
  have e : (fun n : ℕ => (sigma (n + 1) : ℝ) / β ^ (n + 1)) = fun n => ∑ i, (spec167 i / β) ^ (n + 1) := by
    funext n
    rw [← sum_pow_spec167, Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => (div_pow _ _ _).symm
  rw [e]
  exact hasSum_sum hi

/-- **The walk series is strictly decreasing on `(3, ∞)`** (`σ_k ≥ 0`, `σ₁ = 4 > 0`). -/
theorem resolvent_strictAnti {x y : ℝ} (hx : 3 < x) (hxy : x < y) :
    ∑ i, spec167 i / (y - spec167 i) < ∑ i, spec167 i / (x - spec167 i) := by
  have hx0 : 0 < x := by linarith
  refine hasSum_lt (f := fun n : ℕ => (sigma (n + 1) : ℝ) / y ^ (n + 1))
    (g := fun n : ℕ => (sigma (n + 1) : ℝ) / x ^ (n + 1)) (i := 0) ?_ ?_ (resolvent_hasSum (by linarith))
    (resolvent_hasSum hx)
  · intro n
    exact div_le_div_of_nonneg_left (Int.cast_nonneg (sigma_nonneg _)) (by positivity)
      (pow_le_pow_left₀ hx0.le hxy.le _)
  · simp only [zero_add, pow_one, sigma_one]
    push_cast
    exact div_lt_div_of_pos_left (by norm_num) hx0 hxy

/-- **At most one fixed point with `β > 3`.** -/
theorem fixed_unique {x y : ℝ} (hx : 3 < x) (hy : 3 < y) (hfx : alphaFull x = x) (hfy : alphaFull y = y) :
    x = y := by
  unfold alphaFull alphaMap at hfx hfy
  rcases lt_trichotomy x y with h | h | h
  · have := resolvent_strictAnti hx h; linarith
  · exact h
  · have := resolvent_strictAnti hy h; linarith

/-! ### The theorem -/

/-- **The α fixed point with its digits.** `f(β) = (N_{B₆} − b) + Tr[B₂(167)(βI − B₂(167))⁻¹] + δ` has exactly one
fixed point `β*` in `[135, 138]`, reached by iteration from every start there; it is the only fixed point with
`β > 3`; and `137.035999083999997850019 < β* < 137.035999083999997850020`. -/
theorem alpha_fixed_point :
    ∃ β : ℝ, β ∈ Set.Icc (135 : ℝ) 138 ∧ alphaFull β = β ∧
      (∀ y : ℝ, 3 < y → alphaFull y = y → y = β) ∧
      (∀ y ∈ Set.Icc (135 : ℝ) 138, Filter.Tendsto (fun n => alphaFull^[n] y) Filter.atTop (nhds β)) ∧
      β = ((NB6 - bFrust : ℤ) : ℝ) + (BR * (β • (1 : Matrix (Fin 15) (Fin 15) ℝ) - BR)⁻¹).trace + delta ∧
      (winLo : ℝ) < β ∧ β < winHi := by
  obtain ⟨β, hβ, hfix, -, hconv⟩ := banach_Icc (f := alphaFull) (a := 135) (b := 138) (K := 5 / 1936)
    (by norm_num) alphaFull_maps (by norm_num) fun x hx y hy => alphaFull_lipschitz hx.1 hy.1
  have h3 : 3 < β := by linarith [hβ.1]
  refine ⟨β, hβ, hfix, fun y hy hfy => fixed_unique hy h3 hfy hfix, hconv, ?_,
    fixed_gt winLo_gt.le hβ.1 hfix lo_lt_alphaFull, fixed_lt winHi_gt.le hβ.1 hfix alphaFull_lt_hi⟩
  rw [← alphaFull_eq_trace h3, hfix]

/-- **Theorem 6.5 (iii), with the windows.** The equation `β = (N_{B₆} − b) + Tr[B(βI − B)⁻¹] + δ` has exactly one
solution with `β > 3`. It lies in `(137.035999083999997850019, 137.035999083999997850020)`, so in the thesis's window
`(137.03599908399999, 137.035999084)` and in `[137.0359990, 137.0359991]`. -/
theorem alpha_theorem :
    ∃ β : ℝ, 3 < β ∧
      β = ((NB6 - bFrust : ℤ) : ℝ) + (BR * (β • (1 : Matrix (Fin 15) (Fin 15) ℝ) - BR)⁻¹).trace + delta ∧
      (∀ y : ℝ, 3 < y →
        y = ((NB6 - bFrust : ℤ) : ℝ) + (BR * (y • (1 : Matrix (Fin 15) (Fin 15) ℝ) - BR)⁻¹).trace + delta → y = β) ∧
      (137035999083999997850019 / 10 ^ 21 : ℝ) < β ∧ β < 137035999083999997850020 / 10 ^ 21 ∧
      (13703599908399999 / 10 ^ 14 : ℝ) < β ∧ β < 137035999084 / 10 ^ 9 ∧
      (1370359990 / 10 ^ 7 : ℝ) ≤ β ∧ β ≤ 1370359991 / 10 ^ 7 := by
  obtain ⟨β, hβ, -, huniq, -, heq, hlo, hhi⟩ := alpha_fixed_point
  have h3 : 3 < β := by linarith [hβ.1]
  have hlo' : (137035999083999997850019 / 10 ^ 21 : ℝ) < β := by
    have : ((winLo : ℚ) : ℝ) = 137035999083999997850019 / 10 ^ 21 := by simp [winLo]
    rwa [this] at hlo
  have hhi' : β < 137035999083999997850020 / 10 ^ 21 := by
    have : ((winHi : ℚ) : ℝ) = 137035999083999997850020 / 10 ^ 21 := by simp [winHi]
    rwa [this] at hhi
  refine ⟨β, h3, heq, fun y hy hyeq => huniq y hy (by rw [alphaFull_eq_trace hy]; exact hyeq.symm), hlo', hhi',
    by linarith, by linarith, by linarith, by linarith⟩

end Fixed

end RH.AlphaDigits
