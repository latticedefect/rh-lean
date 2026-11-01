import Mathlib
import Vendor.FLT.Definitions.Def_ModularCurve_ClassicalModularPolynomials
import Vendor.FLT.Definitions.Def_ModularCurve_FibrePoly

/-!
# Ramanujan, Ihara-RH and FLT's `Φ₂` for the supersingular 2-isogeny graph mod 83, kernel-checked (2026-11-01)
Same two templates as p = 167 (`ramanujan167/Ramanujan167.lean`, `flt167/Brandt167Isogeny.lean`), redone for p = 83
(`(p − 1)/2 = 41`, `8` supersingular `j`-invariants, `g(X₀(83)) = 8 − 1`). Neither template is a built module; their
generic lemmas are copied verbatim with the constant 83 replaced by 41.

## Data provenance (Sage 10.9, release 2026-05-04; data only, every claim below is re-checked by the kernel)
```
B  = BrandtModule(83); H = B.hecke_matrix(2)          # 8 x 8, entries in ZZ, row sums 3 (columns of Sage's basis)
S  = supersingular_j_polynomial(83)                   # from sage.schemes.elliptic_curves.ell_finite_field
js = roots of S in GF(83^2, 'i', modulus = x^2 + 1), plus 0 (p ≡ 2 mod 3) and 1728 (p ≡ 3 mod 4) when supersingular
Phi2(a, Y) = Y^3 + (-a^2 + 1488 a - 162000) Y^2 + (1488 a^2 + 40773375 a + 8748000000) Y
             + (a^3 - 162000 a^2 + 8748000000 a - 157464000000000)      # FLT's phiTwoC2/C1/C0
# brute force over all permutations sig: node i of H  <->  js[sig[i]] with
#    root-multiplicity matrix of Phi2 on js, permuted by sig, equal to H, and diag(mass) * H symmetric where
#    mass(j) = 12/|Aut| = 3 (j = 1728), 2 (j = 0), 6 (otherwise)      -> first solution in lex order:
# sig = [7, 0, 4, 5, 3, 1, 2, 6] ; ssJ i = js[sig i] = [68, 67, 66*i + 38, 17*i + 38, 17, 50, 28, 0]
# N = 41 * M * (8 - H^2) + m m^T (M = diag(mass), m = mass vector); exact LDL^T over QQ by Gaussian elimination in the
#   order of H; pivots D_0..D_{8-2} > 0 and D_{8-1} = 0 (the photon); L*diag(D)*L^T == N asserted in Sage.
```
H (Sage output):
```
    1 2 0 0 0 0 0 0
    1 0 1 1 0 0 0 0
    0 1 0 1 1 0 0 0
    0 1 1 0 1 0 0 0
    0 0 1 1 0 1 0 0
    0 0 0 0 1 0 1 1
    0 0 0 0 0 1 2 0
    0 0 0 0 0 3 0 0
```

## What is proved (all by `decide +kernel` or generic lemmas, `#print` of the trio propext, Classical.choice, Quot.sound at most)
* Part A (Ramanujan): `mass_sum` (`Σ mass = 41 = (83 − 1)/2`), `brandt_selfAdjoint` (`diag(mass) * B` symmetric),
  `brandt_row_sum` (`B 1 = 3 · 1`, the photon), `N_ldl` (`N = L D Lᵀ` over `ℚ`), `D_nonneg`,
  **`brandt_ramanujan`** (a real eigenvector of `B` mass-orthogonal to the photon has `λ² ≤ 8`),
  **`brandt_ihara_rh`** (every root of `2u² − λu + 1` has `‖u‖² = 1/2`).
* Part B (FLT): **`fibrePoly_phiTwo_ssJ`**: over the field `FP`, FLT's `fibrePoly phiTwo (ssJ i) = ∏ⱼ (X − C (ssJ j)) ^ (B i j)`.
* Frobenius: `frob83` (the swap of the two conjugate `j`'s, `i ↦ −i`) is a symmetry of `B` (`frob83_comm`), preserves `mass`
  (`mass_frob83`), and `ssJ (frob83 r) = (ssJ r)^83` (`ssJ_frob83`). Cunningham chain 41 → 83 → 167: `cunningham_chain`.

## What is NOT proved
Not RH for ζ: the bridge from these finite Hecke matrices to `RH.Thesis.weilForm` is a trace-formula identity that is
not in Lean. Not the supersingularity of each `ssJ i` (it is Sage data; only the graph structure `B = Φ₂`-correspondence
on this list of `j`'s is checked), nor that `B` is the Brandt matrix of the quaternion order (Sage data; the kernel checks
only that this integer matrix is a Φ₂-graph on the listed `j`'s, is `mass`-self-adjoint, and satisfies the certificate).
The masses are `12/|Aut|` by the value of `j` (3 at 1728, 2 at 0, 6 otherwise), not computed from quaternion unit groups.
-/

set_option autoImplicit false

namespace RH.Thesis.Cert83

/-- `B₂(83)`, Sage's `BrandtModule(83).hecke_matrix(2)`, rows ordered as `ssJ`. -/
def brandt : Matrix (Fin 8) (Fin 8) ℤ := !![1, 2, 0, 0, 0, 0, 0, 0;
  1, 0, 1, 1, 0, 0, 0, 0;
  0, 1, 0, 1, 1, 0, 0, 0;
  0, 1, 1, 0, 1, 0, 0, 0;
  0, 0, 1, 1, 0, 1, 0, 0;
  0, 0, 0, 0, 1, 0, 1, 1;
  0, 0, 0, 0, 0, 1, 2, 0;
  0, 0, 0, 0, 0, 3, 0, 0]

/-- Eichler weights `12/|Aut(E)|`. -/
def mass : Fin 8 → ℤ := ![3, 6, 6, 6, 6, 6, 6, 2]

/-! # Part A: the Ramanujan certificate -/

section RamanujanPart

open Matrix

theorem mass_sum : ∑ i, mass i = 41 := by decide +kernel

theorem brandt_selfAdjoint : diagonal mass * brandt = (diagonal mass * brandt)ᵀ := by decide +kernel

theorem brandt_row_sum : brandt *ᵥ (fun _ => 1) = fun _ => 3 := by decide +kernel

def Lm : Matrix (Fin 8) (Fin 8) ℚ := !![1, 0, 0, 0, 0, 0, 0, 0;
  (-19/52), 1, 0, 0, 0, 0, 0, 0;
  (-19/52), (-31/99), 1, 0, 0, 0, 0, 0;
  (-19/52), (-31/99), (-254/439), 1, 0, 0, 0, 0;
  (3/104), (-95/198), (-277/878), (-277/370), 1, 0, 0, 0;
  (3/104), (1/22), (-153/878), (-153/370), (-86/201), 1, 0, 0;
  (3/104), (1/22), (45/878), (9/74), (-40/201), (-187/211), 1, 0;
  (1/104), (1/66), (15/878), (3/74), (-25/67), (-24/211), -1, 1]
def Dv : Fin 8 → ℚ := ![624, (12177/13), (35998/33), (318570/439), (98892/185), (34604/67), (69864/211), 0]

/-- `41 · M (8 − B²) + m mᵀ`, `M = diag(mass)`. -/
def Nm : Matrix (Fin 8) (Fin 8) ℚ :=
  (41 : ℚ) • (diagonal (fun i => (mass i : ℚ)) *
    ((8 : ℚ) • 1 - (brandt.map (Int.cast : ℤ → ℚ)) * (brandt.map (Int.cast : ℤ → ℚ))))
  + vecMulVec (fun i => (mass i : ℚ)) (fun i => (mass i : ℚ))

/-- The certificate, checked by the kernel over `ℚ`. -/
theorem N_ldl : Nm = Lm * diagonal Dv * Lmᵀ := by decide +kernel

theorem D_nonneg : ∀ i, 0 ≤ Dv i := by decide +kernel

section General

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- An `L D Lᵀ` form with `D ≥ 0` is nonnegative. -/
theorem qform_ldl_nonneg (L : Matrix n n ℝ) (D : n → ℝ) (hD : ∀ i, 0 ≤ D i) (v : n → ℝ) :
    0 ≤ v ⬝ᵥ ((L * diagonal D * Lᵀ) *ᵥ v) := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose]
  simp only [dotProduct, mulVec_diagonal]
  exact Finset.sum_nonneg fun i _ => by
    have := hD i
    nlinarith [mul_self_nonneg ((Lᵀ *ᵥ v) i)]

/-- On a photon-free eigenvector the form `41·M(8 − B²) + m mᵀ` is `41 (8 − λ²) Σ mᵢ vᵢ²`. -/
theorem qform_N (m : n → ℝ) (B : Matrix n n ℝ) (lam : ℝ) (v : n → ℝ) (hv : B *ᵥ v = lam • v)
    (hperp : m ⬝ᵥ v = 0) :
    v ⬝ᵥ (((41 : ℝ) • (diagonal m * ((8 : ℝ) • 1 - B * B)) + vecMulVec m m) *ᵥ v)
      = 41 * (8 - lam ^ 2) * ∑ i, m i * v i ^ 2 := by
  have hBB : (B * B) *ᵥ v = lam ^ 2 • v := by
    rw [← mulVec_mulVec, hv, mulVec_smul, hv, smul_smul, sq]
  rw [add_mulVec, smul_mulVec, ← mulVec_mulVec, sub_mulVec, smul_mulVec, one_mulVec, hBB,
    vecMulVec_mulVec, hperp]
  simp only [dotProduct, mulVec_diagonal, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
    MulOpposite.op_zero, zero_smul, Pi.zero_apply, add_zero, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => by ring

theorem map_qN (m : n → ℚ) (B : Matrix n n ℤ) :
    ((41 : ℚ) • (diagonal m * ((8 : ℚ) • 1 - B.map (Int.cast : ℤ → ℚ) * B.map (Int.cast : ℤ → ℚ)))
      + vecMulVec m m).map (Rat.cast : ℚ → ℝ)
    = (41 : ℝ) • (diagonal (fun i => (m i : ℝ)) * ((8 : ℝ) • 1 - B.map (Int.cast : ℤ → ℝ) * B.map (Int.cast : ℤ → ℝ)))
      + vecMulVec (fun i => (m i : ℝ)) (fun i => (m i : ℝ)) := by
  ext i j
  simp [Matrix.mul_apply, vecMulVec_apply, diagonal_apply, Matrix.sub_apply, Matrix.one_apply]
  left; split_ifs <;> simp

theorem map_ldl (L : Matrix n n ℚ) (D : n → ℚ) :
    (L * diagonal D * Lᵀ).map (Rat.cast : ℚ → ℝ)
      = L.map (Rat.cast : ℚ → ℝ) * diagonal (fun i => (D i : ℝ)) * (L.map (Rat.cast : ℚ → ℝ))ᵀ := by
  ext i j
  simp only [Matrix.map_apply, Matrix.mul_apply, Matrix.transpose_apply, Rat.cast_sum, Rat.cast_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  by_cases h : l = k <;> simp [h]

end General

/-- **Ramanujan at 83, p = 2.** A real eigenvector of `B₂(83)` that is mass-orthogonal to the photon has `λ² ≤ 8`. -/
theorem brandt_ramanujan (v : Fin 8 → ℝ) (lam : ℝ)
    (hv : brandt.map (Int.cast : ℤ → ℝ) *ᵥ v = lam • v)
    (hperp : (fun i => (mass i : ℝ)) ⬝ᵥ v = 0) (hne : v ≠ 0) : lam ^ 2 ≤ 8 := by
  have hcast : Nm.map (Rat.cast : ℚ → ℝ)
      = (41 : ℝ) • (diagonal (fun i => ((mass i : ℚ) : ℝ)) *
          ((8 : ℝ) • 1 - brandt.map (Int.cast : ℤ → ℝ) * brandt.map (Int.cast : ℤ → ℝ)))
        + vecMulVec (fun i => ((mass i : ℚ) : ℝ)) (fun i => ((mass i : ℚ) : ℝ)) :=
    map_qN (fun i => (mass i : ℚ)) brandt
  have hnn := qform_ldl_nonneg (Lm.map (Rat.cast : ℚ → ℝ)) (fun i => (Dv i : ℝ))
    (fun i => by exact_mod_cast D_nonneg i) v
  rw [← map_ldl, ← N_ldl, hcast] at hnn
  simp only [Rat.cast_intCast] at hnn
  rw [qform_N _ _ lam v hv hperp] at hnn
  have hpos : 0 < ∑ i, (mass i : ℝ) * v i ^ 2 := by
    obtain ⟨j, hj⟩ : ∃ j, v j ≠ 0 := Function.ne_iff.mp hne
    have hm : ∀ i, (2 : ℝ) ≤ mass i := by
      intro i; have : (2 : ℤ) ≤ mass i := by revert i; decide
      exact_mod_cast this
    refine lt_of_lt_of_le ?_ (Finset.single_le_sum (f := fun i => (mass i : ℝ) * v i ^ 2)
      (fun i _ => mul_nonneg (by linarith [hm i]) (sq_nonneg _)) (Finset.mem_univ j))
    exact mul_pos (by linarith [hm j]) (by positivity)
  nlinarith

/-- The Ihara factor `2u² − λu + 1` of an eigenvalue with `λ² ≤ 8` has all its roots on `‖u‖² = 1/2`. -/
theorem ihara_root_on_circle (lam : ℝ) (hlam : lam ^ 2 ≤ 8) (u : ℂ)
    (hu : 2 * u ^ 2 - lam * u + 1 = 0) : Complex.normSq u = 1 / 2 := by
  have hre := congrArg Complex.re hu
  have him := congrArg Complex.im hu
  simp [sq, Complex.mul_re, Complex.mul_im] at hre him
  rw [Complex.normSq_apply]
  by_cases hb : u.im = 0
  · rw [hb] at hre ⊢
    nlinarith [sq_nonneg (4 * u.re - lam)]
  · have ha : u.re = lam / 4 := by
      have : u.im * (4 * u.re - lam) = 0 := by linarith
      rcases mul_eq_zero.mp this with h | h
      · exact absurd h hb
      · linarith
    rw [ha] at hre ⊢
    nlinarith

/-- **RH for the Ihara zeta of the 83 graph.** Every Ihara root of a photon-free eigenvalue is on the critical circle. -/
theorem brandt_ihara_rh (v : Fin 8 → ℝ) (lam : ℝ)
    (hv : brandt.map (Int.cast : ℤ → ℝ) *ᵥ v = lam • v)
    (hperp : (fun i => (mass i : ℝ)) ⬝ᵥ v = 0) (hne : v ≠ 0) (u : ℂ)
    (hu : 2 * u ^ 2 - lam * u + 1 = 0) : Complex.normSq u = 1 / 2 :=
  ihara_root_on_circle lam (brandt_ramanujan v lam hv hperp hne) u hu

end RamanujanPart

/-! # Part B: FLT's `Φ₂` on the supersingular `j`-invariants -/

section FLTPart

open Polynomial ModularCurve Finset

instance : Fact (Nat.Prime 83) := ⟨by norm_num⟩

/-- `−1` is not a square mod 83, so `𝔽₈₃[i]` is a field (Mathlib's `QuadraticAlgebra` instance). -/
instance : Fact (∀ r : ZMod 83, r ^ 2 ≠ -1 + 0 * r) := ⟨by decide +kernel⟩

/-- `𝔽₈₃[i]`, `i² = −1`: a computable model of `𝔽₈₃²`. -/
abbrev FP := QuadraticAlgebra (ZMod 83) (-1) 0

example : Field FP := inferInstance

/-- The 8 supersingular `j`-invariants mod 83, as `⟨a, b⟩ = a + b·i`, in the row order of `brandt`. -/
def ssJ : Fin 8 → FP := ![⟨68, 0⟩, ⟨67, 0⟩, ⟨38, 66⟩, ⟨38, 17⟩, ⟨17, 0⟩, ⟨50, 0⟩, ⟨28, 0⟩, ⟨0, 0⟩]

theorem ssJ_zero : ssJ 0 = 1728 := by decide +kernel

theorem ssJ_last : ssJ 7 = 0 := by decide +kernel

theorem ssJ_injective : Function.Injective ssJ := by decide +kernel

/-- The three `Φ₂`-neighbours of `ssJ i`, with multiplicity, as indices. -/
def isoNbr : Fin 8 → Fin 3 → Fin 8 := ![![0, 1, 1], ![0, 2, 3], ![1, 3, 4], ![1, 2, 4], ![2, 3, 5], ![4, 6, 7], ![5, 6, 6], ![5, 5, 5]]

/-- `brandt` is the counting matrix of the neighbour lists `isoNbr`. -/
theorem brandt_eq_of_isoNbr :
    brandt = Matrix.of fun i j => ((univ.filter fun l => isoNbr i l = j).card : ℤ) := by
  decide +kernel

/-- Row `i` of `brandt` counts the neighbour list `isoNbr i`. -/
theorem brandt_eq_card_isoNbr (i j : Fin 8) :
    brandt i j = ((univ.filter fun l => isoNbr i l = j).card : ℤ) := by
  rw [brandt_eq_of_isoNbr]; rfl

/-! ## FLT's `Φ₂` at a point -/

section General

variable {k : Type*} [CommRing k]

theorem eval₂_phiTwoC2 (a : k) :
    phiTwoC2.eval₂ (Int.castRingHom k) a = -a ^ 2 + 1488 * a - 162000 := by
  simp [phiTwoC2]

theorem eval₂_phiTwoC1 (a : k) :
    phiTwoC1.eval₂ (Int.castRingHom k) a = 1488 * a ^ 2 + 40773375 * a + 8748000000 := by
  simp [phiTwoC1]

theorem eval₂_phiTwoC0 (a : k) :
    phiTwoC0.eval₂ (Int.castRingHom k) a
      = a ^ 3 - 162000 * a ^ 2 + 8748000000 * a - 157464000000000 := by
  simp [phiTwoC0]

/-- A monic cubic whose coefficients satisfy Vieta for `r, s, t` is `(X − r)(X − s)(X − t)`. -/
theorem cubic_eq_prod_of_vieta (c2 c1 c0 r s t : k) (h2 : r + s + t = -c2)
    (h1 : r * s + r * t + s * t = c1) (h0 : r * s * t = -c0) :
    X ^ 3 + C c2 * X ^ 2 + C c1 * X + C c0 = (X - C r) * (X - C s) * (X - C t) := by
  obtain rfl : c2 = -(r + s + t) := by rw [h2, neg_neg]
  obtain rfl : c1 = r * s + r * t + s * t := h1.symm
  obtain rfl : c0 = -(r * s * t) := by rw [h0, neg_neg]
  simp only [map_neg, map_add, map_mul]
  ring

/-- `∏ⱼ (X − C (J j)) ^ #{l | f l = j} = ∏ₗ (X − C (J (f l)))`. -/
theorem prod_pow_card_fiber {m n : ℕ} (f : Fin m → Fin n) (J : Fin n → k) :
    ∏ j, (X - C (J j)) ^ (univ.filter fun l => f l = j).card = ∏ l, (X - C (J (f l))) := by
  rw [← Finset.prod_fiberwise' univ f (fun j => X - C (J j))]
  exact prod_congr rfl fun j _ => (prod_const _).symm

end General

/-- FLT's `fibrePoly phiTwo a`, expanded: `Y³ + C₂(a) Y² + C₁(a) Y + C₀(a)` with `Cₖ = phiTwoCₖ`. -/
theorem fibrePoly_phiTwo_eq {k : Type*} [Field k] (a : k) :
    fibrePoly phiTwo a = X ^ 3 + C (phiTwoC2.eval₂ (Int.castRingHom k) a) * X ^ 2
      + C (phiTwoC1.eval₂ (Int.castRingHom k) a) * X + C (phiTwoC0.eval₂ (Int.castRingHom k) a) := by
  simp [fibrePoly, phiTwo]

/-- The raw kernel check, on the explicit coefficient formulas. -/
theorem ssJ_vieta_raw : ∀ i : Fin 8,
    ssJ (isoNbr i 0) + ssJ (isoNbr i 1) + ssJ (isoNbr i 2)
        = -(-ssJ i ^ 2 + 1488 * ssJ i - 162000) ∧
      ssJ (isoNbr i 0) * ssJ (isoNbr i 1) + ssJ (isoNbr i 0) * ssJ (isoNbr i 2)
          + ssJ (isoNbr i 1) * ssJ (isoNbr i 2)
        = 1488 * ssJ i ^ 2 + 40773375 * ssJ i + 8748000000 ∧
      ssJ (isoNbr i 0) * ssJ (isoNbr i 1) * ssJ (isoNbr i 2)
        = -(ssJ i ^ 3 - 162000 * ssJ i ^ 2 + 8748000000 * ssJ i - 157464000000000) := by
  decide +kernel

/-- **Vieta against FLT's `phiTwoC2/C1/C0`.** For every row `i`, the three neighbours of `ssJ i` listed (with
multiplicity) by row `i` of `brandt` are the roots of `Φ₂(ssJ i, Y)`, in the sense of Vieta. -/
theorem ssJ_vieta (i : Fin 8) :
    ssJ (isoNbr i 0) + ssJ (isoNbr i 1) + ssJ (isoNbr i 2)
        = -(phiTwoC2.eval₂ (Int.castRingHom FP) (ssJ i)) ∧
      ssJ (isoNbr i 0) * ssJ (isoNbr i 1) + ssJ (isoNbr i 0) * ssJ (isoNbr i 2)
          + ssJ (isoNbr i 1) * ssJ (isoNbr i 2)
        = phiTwoC1.eval₂ (Int.castRingHom FP) (ssJ i) ∧
      ssJ (isoNbr i 0) * ssJ (isoNbr i 1) * ssJ (isoNbr i 2)
        = -(phiTwoC0.eval₂ (Int.castRingHom FP) (ssJ i)) := by
  rw [eval₂_phiTwoC2, eval₂_phiTwoC1, eval₂_phiTwoC0]
  exact ssJ_vieta_raw i

/-- `Φ₂(ssJ i, Y) = ∏ₗ (Y − ssJ (isoNbr i l))` over `FP`. -/
theorem fibrePoly_phiTwo_ssJ_isoNbr (i : Fin 8) :
    fibrePoly phiTwo (ssJ i) = ∏ l, (X - C (ssJ (isoNbr i l))) := by
  obtain ⟨h2, h1, h0⟩ := ssJ_vieta i
  rw [fibrePoly_phiTwo_eq, Fin.prod_univ_three]
  exact cubic_eq_prod_of_vieta _ _ _ _ _ _ h2 h1 h0

/-- **`B₂(83)` is the `Φ₂`-correspondence on the supersingular `j`'s.** Over the field `FP`, FLT's
`fibrePoly phiTwo (ssJ i) = ∏ⱼ (X − C (ssJ j)) ^ (brandt i j)`. -/
theorem fibrePoly_phiTwo_ssJ (i : Fin 8) :
    fibrePoly phiTwo (ssJ i) = ∏ j, (X - C (ssJ j)) ^ (brandt i j).toNat := by
  have hB : ∀ j, (brandt i j).toNat = (univ.filter fun l => isoNbr i l = j).card := fun j => by
    rw [brandt_eq_card_isoNbr, Int.toNat_natCast]
  simp only [hB]
  rw [prod_pow_card_fiber, fibrePoly_phiTwo_ssJ_isoNbr]

end FLTPart

/-! # Frobenius and the Cunningham chain 41 → 83 → 167
Sage: `j ↦ j^83` (= conjugation `i ↦ −i`) fixes the six `j` in `𝔽₈₃` and swaps `ssJ 2 = 38 + 66 i` and `ssJ 3 = 38 + 17 i`
(`17 = −66 mod 83`). So `genus X₀(83)⁺ = #(swapped pairs) = 1`. -/

/-- Frobenius on the supersingular `j`'s of 83: the swap of the two non-`𝔽₈₃` ones. -/
def frob83 : Equiv.Perm (Fin 8) := Equiv.swap 2 3

/-- Frobenius is a symmetry of the 2-isogeny graph mod 83. -/
theorem frob83_comm : brandt.submatrix frob83 frob83 = brandt := by decide +kernel

theorem mass_frob83 : ∀ r, mass (frob83 r) = mass r := by decide +kernel

/-- It really is `j ↦ j^83` on the listed `j`-invariants. -/
theorem ssJ_frob83 : ∀ r : Fin 8, ssJ (frob83 r) = ssJ r ^ 83 := by decide +kernel

/-- `83 = 2·41 + 1` and `167 = 2·83 + 1`, all prime: the Cunningham chain, and `Σ mass = 41 = (83 − 1)/2`. -/
theorem cunningham_chain : Nat.Prime 41 ∧ Nat.Prime 83 ∧ Nat.Prime 167 ∧ 83 = 2 * 41 + 1 ∧ 167 = 2 * 83 + 1 ∧
    (∑ i, mass i) = (83 - 1) / 2 := by
  refine ⟨by norm_num, by norm_num, by norm_num, rfl, rfl, ?_⟩
  rw [mass_sum]; rfl

end RH.Thesis.Cert83
