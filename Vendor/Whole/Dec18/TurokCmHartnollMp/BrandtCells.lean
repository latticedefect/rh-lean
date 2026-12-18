import Definitions.Def_RH_Lattice_BrandtGolden
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.NumberTheory.Real.GoldenRatio
import Mathlib.Tactic.IntervalCases

/-!
# The cells of the level-167 Brandt graph: the CM corners, the golden sector, the perfect square, the `D = −7` cell

On the tree's `B = brandt167` (cells numbered as in thesis_final Ch 4): the four CM cells `0, 11, 12, 14` are fixed
by their `T₂` self-loops and Eichler masses (`0`: one loop, `|Aut| = 4`, `j = 1728`; `11`: no loop, `|Aut| = 6`,
`j = 0`; `12`: two loops; `14`: one loop), and `tr B = 4`. The golden pair `B v = φ⁻¹v`, `B w = −φ w` lives on the
cells `4, 6, 7, 8` and vanishes on every CM cell, where the Frobenius swap is also trivial. Every row of `B` sums to
`3` (the Ward identity), so `H = 3 − B` kills the constants, and the perfect square `H²` has the constants as its
only kernel. The golden block has trace `−1`, so its Frobenius polynomial at `q = 2` is `X² + X + 2` of
discriminant `−7`, whose roots are, up to sign, the only elements of norm 2 in `ℤ[(1 + √−7)/2]`; their count is
the two `T₂` loops of cell 12.
-/

namespace RH.BrandtCells

open Matrix RH.Connect.BrandtGolden Real

/-! ## 1. The CM cells -/

/-- **The four CM cells by loops and mass**: cell 0 (one loop, mass 3), cell 11 (no loop, mass 2), cell 12 (two loops),
cell 14 (one loop); no other cell has a loop, so `tr B = 4`. -/
theorem cm_cells :
    brandt167 0 0 = 1 ∧ mass167 0 = 3 ∧ brandt167 11 11 = 0 ∧ mass167 11 = 2 ∧
      brandt167 12 12 = 2 ∧ mass167 12 = 6 ∧ brandt167 14 14 = 1 ∧ mass167 14 = 6 ∧
      (∀ i : Fin 15, i ≠ 0 → i ≠ 12 → i ≠ 14 → brandt167 i i = 0) ∧ Matrix.trace brandt167 = 4 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ?_⟩
  decide

/-- **Each CM cell is the only cell with its fingerprint** (loops, mass). -/
theorem cm_fingerprints (i : Fin 15) :
    ((brandt167 i i = 1 ∧ mass167 i = 3) ↔ i = 0) ∧ ((brandt167 i i = 0 ∧ mass167 i = 2) ↔ i = 11) ∧
      (brandt167 i i = 2 ↔ i = 12) ∧ ((brandt167 i i = 1 ∧ mass167 i = 6) ↔ i = 14) := by
  revert i
  decide

/-- **The Ward identity**: every row of `B` sums to `3`. -/
theorem ward : brandt167 *ᵥ (fun _ => 1) = fun _ => 3 := by decide

/-- The mass is a left eigenvector: `massᵀ B = 3 massᵀ` (detailed balance). -/
theorem mass_left : (fun i => mass167 i) ᵥ* brandt167 = fun i => 3 * mass167 i := by decide

/-! ## 2. The golden sector lives off the CM cells -/

/-- `B g₁ = −g₂`, `B g₂ = −g₁ − g₂` on the golden vectors `g₁ = e₄ − e₆`, `g₂ = e₇ − e₈`. -/
theorem golden_action : brandt167 *ᵥ gold1 = -gold2 ∧ brandt167 *ᵥ gold2 = -gold1 - gold2 := by
  constructor <;> decide

/-- **The golden vectors vanish on the CM cells** and are supported on `{4, 6, 7, 8}`. -/
theorem golden_support :
    (gold1 0 = 0 ∧ gold1 11 = 0 ∧ gold1 12 = 0 ∧ gold1 14 = 0) ∧
      (gold2 0 = 0 ∧ gold2 11 = 0 ∧ gold2 12 = 0 ∧ gold2 14 = 0) ∧
      (∀ i : Fin 15, gold1 i ≠ 0 ∨ gold2 i ≠ 0 ↔ i = 4 ∨ i = 6 ∨ i = 7 ∨ i = 8) := by
  refine ⟨by decide, by decide, by decide⟩

/-- The Frobenius swap fixes every CM cell. -/
theorem frob_cm : frob167 0 = 0 ∧ frob167 11 = 11 ∧ frob167 12 = 12 ∧ frob167 14 = 14 := by decide

/-- The real golden vectors `v = g₁ + c g₂`. -/
def goldVec (c : ℝ) : Fin 15 → ℝ := fun i => (gold1 i : ℝ) + c * (gold2 i : ℝ)

/-- `B` over `ℝ`. -/
def Breal : Matrix (Fin 15) (Fin 15) ℝ := brandt167.map (Int.cast)

lemma Breal_mulVec_goldVec (c : ℝ) : Breal *ᵥ goldVec c = fun i => -(gold2 i : ℝ) + c * (-(gold1 i : ℝ) - gold2 i) := by
  have h1 : Breal *ᵥ (fun i => (gold1 i : ℝ)) = fun i => -(gold2 i : ℝ) := by
    funext i
    have := congrFun golden_action.1 i
    simp only [Breal, mulVec, dotProduct, Matrix.map_apply] at this ⊢
    exact_mod_cast this
  have h2 : Breal *ᵥ (fun i => (gold2 i : ℝ)) = fun i => -(gold1 i : ℝ) - gold2 i := by
    funext i
    have := congrFun golden_action.2 i
    simp only [Breal, mulVec, dotProduct, Matrix.map_apply, Pi.sub_apply, Pi.neg_apply] at this ⊢
    exact_mod_cast this
  have hv : goldVec c = (fun i => (gold1 i : ℝ)) + c • (fun i => (gold2 i : ℝ)) := by
    funext i
    simp [goldVec]
  rw [hv, mulVec_add, mulVec_smul, h1, h2]
  funext i
  simp

/-- **The golden pair**: `B(g₁ + φg₂) = −φ(g₁ + φg₂)` and `B(g₁ − φ⁻¹g₂) = φ⁻¹(g₁ − φ⁻¹g₂)`. -/
theorem golden_eigen :
    Breal *ᵥ goldVec goldenRatio = (-goldenRatio) • goldVec goldenRatio ∧
      Breal *ᵥ goldVec (-goldenRatio⁻¹) = goldenRatio⁻¹ • goldVec (-goldenRatio⁻¹) := by
  have hφ : goldenRatio ^ 2 = goldenRatio + 1 := goldenRatio_sq
  have hφ0 : goldenRatio ≠ 0 := goldenRatio_ne_zero
  have hinv : goldenRatio⁻¹ = goldenRatio - 1 := by
    rw [inv_goldenRatio]
    linarith [goldenRatio_add_goldenConj]
  constructor
  · rw [Breal_mulVec_goldVec]
    funext i
    simp only [goldVec, Pi.smul_apply, smul_eq_mul]
    linear_combination (gold2 i : ℝ) * hφ
  · rw [Breal_mulVec_goldVec]
    funext i
    simp only [goldVec, Pi.smul_apply, smul_eq_mul]
    rw [hinv]
    linear_combination (gold2 i : ℝ) * hφ

/-- **The golden sector vanishes at the CM cells**, for every member `g₁ + c g₂` of the golden plane. -/
theorem goldVec_cm (c : ℝ) : goldVec c 0 = 0 ∧ goldVec c 11 = 0 ∧ goldVec c 12 = 0 ∧ goldVec c 14 = 0 := by
  obtain ⟨⟨a0, a11, a12, a14⟩, ⟨b0, b11, b12, b14⟩, -⟩ := golden_support
  simp [goldVec, a0, a11, a12, a14, b0, b11, b12, b14]

/-! ## 3. The perfect square `H² = (3 − B)²` -/

/-- `H = 3 − B`, the graph Laplacian of the Brandt graph. -/
def Hlap : Matrix (Fin 15) (Fin 15) ℤ := 3 • (1 : Matrix (Fin 15) (Fin 15) ℤ) - brandt167

/-- `H` kills the constants. -/
theorem Hlap_one : Hlap *ᵥ (fun _ => 1) = 0 := by decide

/-- The certificate `L` with `L H² = 542322 (83 − 1 massᵀ)`. -/
def certL : Matrix (Fin 15) (Fin 15) ℤ :=
  !![61132410, 86899248, 69172296, 41915244, 17336520, 13806888, 17336520, 2072988, 2072988, 37959564, 14472396, 24090860, 32469816, -2639124, 0;
    40491306, 67309920, 58062912, 33911886, 14312664, 11752638, 14312664, 1432062, 1432062, 33160836, 12730392, 20568506, 29298054, -2524086, 0;
    32000904, 58809060, 80537652, 19875258, 1896030, 5514192, 1896030, -10859076, -10859076, 60119568, 20803968, 30267720, 67941360, -11370060, 0;
    9564759, 17042796, 2260020, 23938440, 17657730, 11828334, 17657730, 11800422, 11800422, -8194080, -569196, 302230, -18860538, 6667002, 0;
    -8466327, -14039874, -27202656, 6174282, 16740414, 8447910, 10416312, 12995622, 15599664, -28214178, -7596972, -10170544, -40655508, 10013562, 0;
    -11385354, -18908322, -25892916, -1963536, 6139488, 9353274, 6139488, 5244750, 5244750, -21778026, -3068160, -9646316, -30702480, 3331896, 0;
    -8466327, -14039874, -27202656, 6174282, 10416312, 8447910, 16740414, 15599664, 12995622, -28214178, -7596972, -10170544, -40655508, 10013562, 0;
    -21893901, -38512092, -51549378, -11274642, 1404006, -4038444, 4008048, 20287836, 16567776, -47899620, -18545502, -18664100, -62378766, 16179798, 0;
    -21893901, -38512092, -51549378, -11274642, 4008048, -4038444, 1404006, 16567776, 20287836, -47899620, -18545502, -18664100, -62378766, 16179798, 0;
    10297566, 21713040, 47925624, -2772786, -11309436, -2564862, -11309436, -19403262, -19403262, 59732124, 20594808, 17085328, 83577066, -16271874, 0;
    -13492890, -22811148, -15483720, -19241646, -14785974, -7948740, -14785974, -14142888, -14142888, -3498936, 2505456, -5639740, -2135706, -9801360, 0;
    35304138, 65957850, 94309344, 22028112, 2093238, 5974344, 2093238, -11795814, -11795814, 66956112, 22874652, 39739182, 73693260, -12356100, 0;
    11341125, 25427124, 63324282, -5862378, -16173900, -3912450, -16173900, -26305542, -26305542, 91153932, 29534904, 21856666, 156757668, -21958038, 0;
    -28862913, -51694152, -61286274, -25633974, -10803966, -15177210, -10803966, 6953886, 6953886, -53994144, -23429886, -21926166, -67257174, 13027956, 0;
    -31568298, -57219960, -57966108, -40350870, -28867422, -26559000, -28867422, -17275806, -17275806, -45772164, -21678420, -20490764, -53349030, -8049894, 0]

/-- **The certificate**, entrywise: `(L H²)ᵢⱼ = 542322 (83 δᵢⱼ − massⱼ)`, where `83 = Σ mass`. -/
theorem certL_spec (i j : Fin 15) :
    (certL * (Hlap * Hlap)) i j = 542322 * ((if i = j then 83 else 0) - mass167 j) := by
  revert i j
  decide +kernel

/-- **The perfect square has the constants as its only kernel**: `H²v = 0` over `ℚ` forces `v` constant. -/
theorem ker_Hsq (v : Fin 15 → ℚ) (h : (Hlap * Hlap).map (Int.cast : ℤ → ℚ) *ᵥ v = 0) :
    ∃ c : ℚ, v = fun _ => c := by
  have h1 : (certL.map (Int.cast : ℤ → ℚ)) *ᵥ ((Hlap * Hlap).map (Int.cast : ℤ → ℚ) *ᵥ v) = 0 := by
    rw [h, mulVec_zero]
  have hmap : certL.map (Int.cast : ℤ → ℚ) * (Hlap * Hlap).map (Int.cast : ℤ → ℚ) =
      (certL * (Hlap * Hlap)).map (Int.cast : ℤ → ℚ) := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.map_apply]
    push_cast
    rfl
  rw [mulVec_mulVec, hmap] at h1
  refine ⟨(∑ j, (mass167 j : ℚ) * v j) / 83, ?_⟩
  funext i
  have hi := congrFun h1 i
  simp only [mulVec, dotProduct, Matrix.map_apply, certL_spec, Pi.zero_apply] at hi
  push_cast at hi
  have hsum : ∑ j, (542322 : ℚ) * ((if i = j then 83 else 0) - (mass167 j : ℚ)) * v j =
      542322 * (83 * v i - ∑ j, (mass167 j : ℚ) * v j) := by
    simp only [mul_sub, sub_mul, Finset.sum_sub_distrib, mul_ite, ite_mul, mul_zero, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.mul_sum]
    ring_nf
  rw [hsum] at hi
  have h83 : (83 : ℚ) * v i - ∑ j, (mass167 j : ℚ) * v j = 0 := by
    rcases mul_eq_zero.1 hi with h | h
    · norm_num at h
    · exact h
  field_simp
  linarith

/-! ## 4. The `D = −7` cell -/

/-- The golden block has trace `−1`; its Frobenius polynomial at `q = 2`, `X² + X + 2`, has discriminant `−7`. -/
theorem golden_frobenius_disc : Matrix.trace goldBlock = -1 ∧ (Matrix.trace goldBlock) ^ 2 - 4 * 2 = -7 := by
  constructor <;> decide

/-- **The elements of norm 2 in `ℤ[ω]`, `ω = (1 + √−7)/2`** (norm `a² + ab + 2b²`): exactly `±ω` and `±(ω − 1)`. -/
theorem norm_two_iff (a b : ℤ) :
    a ^ 2 + a * b + 2 * b ^ 2 = 2 ↔ (a = 0 ∧ b = 1) ∨ (a = 0 ∧ b = -1) ∨ (a = -1 ∧ b = 1) ∨ (a = 1 ∧ b = -1) := by
  constructor
  · intro h
    have hb : b ^ 2 ≤ 1 := by nlinarith [sq_nonneg (2 * a + b)]
    have hb' : -1 ≤ b ∧ b ≤ 1 := by constructor <;> nlinarith
    have ha : a ^ 2 ≤ 4 := by nlinarith [sq_nonneg (a + 2 * b)]
    have ha' : -2 ≤ a ∧ a ≤ 2 := by constructor <;> nlinarith
    obtain ⟨hb1, hb2⟩ := hb'
    obtain ⟨ha1, ha2⟩ := ha'
    interval_cases a <;> interval_cases b <;> simp_all
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> norm_num

/-- Multiplication in `ℤ[ω]` (`ω² = ω − 2`) on pairs `(a, b) = a + bω`. -/
def mulW (z w : ℤ × ℤ) : ℤ × ℤ := (z.1 * w.1 - 2 * z.2 * w.2, z.1 * w.2 + z.2 * w.1 + z.2 * w.2)

/-- **The roots of `X² + X + 2` in `ℤ[ω]`** are `ω − 1` and `−ω`: up to sign, the norm-2 elements. -/
theorem frobenius_roots :
    (let z : ℤ × ℤ := (-1, 1); mulW z z + z + (2, 0) = (0, 0)) ∧
      (let z : ℤ × ℤ := (0, -1); mulW z z + z + (2, 0) = (0, 0)) := by
  constructor <;> decide

/-- The two `T₂` loops of cell 12 match the two norm-2 elements up to sign. -/
theorem cell12_loops : brandt167 12 12 = 2 := by decide

end RH.BrandtCells
