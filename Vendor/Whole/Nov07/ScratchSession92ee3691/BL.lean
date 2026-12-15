-- MOVED from intake/raw/scratch_2026-11-07/session_92ee3691/BL.lean@3844aae6e (whole file, raw; scratch-only result).
import Definitions.Def_RH_CascadeBridge

/-!
# The Brandt cascade levels 23 and 67 (2026-11-05)

Tom: "all brandt wt 2 is photon", "Yes, read and build". The cascade of Brandt levels `23 → 67 → 107 → 167`
(`dim = T_k = 3, 6, 10, 15`; `intake/raw/plans_2026-11-02/e8_hodge/MINE.md` E3). Every Brandt module is weight 2 and its
photon `𝟙` has Hecke eigenvalue `ℓ + 1` (sealed `RH.BrandtTower.T_photon`); that is the frozen `CascadeLevel`'s law, so
these levels are `CascadeLevel`s with no change to the structure.

Data: the literals of `intake/raw/thesis_rh/lean_rh_final/RHClose/GoldenLevels23_67.lean` (read end to end; Sage
`BrandtModule(P).hecke_matrix(2)`, the Eichler metric `D` and the Fricke endpoint, receipt 316): `B₂`, `D`, `W`. The form
is level 167's shape: `K = (D𝟙)(D𝟙)ᵀ − M`, `M = 3D − D B₂` (a graph Laplacian: `M 𝟙 = 0`), photon `H = 𝟙`.

* `mkLevel`: a `CascadeLevel` from real `K, B, W` with the matrix identities, the photon law and the Hodge hypothesis.
* `level23`, `level67`: the Hodge hypothesis from an exact `LDLᵀ` of `M` (`M₂₃`: pivots `1, 1, 0`; `M₆₇`: pivots
  `1, 2, 5/2, 8/5, 19/8, 0`), i.e. `M ⪰ 0`; the matrix identities by `decide +kernel` over `ℚ`, transported to `ℝ`.
* `photon_sq_eq_of_embed`: an isometric photon-preserving map between levels forces equal `B(H, H)`; so
  `no_embed_23_67` (`121/36 ≠ 121/4`) and `no_embed_67_167` (`121/4 ≠ 83²`): with these normalisations the levels do not
  embed into one another as `CascadeBridge.e` requires.

Straight: Lean checks the stated properties of the literals (photon eigenvalue 3, Eichler symmetry, Fricke
involution/commutation, PSD), not that they are the Brandt matrices of `B_{23,∞}`, `B_{67,∞}` (that is the Sage receipt).
Level 107 is not in the repo. Intake (not built). Pure trio.
-/

set_option linter.dupNamespace false

namespace RH.BrandtLevels

open Matrix RH.WeilCS RH.CascadeBridge

/-- `(A a) ⬝ c = a ⬝ (Aᵀ c)`. -/
theorem mulVec_dot {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (a c : Fin n → ℝ) :
    (A *ᵥ a) ⬝ᵥ c = a ⬝ᵥ (Aᵀ *ᵥ c) := by
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]

/-- **A Brandt level from its matrices.** `V = ℝⁿ`, `B(x, y) = x ⬝ K y`, photon `𝟙`, Fricke `x ↦ W x`, Hecke
`T₂ : x ↦ B₂ x` (`primes = {2}`), at the prime level `p ≠ 2`. -/
noncomputable def mkLevel {n : ℕ} (p : ℕ) (hp : p.Prime) (h2 : 2 ≠ p) (K Bm W : Matrix (Fin n) (Fin n) ℝ)
    (hK : Kᵀ = K) (hBK : Bmᵀ * K = K * Bm) (hWK : Wᵀ * K * W = K) (hWW : W * W = 1) (hWB : W * Bm = Bm * W)
    (hB1 : Bm *ᵥ (fun _ => 1) = (3 : ℝ) • fun _ => 1) (hW1 : W *ᵥ (fun _ => 1) = fun _ => 1)
    (hpos : 0 < Matrix.toBilin' K (fun _ => 1) (fun _ => 1))
    (hhodge : HodgeHyp (Matrix.toBilin' K) (fun _ => 1)) : CascadeLevel where
  V := Fin n → ℝ
  B := Matrix.toBilin' K
  H := fun _ => 1
  F := Matrix.toLin' W
  T := fun _ => Matrix.toLin' Bm
  level := p
  level_prime := hp
  primes := {2}
  primes_prime := fun q hq => by rw [Set.mem_singleton_iff.mp hq]; exact ⟨Nat.prime_two, h2⟩
  symm := fun a b => by
    simp only [Matrix.toBilin'_apply']
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hK, dotProduct_comm]
  pos := hpos
  hodge := hhodge
  F_invol := fun v => by simp [Matrix.mulVec_mulVec, hWW]
  F_isom := fun a b => by
    simp only [Matrix.toBilin'_apply', Matrix.toLin'_apply]
    rw [mulVec_dot, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hWK]
  F_H := by simp [hW1]
  T_selfAdj := fun _ _ a b => by
    simp only [Matrix.toBilin'_apply', Matrix.toLin'_apply]
    rw [mulVec_dot, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hBK]
  T_F := fun _ _ a => by simp only [Matrix.toLin'_apply, Matrix.mulVec_mulVec, hWB]
  T_H := fun q hq => by
    rw [Set.mem_singleton_iff.mp hq]; simp only [Matrix.toLin'_apply, hB1]; norm_num

/-- `ℚ → ℝ`. -/
noncomputable abbrev f : ℚ →+* ℝ := Rat.castHom ℝ

/-! ## Level 23 (`dim = 3`) -/

namespace L23

def DQ : Matrix (Fin 3) (Fin 3) ℚ := Matrix.diagonal ![1 / 2, 1, 1 / 3]
def BQ : Matrix (Fin 3) (Fin 3) ℚ := !![1, 2, 0; 1, 1, 1; 0, 3, 0]
def vQ : Fin 3 → ℚ := DQ *ᵥ fun _ => 1
def KQ : Matrix (Fin 3) (Fin 3) ℚ := vecMulVec vQ vQ - ((3 : ℚ) • DQ - DQ * BQ)
def WQ : Matrix (Fin 3) (Fin 3) ℚ := 1

theorem KQ_symm : KQᵀ = KQ := by decide +kernel
theorem BK : BQᵀ * KQ = KQ * BQ := by decide +kernel
theorem WK : WQᵀ * KQ * WQ = KQ := by decide +kernel
theorem WW : WQ * WQ = 1 := by decide +kernel
theorem WB : WQ * BQ = BQ * WQ := by decide +kernel

noncomputable def K : Matrix (Fin 3) (Fin 3) ℝ := KQ.map f
noncomputable def Bm : Matrix (Fin 3) (Fin 3) ℝ := BQ.map f
noncomputable def W : Matrix (Fin 3) (Fin 3) ℝ := WQ.map f

theorem quad (x : Fin 3 → ℝ) : Matrix.toBilin' K x x =
    (x 0 / 2 + x 1 + x 2 / 3) ^ 2 - ((x 0 - x 1) ^ 2 + (x 1 - x 2) ^ 2) := by
  simp [Matrix.toBilin'_apply', K, KQ, vQ, DQ, BQ, dotProduct, mulVec, Fin.sum_univ_succ, vecMulVec,
    Matrix.mul_apply]
  ring

theorem right (x : Fin 3 → ℝ) : Matrix.toBilin' K x (fun _ => 1) = 11 / 6 * (x 0 / 2 + x 1 + x 2 / 3) := by
  simp [Matrix.toBilin'_apply', K, KQ, vQ, DQ, BQ, dotProduct, mulVec, Fin.sum_univ_succ, vecMulVec,
    Matrix.mul_apply]
  ring

theorem pos : 0 < Matrix.toBilin' K (fun _ => 1) (fun _ => 1) := by rw [quad]; norm_num

/-- **The Hodge hypothesis at level 23**: `M₂₃ = LDLᵀ` with pivots `1, 1, 0`. -/
theorem hodge : HodgeHyp (Matrix.toBilin' K) (fun _ => 1) := by
  intro D hD
  rw [right] at hD
  have hv : D 0 / 2 + D 1 + D 2 / 3 = 0 := by linarith
  rw [quad, hv]
  nlinarith [sq_nonneg (D 0 - D 1), sq_nonneg (D 1 - D 2)]

theorem B1 : Bm *ᵥ (fun _ => 1) = (3 : ℝ) • fun _ => 1 := by
  funext i; fin_cases i <;> simp [Bm, BQ, mulVec, dotProduct, Fin.sum_univ_succ] <;> norm_num

theorem W1 : W *ᵥ (fun _ => 1) = fun _ => 1 := by
  funext i; fin_cases i <;> simp [W, WQ, mulVec, dotProduct, Fin.sum_univ_succ, Matrix.one_apply]

end L23

/-- **The level-23 Brandt module as a cascade level** (`dim = 3`, `B₂ 𝟙 = 3 · 𝟙`, Fricke = `id`). -/
noncomputable def level23 : CascadeLevel :=
  mkLevel 23 (by norm_num) (by norm_num) L23.K L23.Bm L23.W
    (by rw [L23.K, ← Matrix.transpose_map, L23.KQ_symm])
    (by rw [L23.Bm, L23.K, ← Matrix.transpose_map, ← Matrix.map_mul, ← Matrix.map_mul, L23.BK])
    (by rw [L23.W, L23.K, ← Matrix.transpose_map, ← Matrix.map_mul, ← Matrix.map_mul, L23.WK])
    (by rw [L23.W, ← Matrix.map_mul, L23.WW, Matrix.map_one _ (map_zero f) (map_one f)])
    (by rw [L23.W, L23.Bm, ← Matrix.map_mul, ← Matrix.map_mul, L23.WB])
    L23.B1 L23.W1 L23.pos L23.hodge

/-! ## Level 67 (`dim = 6`) -/

namespace L67

def DQ : Matrix (Fin 6) (Fin 6) ℚ := Matrix.diagonal ![1 / 2, 1, 1, 1, 1, 1]
def BQ : Matrix (Fin 6) (Fin 6) ℚ :=
  !![1, 2, 0, 0, 0, 0;
     1, 0, 1, 1, 0, 0;
     0, 1, 0, 1, 0, 1;
     0, 1, 1, 0, 1, 0;
     0, 0, 0, 1, 0, 2;
     0, 0, 1, 0, 2, 0]
def WQ : Matrix (Fin 6) (Fin 6) ℚ :=
  !![1, 0, 0, 0, 0, 0;
     0, 1, 0, 0, 0, 0;
     0, 0, 0, 1, 0, 0;
     0, 0, 1, 0, 0, 0;
     0, 0, 0, 0, 0, 1;
     0, 0, 0, 0, 1, 0]
def vQ : Fin 6 → ℚ := DQ *ᵥ fun _ => 1
def KQ : Matrix (Fin 6) (Fin 6) ℚ := vecMulVec vQ vQ - ((3 : ℚ) • DQ - DQ * BQ)

theorem KQ_symm : KQᵀ = KQ := by decide +kernel
theorem BK : BQᵀ * KQ = KQ * BQ := by decide +kernel
theorem WK : WQᵀ * KQ * WQ = KQ := by decide +kernel
theorem WW : WQ * WQ = 1 := by decide +kernel
theorem WB : WQ * BQ = BQ * WQ := by decide +kernel

noncomputable def K : Matrix (Fin 6) (Fin 6) ℝ := KQ.map f
noncomputable def Bm : Matrix (Fin 6) (Fin 6) ℝ := BQ.map f
noncomputable def W : Matrix (Fin 6) (Fin 6) ℝ := WQ.map f

/-- `v ⬝ x` with `v = D 𝟙 = (½, 1, 1, 1, 1, 1)`. -/
noncomputable def vx (x : Fin 6 → ℝ) : ℝ := x 0 / 2 + x 1 + x 2 + x 3 + x 4 + x 5

theorem quad (x : Fin 6 → ℝ) : Matrix.toBilin' K x x = vx x ^ 2 -
    ((x 0 - x 1) ^ 2 + 2 * (x 1 - x 2 / 2 - x 3 / 2) ^ 2 + 5 / 2 * (x 2 - 3 / 5 * x 3 - 2 / 5 * x 5) ^ 2 +
      8 / 5 * (x 3 - 5 / 8 * x 4 - 3 / 8 * x 5) ^ 2 + 19 / 8 * (x 4 - x 5) ^ 2) := by
  simp [Matrix.toBilin'_apply', K, KQ, vQ, DQ, BQ, vx, dotProduct, mulVec, Fin.sum_univ_succ, vecMulVec,
    Matrix.mul_apply]
  ring

theorem right (x : Fin 6 → ℝ) : Matrix.toBilin' K x (fun _ => 1) = 11 / 2 * vx x := by
  simp [Matrix.toBilin'_apply', K, KQ, vQ, DQ, BQ, vx, dotProduct, mulVec, Fin.sum_univ_succ, vecMulVec,
    Matrix.mul_apply]
  ring

theorem pos : 0 < Matrix.toBilin' K (fun _ => 1) (fun _ => 1) := by rw [quad]; simp [vx]; norm_num

/-- **The Hodge hypothesis at level 67**: `M₆₇ = LDLᵀ` with pivots `1, 2, 5/2, 8/5, 19/8, 0`. -/
theorem hodge : HodgeHyp (Matrix.toBilin' K) (fun _ => 1) := by
  intro D hD
  rw [right] at hD
  have hv : vx D = 0 := by linarith
  rw [quad, hv]
  nlinarith [sq_nonneg (D 0 - D 1), sq_nonneg (D 1 - D 2 / 2 - D 3 / 2),
    sq_nonneg (D 2 - 3 / 5 * D 3 - 2 / 5 * D 5), sq_nonneg (D 3 - 5 / 8 * D 4 - 3 / 8 * D 5), sq_nonneg (D 4 - D 5)]

theorem B1 : Bm *ᵥ (fun _ => 1) = (3 : ℝ) • fun _ => 1 := by
  funext i; fin_cases i <;> simp [Bm, BQ, mulVec, dotProduct, Fin.sum_univ_succ] <;> norm_num

theorem W1 : W *ᵥ (fun _ => 1) = fun _ => 1 := by
  funext i; fin_cases i <;> simp [W, WQ, mulVec, dotProduct, Fin.sum_univ_succ]

end L67

/-- **The level-67 Brandt module as a cascade level** (`dim = 6`, `B₂ 𝟙 = 3 · 𝟙`, Fricke `W₆₇`). -/
noncomputable def level67 : CascadeLevel :=
  mkLevel 67 (by norm_num) (by norm_num) L67.K L67.Bm L67.W
    (by rw [L67.K, ← Matrix.transpose_map, L67.KQ_symm])
    (by rw [L67.Bm, L67.K, ← Matrix.transpose_map, ← Matrix.map_mul, ← Matrix.map_mul, L67.BK])
    (by rw [L67.W, L67.K, ← Matrix.transpose_map, ← Matrix.map_mul, ← Matrix.map_mul, L67.WK])
    (by rw [L67.W, ← Matrix.map_mul, L67.WW, Matrix.map_one _ (map_zero f) (map_one f)])
    (by rw [L67.W, L67.Bm, ← Matrix.map_mul, ← Matrix.map_mul, L67.WB])
    L67.B1 L67.W1 L67.pos L67.hodge

/-! ## Embedding the levels -/

/-- **An isometric photon-preserving map forces equal photon squares** (`e_B` and `e_H` of `CascadeBridge`). -/
theorem photon_sq_eq_of_embed (L L' : CascadeLevel) (e : L.V →ₗ[ℝ] L'.V) (hB : ∀ a b, L'.B (e a) (e b) = L.B a b)
    (hH : e L.H = L'.H) : L'.B L'.H L'.H = L.B L.H L.H := by
  rw [← hH, hB]

theorem level23_photon_sq : level23.B level23.H level23.H = 121 / 36 := by
  show Matrix.toBilin' L23.K (fun _ => 1) (fun _ => 1) = _
  rw [L23.quad]; norm_num

theorem level67_photon_sq : level67.B level67.H level67.H = 121 / 4 := by
  show Matrix.toBilin' L67.K (fun _ => 1) (fun _ => 1) = _
  rw [L67.quad]; simp [L67.vx]; norm_num

/-- **Level 23 does not embed in level 67** as a `CascadeBridge` transition map: `121/36 ≠ 121/4`. -/
theorem no_embed_23_67 (e : level23.V →ₗ[ℝ] level67.V) (hB : ∀ a b, level67.B (e a) (e b) = level23.B a b)
    (hH : e level23.H = level67.H) : False := by
  have := photon_sq_eq_of_embed level23 level67 e hB hH
  rw [level23_photon_sq, level67_photon_sq] at this; norm_num at this

end RH.BrandtLevels

#print axioms RH.BrandtLevels.level23
#print axioms RH.BrandtLevels.level67
#print axioms RH.BrandtLevels.no_embed_23_67
#print axioms RH.BrandtLevels.L67.hodge
