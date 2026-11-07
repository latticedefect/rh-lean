import Mathlib.LinearAlgebra.Matrix.Permutation
import Definitions.Def_RH_Thesis_Ramanujan167
import Definitions.Def_RH_Thesis_GoldenFive
import Definitions.Def_RH_Triangle_SheetSwap

/-! Scratch (not filed): the one proposed definition, then the six SheetSwap statements as the vendored module spells them. -/

namespace RH.Thesis.FLT167

/-- The permutation matrix of the Frobenius flip on the 15 classes. -/
def frobMat : Matrix (Fin 15) (Fin 15) ℤ := RH.Thesis.Ramanujan167.frob167.permMatrix ℤ

end RH.Thesis.FLT167

open Matrix

namespace RH.SheetSwap

section InstanceW

open RH.Thesis.FLT167

theorem W_gold1 : frobMat *ᵥ RH.Thesis.GoldenFive.gold1 = -RH.Thesis.GoldenFive.gold1 := by sorry

theorem W_gold2 : frobMat *ᵥ RH.Thesis.GoldenFive.gold2 = -RH.Thesis.GoldenFive.gold2 := by sorry

theorem W_iotaK (v : Fin 2 → K5) : castZ frobMat *ᵥ iotaK v = (-1 : K5) • iotaK v := by sorry

theorem sigma_comm_W (v : Fin 15 → K5) : sigmaV (castZ frobMat *ᵥ v) = castZ frobMat *ᵥ sigmaV v := by sorry

theorem sigma_ne_W :
    sigmaV (iotaK (E r5 Xb *ᵥ castV ![1, 0])) ≠ castZ frobMat *ᵥ iotaK (E r5 Xb *ᵥ castV ![1, 0]) := by sorry

end InstanceW

open RH.Thesis.GoldenFive in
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
      GD.imageSum 5 x = 4 / 5 * Uf x) := by sorry

end RH.SheetSwap
