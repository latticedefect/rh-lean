import Mathlib

/-!
# The thesis's factorisation `charpoly B₂(167) = (T − 3)(T² + T − 1) Q_b(T)`, checked as `p(B) = 0` (connect_groups, 2026-11-01)
**Source (the thesis):** `new-physics/thesis_final/lean/Framework/OrbitPolynomials/QbCoreIdentities.lean` (`Q_b` of degree 12 and its
evaluations; its "Open follow-up" lists the full charpoly identity as not done: "needs the matrix-level charpoly machinery, heavy").
Here: with `B = brandt167` and `Q_b` the thesis's coefficients, kernel-checked

* `charpoly_factor_annihilates`: `(B − 3)(B² + B − 1) Q_b(B) = 0` — so the minimal polynomial divides `(T − 3)(T² + T − 1) Q_b(T)`
  (degree 15 = the size of `B`); this is the strongest form feasible by kernel evaluation (that it *equals* the characteristic
  polynomial is Sage-verified in the thesis and needs charpoly machinery here);
* `trace_B = 4` (the `T¹⁴` coefficient of the factored form is `−3 + 1 − 2 = −4`);
* the evaluations `Q_b(−1) = 1`, `Q_b(0) = 9`, `Q_b(1) = −47`, `Q_b(2) = 13`, `Q_b'(0) = 120`, `Q_b'(1) = 54`;
* `Q_b'(0) = 120 = Σ E₈ exponents` (`E8Arithmetic.e8Exponents_sum`) and `Q_b'(1) = 54 = 2·27`.
**Status of the last two: equalities of integers, no mechanism known — numerology.** The coefficient of `T` in a degree-12
polynomial with coefficients up to ~400 equalling 120 is not improbable among the dozens of integers one can read off.
Mathlib only. Intake (not built).
-/

open Matrix

namespace RH.Connect.BrandtCharpoly

def brandt167 : Matrix (Fin 15) (Fin 15) ℤ := !![1, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0; 1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
  0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0; 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0;
  0, 0, 0, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0;
  0, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 1, 0;
  0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0; 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0;
  0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 1; 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
  0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 0; 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 1;
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1]

/-- `Q_b` coefficients, highest degree first (thesis Appendix A.1). -/
def qbCoeffs : List ℤ := [1, -2, -17, 33, 103, -189, -277, 447, 363, -433, -205, 120, 9]

/-- Horner evaluation of a coefficient list (highest degree first) at a matrix. -/
def evalMat {n : ℕ} (cs : List ℤ) (B : Matrix (Fin n) (Fin n) ℤ) : Matrix (Fin n) (Fin n) ℤ :=
  cs.foldl (fun acc c => acc * B + c • (1 : Matrix (Fin n) (Fin n) ℤ)) 0

def evalInt (cs : List ℤ) (t : ℤ) : ℤ := cs.foldl (fun acc c => acc * t + c) 0

/-- Derivative coefficients (highest first) of a polynomial given highest first. -/
def derivCoeffs (cs : List ℤ) : List ℤ :=
  (cs.dropLast).zipWith (fun c k => c * k) ((List.range cs.length).reverse.dropLast.map (fun k => (k : ℤ)))

theorem charpoly_factor_annihilates :
    (brandt167 - 3 • 1) * (brandt167 * brandt167 + brandt167 - 1) * evalMat qbCoeffs brandt167 = 0 := by
  decide +kernel

theorem trace_B : brandt167.trace = 4 := by decide +kernel

theorem qb_evals : evalInt qbCoeffs (-1) = 1 ∧ evalInt qbCoeffs 0 = 9 ∧ evalInt qbCoeffs 1 = -47 ∧ evalInt qbCoeffs 2 = 13 := by
  decide +kernel

theorem qb_deriv_evals : evalInt (derivCoeffs qbCoeffs) 0 = 120 ∧ evalInt (derivCoeffs qbCoeffs) 1 = 54 := by
  decide +kernel

/-- The golden factor on its own: `B` is *not* annihilated by `T² + T − 1` (the golden sector is a proper summand). -/
theorem golden_factor_not_global : brandt167 * brandt167 + brandt167 - 1 ≠ 0 := by decide +kernel

end RH.Connect.BrandtCharpoly
