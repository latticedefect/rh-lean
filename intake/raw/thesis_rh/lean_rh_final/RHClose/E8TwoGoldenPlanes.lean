import RiemannHypothesis.GoldenTerminiLeech
import RHClose.MetricCovariantGolden

/-!
# Two orthogonal golden cyclic planes in the corpus E8 lattice

Exact root search in Sage receipt 315 found a second orthogonal E8 root pair
beside the first pair used by `E8BrandtGolden167`. The four integral columns
below are transcribed from that receipt. Their Gram and golden-clock action
are checked here by kernel reduction. At level 67 the second Brandt factor
uses the shifted operator `M-I`; a Hecke-commuting swap cannot exchange it
with the unshifted `M` factor because their spectra are disjoint.
-/

namespace RHClose.E8TwoGoldenPlanes

open Matrix RiemannHypothesis.GoldenTermini
open RHClose.MetricCovariantGolden

noncomputable section

/-- Columns: `e₁`, `e₅`, `(e₃+e₄+e₅+e₆)`, `(e₀+e₁)` in the
corpus E8 basis coordinates. -/
def twoGoldenBasisZ : Matrix (Fin 8) (Fin 4) ℤ :=
  !![0, 0, 0, 1;
     1, 0, 0, 1;
     0, 0, 0, 0;
     0, 0, 1, 0;
     0, 0, 1, 0;
     0, 1, 1, 0;
     0, 0, 1, 0;
     0, 0, 0, 0]

def twoGoldenActionZ : Matrix (Fin 4) (Fin 4) ℤ :=
  !![0, -1, 0, 0;
     -1, -1, 0, 0;
     0, 0, 0, -1;
     0, 0, -1, -1]

theorem twoGoldenBasis_gram :
    twoGoldenBasisZᵀ * G_E8 * twoGoldenBasisZ =
      (8 : ℤ) • (1 : Matrix (Fin 4) (Fin 4) ℤ) := by
  decide +kernel

theorem twoGoldenBasis_intertwines :
    theta_E8ᵀ * twoGoldenBasisZ =
      twoGoldenBasisZ * twoGoldenActionZ := by
  decide +kernel

/-- The unshifted and shifted golden factors at level 67 have no nonzero
intertwiner. In particular an invertible Hecke-commuting color swap cannot
exchange those two factors. -/
theorem no_intertwiner_to_shifted
    (X : Matrix (Fin 2) (Fin 2) ℝ)
    (hX : goldenOperator * X = X * (goldenOperator - 1)) :
    X = 0 := by
  have h00 := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℝ => A 0 0) hX
  have h01 := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℝ => A 0 1) hX
  have h10 := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℝ => A 1 0) hX
  have h11 := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℝ => A 1 1) hX
  simp [goldenOperator, Matrix.mul_apply, Fin.sum_univ_two] at h00 h01 h10 h11
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> linarith

end

end RHClose.E8TwoGoldenPlanes

#print axioms RHClose.E8TwoGoldenPlanes.twoGoldenBasis_gram
#print axioms RHClose.E8TwoGoldenPlanes.twoGoldenBasis_intertwines
#print axioms RHClose.E8TwoGoldenPlanes.no_intertwiner_to_shifted
