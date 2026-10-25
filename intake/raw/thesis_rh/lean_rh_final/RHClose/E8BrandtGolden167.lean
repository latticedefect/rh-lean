import RiemannHypothesis.GoldenTerminiLeech
import RHClose.FaceBrandtMetric167
import RHClose.FrickeOddGoldenTransport167
import RHClose.BrandtVEdgeTrace

/-!
# An actual finite E8 golden plane inside the level-167 Brandt packet

The E8 clock's integral golden operator has a two-coordinate cyclic plane
with Gram `8 I` in the stored four-times-lattice metric. Scaling that plane
by `1/2` gives Gram `2 I`, exactly the reciprocal-Eichler Gram of the
existing Brandt golden basis at level 167. Both planes carry the same
symmetric golden companion operator.

This is a finite q=2 metric/operator bridge. It is not an all-level Hecke
intertwiner, a color-moment limit, or an RH proof.
-/

namespace RHClose.E8BrandtGolden167

open Matrix RiemannHypothesis.GoldenTermini
  RiemannHypothesis.GoldenTerminiLeech
open RHClose.FaceBrandtMetric167 RHClose.MetricCovariantGolden
open RHClose.FrickeOddGoldenTransport167 RHClose.InvoluteQToP
open RHClose.InvolutedBornWave
open RHClose.BrandtVEdgeTrace
open scoped BigOperators

noncomputable section

/-- The E8 root coordinates `e₁,e₅` form an orthogonal cyclic golden pair. -/
def e8GoldenBasisZ : Matrix (Fin 8) (Fin 2) ℤ :=
  !![0, 0;
     1, 0;
     0, 0;
     0, 0;
     0, 0;
     0, 1;
     0, 0;
     0, 0]

def goldenOperatorZ : Matrix (Fin 2) (Fin 2) ℤ :=
  !![0, -1; -1, -1]

theorem e8GoldenBasis_intertwines_int :
    theta_E8ᵀ * e8GoldenBasisZ = e8GoldenBasisZ * goldenOperatorZ := by
  decide +kernel

theorem e8GoldenBasis_gram_int :
    e8GoldenBasisZᵀ * G_E8 * e8GoldenBasisZ =
      (8 : ℤ) • (1 : Matrix (Fin 2) (Fin 2) ℤ) := by
  decide +kernel

/-- The certified integral E8 clock commutes with its golden polynomial. -/
theorem e8Clock_commutes_theta_int :
    A_E8ᵀ * theta_E8ᵀ = theta_E8ᵀ * A_E8ᵀ := by
  decide +kernel

/-- The other golden node is the image of the selected plane under the
integral order-five E8 clock. -/
def otherE8GoldenBasisZ : Matrix (Fin 8) (Fin 2) ℤ :=
  A_E8ᵀ * e8GoldenBasisZ

theorem otherE8GoldenBasisZ_ne :
    otherE8GoldenBasisZ ≠ e8GoldenBasisZ := by
  intro h
  have hentry := congrArg (fun X : Matrix (Fin 8) (Fin 2) ℤ => X 0 0) h
  norm_num [otherE8GoldenBasisZ, A_E8, e8GoldenBasisZ,
    Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_succ] at hentry

theorem otherE8GoldenBasis_intertwines_int :
    theta_E8ᵀ * otherE8GoldenBasisZ =
      otherE8GoldenBasisZ * goldenOperatorZ := by
  unfold otherE8GoldenBasisZ
  calc
    theta_E8ᵀ * (A_E8ᵀ * e8GoldenBasisZ) =
        A_E8ᵀ * (theta_E8ᵀ * e8GoldenBasisZ) := by
          rw [← Matrix.mul_assoc, ← Matrix.mul_assoc,
            ← e8Clock_commutes_theta_int]
    _ = A_E8ᵀ * (e8GoldenBasisZ * goldenOperatorZ) := by
          rw [e8GoldenBasis_intertwines_int]
    _ = (A_E8ᵀ * e8GoldenBasisZ) * goldenOperatorZ := by
          rw [Matrix.mul_assoc]

theorem otherE8GoldenBasis_gram_int :
    otherE8GoldenBasisZᵀ * G_E8 * otherE8GoldenBasisZ =
      (8 : ℤ) • (1 : Matrix (Fin 2) (Fin 2) ℤ) := by
  unfold otherE8GoldenBasisZ
  rw [Matrix.transpose_mul, Matrix.transpose_transpose]
  calc
    (e8GoldenBasisZᵀ * A_E8) * G_E8 *
        (A_E8ᵀ * e8GoldenBasisZ) =
      e8GoldenBasisZᵀ * (A_E8 * G_E8 * A_E8ᵀ) *
        e8GoldenBasisZ := by simp only [Matrix.mul_assoc]
    _ = e8GoldenBasisZᵀ * G_E8 * e8GoldenBasisZ := by
          rw [A_E8_isometry]
    _ = _ := e8GoldenBasis_gram_int

/-- The corresponding real matrices, ready for the Brandt comparison. -/
def e8GoldenBasisR : Matrix (Fin 8) (Fin 2) ℝ :=
  e8GoldenBasisZ.map (Int.cast : ℤ → ℝ)

def e8ThetaR : Matrix (Fin 8) (Fin 8) ℝ :=
  theta_E8.map (Int.cast : ℤ → ℝ)

def e8GramR : Matrix (Fin 8) (Fin 8) ℝ :=
  G_E8.map (Int.cast : ℤ → ℝ)

def e8ClockR : Matrix (Fin 8) (Fin 8) ℝ :=
  A_E8ᵀ.map (Int.cast : ℤ → ℝ)

theorem e8ClockR_commutes_theta :
    e8ClockR * e8ThetaRᵀ = e8ThetaRᵀ * e8ClockR := by
  have hcast := congrArg (Int.castRingHom ℝ).mapMatrix
    e8Clock_commutes_theta_int
  simp only [RingHom.mapMatrix_apply] at hcast
  rw [Matrix.map_mul, Matrix.map_mul] at hcast
  simpa [e8ClockR, e8ThetaR, Matrix.transpose_apply] using hcast

theorem e8GoldenBasis_intertwines :
    e8ThetaRᵀ * e8GoldenBasisR =
      e8GoldenBasisR * goldenOperator := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [e8ThetaR, e8GoldenBasisR, theta_E8,
      e8GoldenBasisZ, goldenOperator, Matrix.mul_apply,
      Matrix.transpose_apply, Fin.sum_univ_succ]

theorem e8GoldenBasis_gram :
    e8GoldenBasisRᵀ * e8GramR * e8GoldenBasisR =
      (8 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [e8GoldenBasisR, e8GramR, G_E8,
      e8GoldenBasisZ, Matrix.mul_apply, Matrix.transpose_apply,
      Fin.sum_univ_succ]

/-- The E8 plane scaled to the Brandt reciprocal-Eichler metric. -/
def e8ScaledBasis : Matrix (Fin 8) (Fin 2) ℝ :=
  (1 / 2 : ℝ) • e8GoldenBasisR

theorem e8ScaledBasis_gram :
    e8ScaledBasisᵀ * e8GramR * e8ScaledBasis =
      (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  simp only [e8ScaledBasis, Matrix.transpose_smul,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rw [e8GoldenBasis_gram]
  simp only [smul_smul]
  module

theorem e8ScaledBasis_intertwines :
    e8ThetaRᵀ * e8ScaledBasis = e8ScaledBasis * goldenOperator := by
  unfold e8ScaledBasis
  rw [Matrix.mul_smul, Matrix.smul_mul, e8GoldenBasis_intertwines]

/-- Metric-corrected partial map from the E8 ambient coordinates to the
selected two-dimensional Brandt golden packet. -/
def e8ToBrandt167 : Matrix (Fin 15) (Fin 8) ℝ :=
  (1 / 2 : ℝ) •
    (brandtGoldenBasis167 * e8ScaledBasisᵀ * e8GramR)

/-- The map sends the two scaled E8 golden columns to the already-certified
Brandt golden columns exactly. -/
theorem e8ToBrandt167_on_golden_basis :
    e8ToBrandt167 * e8ScaledBasis = brandtGoldenBasis167 := by
  unfold e8ToBrandt167
  rw [Matrix.smul_mul]
  have hcore :
      (brandtGoldenBasis167 * e8ScaledBasisᵀ * e8GramR) *
          e8ScaledBasis = (2 : ℝ) • brandtGoldenBasis167 := by
    calc
      _ = brandtGoldenBasis167 *
            (e8ScaledBasisᵀ * e8GramR * e8ScaledBasis) := by
              simp only [Matrix.mul_assoc]
      _ = brandtGoldenBasis167 *
            ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
            rw [e8ScaledBasis_gram]
      _ = (2 : ℝ) • brandtGoldenBasis167 := by
            rw [Matrix.mul_smul, Matrix.mul_one]
  rw [hcore, smul_smul]
  norm_num

/-- The E8 and Brandt selected planes carry exactly the same metric Gram. -/
theorem e8Brandt167_golden_metric_match :
    e8ScaledBasisᵀ * e8GramR * e8ScaledBasis =
      brandtGoldenBasis167ᵀ * reciprocalEichlerGram167 *
        brandtGoldenBasis167 := by
  rw [e8ScaledBasis_gram, brandtGoldenBasis167_reciprocalGram]

/-- The explicit transfer respects the golden operator on the selected
E8 plane at `q=2`. No all-index Hecke claim is made. -/
theorem e8ToBrandt167_intertwines_on_golden_plane :
    ClassicalRH.Confluence.EichlerMetric.B167R *
        (e8ToBrandt167 * e8ScaledBasis) =
      e8ToBrandt167 * (e8ThetaRᵀ * e8ScaledBasis) := by
  rw [e8ToBrandt167_on_golden_basis, e8ScaledBasis_intertwines,
    ← Matrix.mul_assoc, e8ToBrandt167_on_golden_basis,
    brandtGoldenBasis167_intertwines]

/-- Once an actual compatible level-167 Hecke tower is supplied, the E8
golden-plane map intertwines *every* Hecke index, not only `q=2`. The induced
E8-side action is the already-proved Fricke-odd restriction of that same
operator. The tower and endpoint identification are genuine hypotheses. -/
theorem e8ToBrandt167_intertwines_all_of_tower
    (S : InvolutedHeckeTower 15 167)
    (hlevel : realHeckeMatrix S 167 = fricke167R) (n : ℕ) :
    realHeckeMatrix S n * (e8ToBrandt167 * e8ScaledBasis) =
      e8ToBrandt167 *
        (e8ScaledBasis * frickeOddRestriction (realHeckeMatrix S n)) := by
  rw [e8ToBrandt167_on_golden_basis, ← Matrix.mul_assoc,
    e8ToBrandt167_on_golden_basis]
  exact realHeckeMatrix_mul_brandtGoldenBasis167 S hlevel n

/-- The E8-side action extracted from the *same* all-index Brandt
restriction. Its coefficients are not independently constructed E8 Hecke
operators; they are the affine coefficients of the supplied tower. -/
def e8ShellOfTower (S : InvolutedHeckeTower 15 167) (n : ℕ) :
    Matrix (Fin 8) (Fin 8) ℝ :=
  let C := frickeOddRestriction (realHeckeMatrix S n)
  C 0 0 • (1 : Matrix (Fin 8) (Fin 8) ℝ) +
    (-C 0 1) • e8ThetaRᵀ

/-- The integral E8 clock transports every extracted shell action between
E8 nodes: a fixed-level all-index/color equivariance theorem. -/
theorem e8ClockR_commutes_shell_of_tower
    (S : InvolutedHeckeTower 15 167) (n : ℕ) :
    e8ClockR * e8ShellOfTower S n =
      e8ShellOfTower S n * e8ClockR := by
  unfold e8ShellOfTower
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul]
  rw [e8ClockR_commutes_theta]

theorem e8ShellOfTower_on_golden_basis
    (S : InvolutedHeckeTower 15 167)
    (hlevel : realHeckeMatrix S 167 = fricke167R)
    (htwo : realHeckeMatrix S 2 =
      ClassicalRH.Confluence.EichlerMetric.B167R) (n : ℕ) :
    e8ShellOfTower S n * e8ScaledBasis =
      e8ScaledBasis * frickeOddRestriction (realHeckeMatrix S n) := by
  let C := frickeOddRestriction (realHeckeMatrix S n)
  have hC := realHeckeMatrix_restriction_eq_goldenShell S hlevel htwo n
  change C = goldenShell (C 0 0) (-C 0 1) at hC
  unfold e8ShellOfTower
  dsimp only
  change (C 0 0 • (1 : Matrix (Fin 8) (Fin 8) ℝ) +
      (-C 0 1) • e8ThetaRᵀ) * e8ScaledBasis = e8ScaledBasis * C
  conv_rhs => rw [hC]
  simp only [goldenShell, Matrix.add_mul, Matrix.mul_add,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
    Matrix.mul_one, e8ScaledBasis_intertwines]

/-- Complete fixed-level composition: every supplied Hecke index on the
Brandt golden packet is the transport of the corresponding E8 affine shell
action on the selected E8 plane. -/
theorem e8ToBrandt167_intertwines_shell_all
    (S : InvolutedHeckeTower 15 167)
    (hlevel : realHeckeMatrix S 167 = fricke167R)
    (htwo : realHeckeMatrix S 2 =
      ClassicalRH.Confluence.EichlerMetric.B167R) (n : ℕ) :
    realHeckeMatrix S n * (e8ToBrandt167 * e8ScaledBasis) =
      e8ToBrandt167 * (e8ShellOfTower S n * e8ScaledBasis) := by
  rw [e8ShellOfTower_on_golden_basis S hlevel htwo n]
  exact e8ToBrandt167_intertwines_all_of_tower S hlevel n

/-- The E8 action of the *actual* V prime-power combination, assembled from
the all-index shell family already inside the supplied tower. -/
def e8VShellOfTower (S : InvolutedHeckeTower 15 167)
    (q a : ℕ) : Matrix (Fin 8) (Fin 8) ℝ :=
  if a = 1 then e8ShellOfTower S q
  else e8ShellOfTower S (q ^ a) - e8ShellOfTower S (q ^ (a - 2))

theorem e8ClockR_commutes_vShell_of_tower
    (S : InvolutedHeckeTower 15 167) (q a : ℕ) :
    e8ClockR * e8VShellOfTower S q a =
      e8VShellOfTower S q a * e8ClockR := by
  by_cases ha : a = 1
  · simpa [e8VShellOfTower, ha] using
      e8ClockR_commutes_shell_of_tower S q
  · simp only [e8VShellOfTower, if_neg ha, Matrix.mul_sub, Matrix.sub_mul]
    rw [e8ClockR_commutes_shell_of_tower S (q ^ a),
      e8ClockR_commutes_shell_of_tower S (q ^ (a - 2))]

/-- Every prime-power V tooth is transported on the selected E8 plane,
without dropping its lower-power subtraction. This remains conditional on
the concrete level-167 all-index tower and its endpoint/T₂ identifications. -/
theorem e8ToBrandt167_intertwines_vShell_all
    (S : InvolutedHeckeTower 15 167)
    (hlevel : realHeckeMatrix S 167 = fricke167R)
    (htwo : realHeckeMatrix S 2 =
      ClassicalRH.Confluence.EichlerMetric.B167R) (q a : ℕ) :
    vHeckeMatrix S q a * (e8ToBrandt167 * e8ScaledBasis) =
      e8ToBrandt167 * (e8VShellOfTower S q a * e8ScaledBasis) := by
  by_cases ha : a = 1
  · simpa [vHeckeMatrix, e8VShellOfTower, ha] using
      e8ToBrandt167_intertwines_shell_all S hlevel htwo q
  · simp only [vHeckeMatrix, e8VShellOfTower, if_neg ha,
      Matrix.sub_mul, Matrix.mul_sub]
    rw [e8ToBrandt167_intertwines_shell_all S hlevel htwo (q ^ a),
      e8ToBrandt167_intertwines_shell_all S hlevel htwo (q ^ (a - 2))]

end

end RHClose.E8BrandtGolden167

#print axioms RHClose.E8BrandtGolden167.e8GoldenBasis_intertwines_int
#print axioms RHClose.E8BrandtGolden167.e8GoldenBasis_gram_int
#print axioms RHClose.E8BrandtGolden167.otherE8GoldenBasis_intertwines_int
#print axioms RHClose.E8BrandtGolden167.otherE8GoldenBasis_gram_int
#print axioms RHClose.E8BrandtGolden167.otherE8GoldenBasisZ_ne
#print axioms RHClose.E8BrandtGolden167.e8ScaledBasis_gram
#print axioms RHClose.E8BrandtGolden167.e8ScaledBasis_intertwines
#print axioms RHClose.E8BrandtGolden167.e8ToBrandt167_on_golden_basis
#print axioms RHClose.E8BrandtGolden167.e8Brandt167_golden_metric_match
#print axioms RHClose.E8BrandtGolden167.e8ToBrandt167_intertwines_on_golden_plane
#print axioms RHClose.E8BrandtGolden167.e8ToBrandt167_intertwines_all_of_tower
#print axioms RHClose.E8BrandtGolden167.e8ClockR_commutes_shell_of_tower
#print axioms RHClose.E8BrandtGolden167.e8ShellOfTower_on_golden_basis
#print axioms RHClose.E8BrandtGolden167.e8ToBrandt167_intertwines_shell_all
#print axioms RHClose.E8BrandtGolden167.e8ClockR_commutes_vShell_of_tower
#print axioms RHClose.E8BrandtGolden167.e8ToBrandt167_intertwines_vShell_all
