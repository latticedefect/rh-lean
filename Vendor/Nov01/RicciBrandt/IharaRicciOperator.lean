-- VENDORED from intake/raw/plans_2026-11-01/ricci_brandt/IharaRicciOperator.lean@ccc75e8 (whole file, as ported to the pin in ricci_brandt/NOTES.md): the module laid out at Gate A as Plans.Nov01.RicciBrandt.IharaRicciOperator, minus the
-- declarations frozen in [], namespaces {'ClassicalRH': 'RH.Thesis', 'RHClose': 'RH.Thesis', 'RiemannHypothesis': 'RH.Thesis', 'Framework': 'RH.Thesis.Framework', 'RicciBrandt167': 'RH.Thesis.RicciBrandt167'} applied, node theorems renamed `_vendored`.
-- Generator: scripts/pipeline/vendor.py unit23w2. Do not edit; regenerate.
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic

/-!
# Ihara and Ricci act on the same Hecke operator (tower-free port)

Source: thesis `RHClose/IharaRicciOperator.lean` (lean_flt_base/rhclose_port copy, byte-identical to lean_rh_final).
The source states everything over a carrier tower `S : InvolutedHeckeTower H p` (`complexTooth S q`,
`complexEndpoint S = complexTooth S p`), whose import cone (`ComplexPrimeEndpoint`, `MovingBrandtVariance`, ... 141k
lines, with SpherePacking and PrimeNumberTheoremAnd) is not portable, and a tower needs `T n` for EVERY `n`, whereas
the level-167 object in the DAG is the single operator `T_2` (`brandt167`). So this port is TOWER-FREE:

* `complexTooth S q`  becomes a matrix `T : Matrix (Fin H) (Fin H) ℂ` (an argument);
* `S.toHeckeTower.ward_prime q hq hgood` becomes the hypothesis `hward : T *ᵥ 1 = (q+1) • 1`;
* `complexEndpoint S` becomes a matrix `E` with `hE : E * T = T * E` (`complexTooth_commute S p q`);
* `complexTooth_commute S p q` for the iterates becomes the same commutation hypothesis.

The definitions (`heckeLaplacian`, `iharaPencil`, `ricciStep`) and every proof are the source's, the statements are the
source's with those substitutions. CUT: `normalized_ricciStep_eq_markov` (needs `goodPrimeMarkov`,
`canonicalNormalizedHeckeLift`, `eichlerNormalization` from `MovingBrandtVariance`/`JacquetLanglandsAdelicLift`).

The degree `q+1` is the Ward degree only at good primes. The ±endpoint labels follow `T_p`. No Kerr evolution equation
is assumed here.
-/

namespace RH.Thesis.IharaRicciOperator

open Matrix

noncomputable section
variable {H : ℕ}

def heckeLaplacian (T : Matrix (Fin H) (Fin H) ℂ) (q : ℕ) :
    Matrix (Fin H) (Fin H) ℂ :=
  ((q : ℂ) + 1) • 1 - T

def iharaPencil (T : Matrix (Fin H) (Fin H) ℂ) (q : ℕ) (u : ℂ) :
    Matrix (Fin H) (Fin H) ℂ :=
  1 - u • T + ((q : ℂ) * u ^ 2) • 1

/-- The matrix form of the existing flow `x ↦ x - dt • L x`. -/
def ricciStep (T : Matrix (Fin H) (Fin H) ℂ) (q : ℕ) (dt : ℂ) :
    Matrix (Fin H) (Fin H) ℂ := 1 - dt • heckeLaplacian T q

theorem pencil_eq_shifted_laplacian (T : Matrix (Fin H) (Fin H) ℂ)
    (q : ℕ) (u : ℂ) :
    iharaPencil T q u = u • heckeLaplacian T q +
      ((1 - u) * (1 - (q : ℂ) * u)) • 1 := by
  ext i j
  by_cases h : i = j <;>
    simp [iharaPencil, heckeLaplacian, Matrix.one_apply, h] <;> ring

theorem ricciStep_mulVec (T : Matrix (Fin H) (Fin H) ℂ)
    (q : ℕ) (dt : ℂ) (v : Fin H → ℂ) :
    ricciStep T q dt *ᵥ v = v - dt • (heckeLaplacian T q *ᵥ v) := by
  simp [ricciStep, Matrix.sub_mulVec, Matrix.smul_mulVec]

/-- The carrier's Ward law identifies the fixed flow mode. -/
theorem laplacian_kills_photon (T : Matrix (Fin H) (Fin H) ℂ) {q : ℕ}
    (hward : T *ᵥ (fun _ => (1 : ℂ)) = ((q : ℂ) + 1) • (fun _ => (1 : ℂ))) :
    heckeLaplacian T q *ᵥ (fun _ => (1 : ℂ)) = 0 := by
  simp [heckeLaplacian, Matrix.sub_mulVec, Matrix.smul_mulVec, hward]

/-- The photon factor of the Ihara pencil is exactly `(1-u)(1-qu)`;
the same mode is the flow-fixed kernel mode. -/
theorem pencil_photon_factor (T : Matrix (Fin H) (Fin H) ℂ) {q : ℕ}
    (hward : T *ᵥ (fun _ => (1 : ℂ)) = ((q : ℂ) + 1) • (fun _ => (1 : ℂ))) (u : ℂ) :
    iharaPencil T q u *ᵥ (fun _ => (1 : ℂ)) =
      ((1 - u) * (1 - (q : ℂ) * u)) • (fun _ => (1 : ℂ)) := by
  rw [pencil_eq_shifted_laplacian, Matrix.add_mulVec, Matrix.smul_mulVec,
    laplacian_kills_photon T hward]
  simp [Matrix.smul_mulVec]

theorem endpoint_commutes_laplacian (T E : Matrix (Fin H) (Fin H) ℂ) (q : ℕ)
    (hE : E * T = T * E) :
    Commute E (heckeLaplacian T q) := by
  change E * heckeLaplacian T q = heckeLaplacian T q * E
  simp only [heckeLaplacian, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul, hE]

theorem endpoint_commutes_ricciIter (T E : Matrix (Fin H) (Fin H) ℂ)
    (q : ℕ) (hE : E * T = T * E) (dt : ℂ) (k : ℕ) :
    Commute E (ricciStep T q dt ^ k) := by
  apply Commute.pow_right
  change E * ricciStep T q dt = ricciStep T q dt * E
  simp only [ricciStep, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul,
    (endpoint_commutes_laplacian T E q hE).eq]

/-- In particular, the two ±`T_p` subspaces are preserved
by every iterate. -/
theorem ricciIter_preserves_endpoint_mode (T E : Matrix (Fin H) (Fin H) ℂ)
    (q : ℕ) (hE : E * T = T * E) (dt ε : ℂ) (k : ℕ) (v : Fin H → ℂ)
    (hv : E *ᵥ v = ε • v) :
    E *ᵥ (ricciStep T q dt ^ k *ᵥ v) =
      ε • (ricciStep T q dt ^ k *ᵥ v) := by
  rw [Matrix.mulVec_mulVec, (endpoint_commutes_ricciIter T E q hE dt k).eq,
    ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_smul]

theorem ricciStep_eq_scaled_tooth (T : Matrix (Fin H) (Fin H) ℂ) (q : ℕ) :
    ricciStep T q (1 / ((q : ℂ) + 1)) =
      (1 / ((q : ℂ) + 1)) • T := by
  have hq : (q : ℂ) + 1 ≠ 0 := by
    exact_mod_cast (show q + 1 ≠ 0 by omega)
  ext i j
  simp only [ricciStep, heckeLaplacian, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  field_simp
  <;> ring

/-- Choosing `dt = 1/(q+1)` makes the mode's flow ratio `λ/(q+1)`.
The Ramanujan interval therefore supplies one strict Banach factor for
every outer level on which that interval has been proved. -/
theorem ramanujan_mode_contraction {q lam : ℝ} (hq : 1 < q)
    (hlam : |lam| ≤ 2 * Real.sqrt q) :
    |1 - (1 / (q + 1)) * (q + 1 - lam)| ≤ 2 * Real.sqrt q / (q + 1) ∧
      2 * Real.sqrt q / (q + 1) < 1 := by
  have hd : 0 < q + 1 := by linarith
  have heq : 1 - (1 / (q + 1)) * (q + 1 - lam) = lam / (q + 1) := by
    field_simp
    <;> ring
  rw [heq, abs_div, abs_of_pos hd]
  refine ⟨div_le_div_of_nonneg_right hlam hd.le, ?_⟩
  rw [div_lt_one hd]
  have hs := Real.sq_sqrt (show 0 ≤ q by linarith)
  have hsq : 1 < Real.sqrt q := (Real.lt_sqrt (by norm_num)).2 (by nlinarith)
  nlinarith [sq_pos_of_pos (sub_pos.mpr hsq)]

end
end RH.Thesis.IharaRicciOperator
