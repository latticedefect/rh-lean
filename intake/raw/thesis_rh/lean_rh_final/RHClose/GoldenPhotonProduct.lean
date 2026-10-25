import RHClose.GoldenPrimeArithmetic
import RHClose.Zeta5Photon
import Mathlib.NumberTheory.EulerProduct.DirichletLSeries

/-!
# The photon sum and prime product in golden-depth coordinates

This is an identity for the complete complex parameter family, Re s > 2,
not only its value at five. The omitted level factors are retained. It
reuses `HeckeLOperator.sigmaRestricted_eq_zeta` and Mathlib's actual Euler
product. At s=5 it connects directly to the existing Zeta5Photon result.
It makes no claim about zero locations outside the convergence half-plane.
-/

namespace RHClose.GoldenPhotonProduct

open Matrix RHClose.GoldenPrimeArithmetic RHClose.HeckeLOperator RHClose.Zeta5Photon

noncomputable section

def depthExponential (n : ℕ) (s : ℂ) : ℂ :=
  Complex.exp (-s * (logScale : ℂ) * (depth n : ℂ))

theorem depthExponential_eq {n : ℕ} (hn : n ≠ 0) (s : ℂ) :
    depthExponential n s = (n : ℂ) ^ (-s) := by
  have hlog : ((Real.log (n : ℝ) : ℝ) : ℂ) = Complex.log (n : ℂ) := by
    simp
  have hscale : (logScale : ℂ) * (depth n : ℂ) = Complex.log (n : ℂ) := by
    rw [← Complex.ofReal_mul, logScale_mul_depth, hlog]
  rw [depthExponential, Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hn),
    ← hscale]
  congr 1
  ring

def photonTerm (N n : ℕ) (s : ℂ) : ℂ :=
  if Nat.Coprime n N ∧ 0 < n then
    (ArithmeticFunction.sigma 1 n : ℂ) * depthExponential n s else 0

theorem photonTerm_eq (N n : ℕ) (s : ℂ) :
    photonTerm N n s = LSeries.term (sigmaRestricted N) s n := by
  have hzero : sigmaRestricted N 0 = 0 := by simp [sigmaRestricted]
  rw [LSeries.term_def₀ hzero]
  by_cases h : Nat.Coprime n N ∧ 0 < n
  · simp only [photonTerm, sigmaRestricted, if_pos h,
      depthExponential_eq (Nat.ne_of_gt h.2)]
  · simp [photonTerm, sigmaRestricted, h]

def photonSum (N : ℕ) (s : ℂ) : ℂ := ∑' n : ℕ, photonTerm N n s

theorem photonSum_eq_LSeries (N : ℕ) (s : ℂ) :
    photonSum N s = LSeries (sigmaRestricted N) s := by
  unfold photonSum LSeries
  exact tsum_congr (fun n => photonTerm_eq N n s)

def primeProduct (s : ℂ) : ℂ :=
  ∏' p : Nat.Primes, (1 - depthExponential (p : ℕ) s)⁻¹

theorem primeProduct_eq_zeta {s : ℂ} (hs : 1 < s.re) :
    primeProduct s = riemannZeta s := by
  calc
    primeProduct s = ∏' p : Nat.Primes, (1 - (p : ℂ) ^ (-s))⁻¹ := by
      exact tprod_congr (fun p => by
        rw [depthExponential_eq p.property.ne_zero])
    _ = riemannZeta s := riemannZeta_eulerProduct_tprod hs

/-- Sum-to-product with both actual bad-level factors. -/
theorem photonSum_eq_primeProduct {N : ℕ} (hN : N.Prime)
    {s : ℂ} (hs : 2 < s.re) :
    photonSum N s = (1 - depthExponential N s) *
      (1 - depthExponential N (s - 1)) *
        (primeProduct s * primeProduct (s - 1)) := by
  have hs1 : 1 < s.re := by linarith
  have hs2 : 1 < (s - 1).re := by simp only [Complex.sub_re, Complex.one_re]; linarith
  rw [photonSum_eq_LSeries, sigmaRestricted_eq_zeta N hN s hs,
    primeProduct_eq_zeta hs1, primeProduct_eq_zeta hs2,
    depthExponential_eq hN.ne_zero, depthExponential_eq hN.ne_zero]
  rw [show -(s - 1) = 1 - s by ring]

/-- The same family is the eigenvalue of the existing Hecke L-operator. -/
theorem heckeL_goldenPhoton {H N : ℕ} (S : HeckeTower H N)
    {s : ℂ} (hs : 2 < s.re) :
    heckeL S s *ᵥ (fun _ => (1 : ℂ)) = photonSum N s • (fun _ => (1 : ℂ)) := by
  rw [photonSum_eq_LSeries]
  exact heckeL_photon S s hs

theorem photonSum_five {N : ℕ} (hN : N.Prime) :
    photonSum N 5 = (eulerFive N : ℂ) *
      (RHClose.Zeta5Input.realZetaFive : ℂ) * (Real.pi : ℂ)^4 / 90 := by
  rw [photonSum_eq_LSeries]
  exact photonFive_eq hN

end
end RHClose.GoldenPhotonProduct

#print axioms RHClose.GoldenPhotonProduct.depthExponential_eq
#print axioms RHClose.GoldenPhotonProduct.photonTerm_eq
#print axioms RHClose.GoldenPhotonProduct.photonSum_eq_LSeries
#print axioms RHClose.GoldenPhotonProduct.primeProduct_eq_zeta
#print axioms RHClose.GoldenPhotonProduct.photonSum_eq_primeProduct
#print axioms RHClose.GoldenPhotonProduct.heckeL_goldenPhoton
#print axioms RHClose.GoldenPhotonProduct.photonSum_five
