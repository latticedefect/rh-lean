import RHClose.RealRootedClosed

/-!
# Growth of the raw Pólya moment tower

The apparent spectral plateau in the finite `sage/292` computation does not persist as a
uniform bound on this tower. The existing strict positivity of `Phi` on `[2,3]` gives a
fixed positive mass `C`, hence `moment n ≥ C * 2^(2*n)`. A diagonal-entry/trace comparison
then proves that the eigenvalues of `hankel N` have no common upper bound.

This corrects the former application of `BoundedSpectrumObstruction` to `HankelTower`.
It does not identify a limit of the characteristic polynomials or prove RH.

Corpus foundations: `RealRootedClosed.phi_pos_of_nonneg`,
`HankelTower.integrable_moment`, `PhiPositivity.phiNonneg_holds`, Mathlib's Bochner set
integral comparison/positivity lemmas, and `Matrix.IsHermitian.trace_eq_sum_eigenvalues`.
The proof uses the actual kernel and matrix definitions; no numerical spectral assumption
or unproved RH theorem enters.
-/

open MeasureTheory Filter Topology
open RiemannHypothesis.PolyaKernel RHClose.HankelTower

namespace RHClose.HankelGrowth

noncomputable section

/-- A single positive interval mass gives an exponential lower bound for every even moment. -/
theorem exists_moment_exponential_lower :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, C * (2 : ℝ) ^ (2 * n) ≤ moment n := by
  have hPhi : Integrable Phi := by
    simpa using integrable_moment 0
  let C : ℝ := ∫ u in Set.Icc (2 : ℝ) 3, Phi u
  have hC : 0 < C := by
    change 0 < ∫ u in Set.Icc (2 : ℝ) 3, Phi u
    rw [setIntegral_pos_iff_support_of_nonneg_ae
      (ae_of_all _ RHClose.PhiPositivity.phiNonneg_holds) hPhi.restrict]
    have hsupp : Function.support Phi ∩ Set.Icc (2 : ℝ) 3 = Set.Icc (2 : ℝ) 3 := by
      apply Set.inter_eq_right.mpr
      intro u hu
      exact ne_of_gt (RHClose.RealRootedClosed.phi_pos_of_nonneg (by linarith [hu.1]))
    rw [hsupp, Real.volume_Icc]
    norm_num
  refine ⟨C, hC, fun n => ?_⟩
  have hnn (u : ℝ) : 0 ≤ Phi u * u ^ (2 * n) := by
    apply mul_nonneg (RHClose.PhiPositivity.phiNonneg_holds u)
    rw [pow_mul]
    exact pow_nonneg (sq_nonneg u) n
  calc
    C * (2 : ℝ) ^ (2 * n) = ∫ u in Set.Icc (2 : ℝ) 3, Phi u * (2 : ℝ) ^ (2 * n) := by
      rw [integral_mul_const]
    _ ≤ ∫ u in Set.Icc (2 : ℝ) 3, Phi u * u ^ (2 * n) := by
      apply setIntegral_mono_on (hPhi.restrict.mul_const _) (integrable_moment n).restrict
        measurableSet_Icc
      intro u hu
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hu.1 _)
        (RHClose.PhiPositivity.phiNonneg_holds u)
    _ ≤ moment n := setIntegral_le_integral (integrable_moment n) (ae_of_all _ hnn)

/-- An exponential moment lower bound is incompatible with a uniform spectral upper bound. -/
theorem hankel_eigenvalues_unbounded_of_moment_lower
    {C : ℝ} (hC : 0 < C)
    (hlower : ∀ n : ℕ, C * (2 : ℝ) ^ (2 * n) ≤ moment n) :
    ∀ M : ℝ, ∃ N : ℕ, ∃ i : Fin N,
      M < (hankel_isHermitian N).eigenvalues i := by
  classical
  intro M
  by_contra hnot
  push_neg at hnot
  have hm0 : ∀ k : ℕ, 0 ≤ moment k := fun k =>
    (mul_nonneg hC.le (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _)).trans (hlower k)
  have hb (n : ℕ) : C * ((n : ℝ) + 1) ≤ M := by
    have hd : moment (2 * n) ≤ (hankel (n + 1)).trace := by
      change moment (2 * n) ≤ ∑ i : Fin (n + 1), moment ((i : ℕ) + (i : ℕ))
      simpa [two_mul] using
        (Finset.single_le_sum
          (fun i (_ : i ∈ (Finset.univ : Finset (Fin (n + 1)))) => hm0 ((i : ℕ) + (i : ℕ)))
          (Finset.mem_univ (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1))))
    have ht : (hankel (n + 1)).trace ≤ ((n : ℝ) + 1) * M := by
      rw [(hankel_isHermitian (n + 1)).trace_eq_sum_eigenvalues]
      calc
        (∑ i : Fin (n + 1), (hankel_isHermitian (n + 1)).eigenvalues i)
            ≤ ∑ _i : Fin (n + 1), M := Finset.sum_le_sum (fun i _ => hnot (n + 1) i)
        _ = ((n : ℝ) + 1) * M := by simp
    have hn2 : (n : ℝ) + 1 ≤ (2 : ℝ) ^ n := by
      exact_mod_cast Nat.succ_le_of_lt n.lt_two_pow_self
    have hp : ((n : ℝ) + 1) ^ 2 ≤ (2 : ℝ) ^ (2 * (2 * n)) := by
      calc
        ((n : ℝ) + 1) ^ 2 ≤ ((2 : ℝ) ^ n) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hn2 2
        _ = (2 : ℝ) ^ (2 * n) := by rw [← pow_mul]; congr 1; omega
        _ ≤ (2 : ℝ) ^ (2 * (2 * n)) := pow_le_pow_right₀ (by norm_num) (by omega)
    have hchain : C * ((n : ℝ) + 1) ^ 2 ≤ ((n : ℝ) + 1) * M :=
      (mul_le_mul_of_nonneg_left hp hC.le).trans ((hlower (2 * n)).trans (hd.trans ht))
    have hnpos : 0 < (n : ℝ) + 1 := by positivity
    have hmul : (C * ((n : ℝ) + 1)) * ((n : ℝ) + 1) ≤ M * ((n : ℝ) + 1) := by
      nlinarith [hchain]
    exact le_of_mul_le_mul_right hmul hnpos
  obtain ⟨n, hn⟩ := exists_nat_gt (M / C)
  have hMn : M < (n : ℝ) * C := (div_lt_iff₀ hC).mp hn
  nlinarith [hb n]

/-- The actual Pólya Hankel tower has eigenvalues exceeding every real bound. -/
theorem hankel_eigenvalues_unbounded :
    ∀ M : ℝ, ∃ N : ℕ, ∃ i : Fin N,
      M < (hankel_isHermitian N).eigenvalues i := by
  obtain ⟨C, hC, hlower⟩ := exists_moment_exponential_lower
  exact hankel_eigenvalues_unbounded_of_moment_lower hC hlower

end
end RHClose.HankelGrowth
