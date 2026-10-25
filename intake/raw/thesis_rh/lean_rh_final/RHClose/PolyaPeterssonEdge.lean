import RHClose.GlobalPeterssonLift
import RHClose.PolyaWeightedJumpLimit
import RHClose.PolyaPrimeEnergyLimit
import RiemannHypothesis.WindowL2

/-!
# PolyaPeterssonEdge — Pólya prime teeth as real Hilbert vectors

`GlobalPeterssonLift` keeps one Hilbert-valued vector per arithmetic tooth.
The weighted Pólya jump is exactly the squared norm of the explicit edge
vector `sqrt(Phi(w) Phi(w+u)) * (f(w)-f(w+u))` in real `L²`. This file makes
that dictionary type-correct. It does not supply Petersson coefficients,
the trace formula, or a moving-support error bound.
-/

namespace RHClose.PolyaPeterssonEdge

open MeasureTheory
open RiemannHypothesis RiemannHypothesis.PolyaKernel
open RHClose.WeightedJumpIdentity RHClose.PolyaWeightedJumpLimit
open RHClose.PolyaPrimeEnergyLimit
open RHClose.GlobalPeterssonLift
open Filter
open scoped Topology
open scoped ArithmeticFunction BigOperators RealInnerProductSpace

noncomputable section

/-- The real square-root edge at shift `u`. -/
def polyaEdge (f : ℝ → ℝ) (u w : ℝ) : ℝ :=
  Real.sqrt (Phi w * Phi (w + u)) * (f w - f (w + u))

theorem polyaEdge_sq (f : ℝ → ℝ) (u w : ℝ) :
    polyaEdge f u w ^ 2 =
      Phi w * Phi (w + u) * (f w - f (w + u)) ^ 2 := by
  unfold polyaEdge
  rw [mul_pow, Real.sq_sqrt (mul_nonneg
    (RHClose.PhiPositivity.phiNonneg_holds w)
    (RHClose.PhiPositivity.phiNonneg_holds (w + u)))]

theorem polyaEdge_continuous {f : ℝ → ℝ} (hf : Continuous f) (u : ℝ) :
    Continuous (polyaEdge f u) := by
  unfold polyaEdge
  have hPhi : Continuous Phi := polya_smooth.continuous
  fun_prop

theorem polyaEdge_hasCompactSupport {f : ℝ → ℝ} (hf : HasCompactSupport f)
    (u : ℝ) : HasCompactSupport (polyaEdge f u) := by
  have hshift : HasCompactSupport (fun w => f (w + u)) := by
    simpa [Function.comp_def] using
      hf.comp_homeomorph (Homeomorph.addRight u)
  have hdiff : HasCompactSupport (fun w => f w - f (w + u)) := by
    simpa [sub_eq_add_neg] using hf.add hshift.neg
  unfold polyaEdge
  exact hdiff.mul_left

theorem polyaEdge_memLp {f : ℝ → ℝ} (hfc : Continuous f)
    (hfs : HasCompactSupport f) (u : ℝ) :
    MemLp (polyaEdge f u) 2 (volume : Measure ℝ) := by
  have hc := polyaEdge_continuous hfc u
  apply (memLp_two_iff_integrable_sq hc.aestronglyMeasurable).2
  exact (hc.pow 2).integrable_of_hasCompactSupport
    (by simpa [pow_two] using
      (polyaEdge_hasCompactSupport hfs u).mul_right (f' := polyaEdge f u))

/-- The canonical real `L²` edge vector. -/
def polyaEdgeLp (f : ℝ → ℝ) (hfc : Continuous f)
    (hfs : HasCompactSupport f) (u : ℝ) : Lp ℝ 2 (volume : Measure ℝ) :=
  (polyaEdge_memLp hfc hfs u).toLp (polyaEdge f u)

theorem norm_sq_polyaEdgeLp (f : ℝ → ℝ) (hfc : Continuous f)
    (hfs : HasCompactSupport f) (u : ℝ) :
    ‖polyaEdgeLp f hfc hfs u‖ ^ 2 = weightedJump Phi f u := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  unfold weightedJump
  apply integral_congr_ae
  filter_upwards [(polyaEdge_memLp hfc hfs u).coeFn_toLp] with w hw
  rw [polyaEdgeLp, hw]
  simp only [RCLike.inner_apply, Real.ringHom_apply]
  simpa [pow_two] using polyaEdge_sq f u w

/-- The arithmetic Pólya tooth as an actual real Hilbert vector. -/
def primeEdgeLp (f : ℝ → ℝ) (hfc : Continuous f)
    (hfs : HasCompactSupport f) (n : ℕ) : Lp ℝ 2 (volume : Measure ℝ) :=
  Real.sqrt (Λ n / Real.sqrt (n : ℝ)) •
    polyaEdgeLp f hfc hfs (Real.log (n : ℝ))

theorem norm_sq_primeEdgeLp (f : ℝ → ℝ) (hfc : Continuous f)
    (hfs : HasCompactSupport f) (n : ℕ) :
    ‖primeEdgeLp f hfc hfs n‖ ^ 2 = fullWeightedPrimeTerm f n := by
  have hw : 0 ≤ Λ n / Real.sqrt (n : ℝ) :=
    div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.sqrt_nonneg _)
  unfold primeEdgeLp fullWeightedPrimeTerm
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
    mul_pow, Real.sq_sqrt hw, norm_sq_polyaEdgeLp]

/-- The complete finite Pólya prime packing is a diagonal Hilbert Gram. -/
theorem fullWeightedPrimeEnergyTo_eq_sum_edge_normSq
    (P : ℕ) (f : ℝ → ℝ) (hfc : Continuous f)
    (hfs : HasCompactSupport f) :
    fullWeightedPrimeEnergyTo P f =
      ∑ n ∈ Finset.Icc 1 P, ‖primeEdgeLp f hfc hfs n‖ ^ 2 := by
  rw [fullWeightedPrimeEnergyTo_eq_Icc]
  apply Finset.sum_congr rfl
  intro n _
  exact (norm_sq_primeEdgeLp f hfc hfs n).symm

/-- Instantiation of the existing vector-valued Petersson identity on the
literal Pólya prime edge vectors.  The remaining term is precisely the
moving-support arithmetic Gram error, not a missing scalar transform. -/
theorem peterssonEnergy_eq_polyaPrime_add_error
    {Form : Type*} [Fintype Form]
    (P : ℕ) (f : ℝ → ℝ) (hfc : Continuous f)
    (hfs : HasCompactSupport f)
    (weight : Form → ℝ) (heckeCoeff : Form → ℕ → ℝ)
    (error : ℕ → ℕ → ℝ)
    (htrace : ∀ m ∈ Finset.Icc 1 P, ∀ n ∈ Finset.Icc 1 P,
      peterssonGram weight heckeCoeff m n =
        (if m = n then 1 else 0) + error m n) :
    harmonicSynthesisEnergy weight heckeCoeff
        (primeEdgeLp f hfc hfs) (Finset.Icc 1 P) =
      fullWeightedPrimeEnergyTo P f +
        ∑ m ∈ Finset.Icc 1 P, ∑ n ∈ Finset.Icc 1 P,
          error m n * ⟪primeEdgeLp f hfc hfs m,
            primeEdgeLp f hfc hfs n⟫ := by
  rw [harmonicSynthesisEnergy_eq_sum_normSq_add_error
    weight heckeCoeff (primeEdgeLp f hfc hfs) (Finset.Icc 1 P) error htrace]
  rw [fullWeightedPrimeEnergyTo_eq_sum_edge_normSq P f hfc hfs]

/-- The existing prime-cutoff convergence, now expressed in the Hilbert
edge coordinates. This is a composition of the previous identity and
`PolyaPrimeEnergyLimit.fullWeightedPrimeEnergyTo_tendsto`. -/
theorem sum_edge_normSq_tendsto {x : ℝ} (hx : 1 < x)
    {f : ℝ → ℝ} (hf : IsWindow x f) :
    Tendsto
      (fun P : ℕ => ∑ n ∈ Finset.Icc 1 P,
        ‖primeEdgeLp f hf.smooth.continuous
          (RiemannHypothesis.PairGramExpansion.isWindow_hasCompactSupport hf) n‖ ^ 2)
      atTop (nhds (fullWeightedPrimeEnergy f)) := by
  simpa only [← fullWeightedPrimeEnergyTo_eq_sum_edge_normSq _ f
    hf.smooth.continuous
    (RiemannHypothesis.PairGramExpansion.isWindow_hasCompactSupport hf)] using
    fullWeightedPrimeEnergyTo_tendsto hx hf

end

#print axioms RHClose.PolyaPeterssonEdge.polyaEdge_sq
#print axioms RHClose.PolyaPeterssonEdge.polyaEdge_memLp
#print axioms RHClose.PolyaPeterssonEdge.norm_sq_polyaEdgeLp
#print axioms RHClose.PolyaPeterssonEdge.norm_sq_primeEdgeLp
#print axioms RHClose.PolyaPeterssonEdge.fullWeightedPrimeEnergyTo_eq_sum_edge_normSq
#print axioms RHClose.PolyaPeterssonEdge.peterssonEnergy_eq_polyaPrime_add_error
#print axioms RHClose.PolyaPeterssonEdge.sum_edge_normSq_tendsto
