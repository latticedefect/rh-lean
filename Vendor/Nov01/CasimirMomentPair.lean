-- VENDORED from intake/raw/plans_2026-11-01/thesis_xi/CasimirMomentPair.lean@01dd1d1 (whole file, lines 1-87: the closing #print axioms lines left out; from new-physics thesis_final/16_riemann_hypothesis/lean_rh_final/RHClose/CasimirMomentPair.lean @ new-physics d2df593fa; namespaces renamed): the module laid out at Gate A as Plans.Nov01.CasimirMomentPair, minus the
-- declarations frozen in ['Def_RH_Thesis_CasimirMomentPair'], namespaces {'RiemannHypothesis': 'RH.Thesis', 'RHClose': 'RH.Thesis'} applied, node theorems renamed `_vendored`.
-- Generator: scripts/pipeline/vendor.py unit24. Do not edit; regenerate.
import Vendor.Nov01.GraphCasimir
import Mathlib.Analysis.Matrix.PosDef
import Definitions.Def_RH_Thesis_CasimirMomentPair
import Definitions.Def_RH_Thesis_GraphCasimir

/-!
# A signed moment certificate for an off-line Casimir pole

Use the actual Casimir C(s)=s(1-s), and the resolvent pole r=1/(C(s)+20).
The shift 20 is -C(5). The two conjugate atoms have power moments
2 Re(r^(k+1)). Their 2-by-2 Hankel determinant is exactly
-4 (Im r)^2 |r|^2. Thus an off-critical nontrivial zero gives a negative
pair determinant, with no RH assumption.

This is not positivity of the full moment matrix and does not assert that
one may discard all the other zeros. A positive representation of the full
resolvent moments, with a justified pair-isolation operation, is the target.

Reuses GraphCasimir.casimir_im_eq_zero_iff_vendored and Mathlib matrix positivity.
Searches for Casimir/log-derivative, resolvent/Weil, Hankel/derivative and
Loewner covered RHClose, RiemannHypothesis, ClassicalRH, SpherePacking and PNT.
-/

namespace RH.Thesis.CasimirMomentPair

open Matrix RH.Thesis.GraphCasimir

noncomputable section







/-- The determinant retains the imaginary part of the actual pole. -/
theorem pairGram_det_vendored (r : ℂ) :
    (pairGram r).det = -4 * r.im^2 * (r.re^2 + r.im^2) := by
  simp [pairGram, pairMoment, Matrix.det_fin_two, pow_succ,
    Complex.mul_re, Complex.mul_im]
  ring

theorem pairGram_det_neg {r : ℂ} (hi : r.im ≠ 0) : (pairGram r).det < 0 := by
  rw [pairGram_det_vendored]
  have hb : 0 < r.im^2 := sq_pos_of_ne_zero hi
  have hn : 0 < r.re^2 + r.im^2 := by nlinarith [sq_nonneg r.re]
  nlinarith [mul_pos hb hn]

theorem pairGram_not_posSemidef {r : ℂ} (hi : r.im ≠ 0) :
    ¬(pairGram r).PosSemidef := by
  intro h
  exact (not_lt_of_ge h.det_nonneg) (pairGram_det_neg hi)




theorem casimir_five : casimir (5 : ℂ) = -20 := by
  unfold casimir
  norm_num

theorem casimirPole_im_ne_zero {s : ℂ}
    (hs : RH.Thesis.IsNontrivialZero s) (hoff : s.re ≠ 1/2) :
    (casimirPole s).im ≠ 0 := by
  have hc : (casimir s).im ≠ 0 := fun h => hoff ((casimir_im_eq_zero_iff_vendored hs).mp h)
  have hi : (casimir s + 20).im ≠ 0 := by simpa using hc
  have hz : casimir s + 20 ≠ 0 := by
    intro h
    apply hi
    rw [h]
    rfl
  have hn : Complex.normSq (casimir s + 20) ≠ 0 := by
    exact fun h => hz (Complex.normSq_eq_zero.mp h)
  unfold casimirPole
  rw [Complex.inv_im]
  exact div_ne_zero (neg_ne_zero.mpr hi) hn

/-- An actual off-critical zeta zero produces a negative conjugate-pair
moment determinant. No isolation or full-matrix positivity is assumed. -/
theorem off_line_zero_pair_det_neg_vendored {s : ℂ}
    (hs : RH.Thesis.IsNontrivialZero s) (hoff : s.re ≠ 1/2) :
    (pairGram (casimirPole s)).det < 0 :=
  pairGram_det_neg (casimirPole_im_ne_zero hs hoff)

theorem off_line_zero_pair_not_posSemidef_vendored {s : ℂ}
    (hs : RH.Thesis.IsNontrivialZero s) (hoff : s.re ≠ 1/2) :
    ¬(pairGram (casimirPole s)).PosSemidef :=
  pairGram_not_posSemidef (casimirPole_im_ne_zero hs hoff)

end
end RH.Thesis.CasimirMomentPair
