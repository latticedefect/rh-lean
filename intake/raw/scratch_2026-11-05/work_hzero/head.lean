import Theorems.Thm_RH_Thesis_Xi_xi_zero_iff
import Theorems.Thm_RH_Thesis_Xi_xi_differentiable
import Theorems.Thm_RH_Thesis_Xi_xi_eq_completed
import Theorems.Thm_RH_Thesis_Reflection_xi_one_sub
import Theorems.Thm_RH_Hurwitz_riemannHypothesis_of_zeroFree_limit
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.NumberTheory.LSeries.MellinEqDirichlet
import Mathlib.NumberTheory.ModularForms.JacobiTheta.OneVariable
import Mathlib.Analysis.MellinTransform
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
import Mathlib.Topology.ContinuousMap.Compact

set_option maxHeartbeats 4000000

/-!
# Pólya's identity `H 0 = Ξ/4`, the heat flow, and its bridges (unit 26, 2026-11-01)

Tom: "seal it and bridge it", "h_zero feel like a big deal".

**What it says.**  One Gaussian `e^{-π x²}`, summed over `ℤ`, is the Jacobi theta function `θ(t) = Σ_n e^{-π n² t}`; under the
dilation flow `x ↦ e^{u} x` (`t = e^{2u}`: the throat's flow, whose Mellin side is the archimedean Gamma factor
`π^{-s/2} Γ(s/2)`) the twice-differentiated theta function becomes Pólya's kernel
`Φ(u) = Σ_n (2π²n⁴e^{9u/2} − 3πn²e^{5u/2}) e^{-πn²e^{2u}}`, and its cosine transform is Riemann's `Ξ`:
`H 0 z = ∫_{u>0} Φ(u) cos(z u) du = ¼ Ξ(z)`, `Ξ(z) = ξ(½ + i z)` (`H_zero`).  Evenness `Φ(-u) = Φ(u)` is the theta
functional equation `θ(1/t) = √t θ(t)` differentiated twice (`HZero.polya_even`).

**Layout** (one module assembled from two committed intake files; no statement changed):
* `doors/door3/Door3.lean` §A (the real-zero door `rh_of_realRooted_approximants` and its scalar form) and §B (the definitions
  `xiLine`, `Phi`, `H`, `RealRooted`; the analytic estimates; `H_differentiable`, `H_jointContinuous`;
  `tendstoLocallyUniformly_H`; `rh_of_realRooted_times`), verbatim.  Left out: its two open statements `H_zero` (proved
  below) and `realRooted_near_zero` (`Λ ≤ 0`, RH-strength), `door3_deBruijnNewman` (which uses the latter), and §C, §D.
* `doors/hzero/HZero.lean` §1–§3 (namespace `RH.Door3.HZero`) and the final `H_zero`, verbatim.  Its §0, a verbatim copy of
  Door3's definitions and estimates kept so that file compiled alone, is the one duplicate and is not repeated (its NOTES.md).
* New: the bridges at the end (`xiLine_eq_xi`, `xiLine_eq_completed`, `xiLine_neg`, the moment identity
  `iteratedDeriv_xiLine_even` / `iteratedDeriv_xiLine_odd`, and `rh_of_realRooted_near_zero`).
-/

