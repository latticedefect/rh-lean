-- GENERATED statement from intake/raw/plans_2026-11-07/fold_rungs/EisensteinRung.lean@c526674c (whole file; commit c526674c, the Eisenstein realisation at rung 4: the Hecke walk's Fourier symbol on Eisenstein series, the Maass-Selberg kernel and the named input MaassSelbergRealisation with its line inequality) :: RH.EisensteinRung.msKernel_diag
-- (intake copy intake/raw/plans_2026-11-07/fold_rungs/EisensteinRung.lean; laid out at the pin as module Plans.Nov07.EisensteinRung = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit49 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_EisensteinRung_msKernel_diag
import Definitions.Def_RH_Rung_EisensteinRung
import Definitions.Def_RH_Triangle_TriangleGeometricScattering
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.GroupWithZero.Hom
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Algebra.Star.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Complex.Basic
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic

namespace RH.EisensteinRung

section
open Complex
open RH.TriangleGeometric.Scattering
open scoped ComplexConjugate

/-- For `T > 0`, the diagonal of the Maass–Selberg kernel at `s = σ + ir` is `(T^{2σ−1} − |φ(s)|² T^{1−2σ})/(2σ − 1) + (φ̄(s) T^{2ir} − φ(s) T^{−2ir})/(2ir)`. Proof path: the rung route at rung 4; the diagonal whose limit at `σ = ½` is read on the critical line. -/
@[blueprint "thm:rh-eisensteinrung-mskernel-diag"]
lemma msKernel_diag (T σ r : ℝ) (hT : 0 < T) :
    msKernel T ((σ : ℂ) + r * I) ((σ : ℂ) + r * I) =
      (((T ^ (2 * σ - 1) - Complex.normSq (phi ((σ : ℂ) + r * I)) * T ^ (1 - 2 * σ)) / (2 * σ - 1) : ℝ) : ℂ)
      + (conj (phi ((σ : ℂ) + r * I)) * (T : ℂ) ^ (2 * r * I)
          - phi ((σ : ℂ) + r * I) * (T : ℂ) ^ (-(2 * r * I))) / (2 * r * I) := by p2m_exact_reverting @P2MW.S_RH_EisensteinRung_msKernel_diag.solution

end

end RH.EisensteinRung
