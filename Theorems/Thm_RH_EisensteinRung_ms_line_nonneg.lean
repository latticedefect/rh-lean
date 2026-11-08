-- GENERATED statement from intake/raw/plans_2026-11-07/fold_rungs/EisensteinRung.lean@c526674c (whole file; commit c526674c, the Eisenstein realisation at rung 4: the Hecke walk's Fourier symbol on Eisenstein series, the Maass-Selberg kernel and the named input MaassSelbergRealisation with its line inequality) :: RH.EisensteinRung.ms_line_nonneg
-- (intake copy intake/raw/plans_2026-11-07/fold_rungs/EisensteinRung.lean; laid out at the pin as module Plans.Nov07.EisensteinRung = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit49 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_EisensteinRung_ms_line_nonneg
import Definitions.Def_RH_Rung_EisensteinRung
import Definitions.Def_RH_Triangle_TriangleGeometricScattering
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Algebra.Star.Basic
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Data.Complex.Basic
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Defs.Filter

namespace RH.EisensteinRung

section
open Complex
open RH.TriangleGeometric.Scattering
open scoped ComplexConjugate

open Filter Topology in
/-- If `T > 0` and `MaassSelbergRealisation T`, then for every `r > 0`, `0 ≤ 2 log T + 4 Re Λ'/Λ(1 + 2ir) + Re[(φ̄ T^{2ir} − φ T^{−2ir})/(2ir)]`, with `φ = φ(½ + ir)`. Proof path: the rung route at rung 4; the Maass–Selberg realisation read on the critical line, whose prime weight sits on `Re s = 1`. -/
@[blueprint "thm:rh-eisensteinrung-ms-line-nonneg"]
theorem ms_line_nonneg {T : ℝ} (hT : 0 < T) (hMS : MaassSelbergRealisation T) {r : ℝ} (hr : 0 < r) :
    0 ≤ 2 * Real.log T + 4 * (logDeriv Lam (1 + 2 * r * I)).re
      + ((conj (phi ((1 / 2 : ℂ) + r * I)) * (T : ℂ) ^ (2 * r * I)
          - phi ((1 / 2 : ℂ) + r * I) * (T : ℂ) ^ (-(2 * r * I))) / (2 * r * I)).re := by p2m_exact_reverting @P2MW.S_RH_EisensteinRung_ms_line_nonneg.solution

end

end RH.EisensteinRung
