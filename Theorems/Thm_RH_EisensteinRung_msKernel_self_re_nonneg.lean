-- GENERATED statement from intake/raw/plans_2026-11-07/fold_rungs/EisensteinRung.lean@c526674c (whole file; commit c526674c, the Eisenstein realisation at rung 4: the Hecke walk's Fourier symbol on Eisenstein series, the Maass-Selberg kernel and the named input MaassSelbergRealisation with its line inequality) :: RH.EisensteinRung.msKernel_self_re_nonneg
-- (intake copy intake/raw/plans_2026-11-07/fold_rungs/EisensteinRung.lean; laid out at the pin as module Plans.Nov07.EisensteinRung = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit49 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_EisensteinRung_msKernel_self_re_nonneg
import Definitions.Def_RH_Rung_EisensteinRung
import Mathlib.Algebra.Group.Defs
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic

namespace RH.EisensteinRung

section
open Complex
open RH.TriangleGeometric.Scattering
open scoped ComplexConjugate

/-- Under `MaassSelbergRealisation T`, for `Re s > ½` and `Im s > 0`, the diagonal `msKernel T s s` has nonnegative real part: it is `⟪U s, U s⟫`. Proof path: the rung route at rung 4; the positivity the Maass–Selberg realisation supplies. -/
@[blueprint "thm:rh-eisensteinrung-mskernel-self-re-nonneg"]
theorem msKernel_self_re_nonneg {T : ℝ} (h : MaassSelbergRealisation T) {s : ℂ} (hs : 1 / 2 < s.re) (hs' : 0 < s.im) :
    0 ≤ (msKernel T s s).re := by p2m_exact_reverting @P2MW.S_RH_EisensteinRung_msKernel_self_re_nonneg.solution

end

end RH.EisensteinRung
