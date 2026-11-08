-- GENERATED definitions from intake/raw/plans_2026-11-07/fold_rungs/EisensteinRung.lean@c526674c (whole file; commit c526674c, the Eisenstein realisation at rung 4: the Hecke walk's Fourier symbol on Eisenstein series, the Maass-Selberg kernel and the named input MaassSelbergRealisation with its line inequality) :: RH.EisensteinRung.msKernel, RH.EisensteinRung.MaassSelbergRealisation
-- (intake copy intake/raw/plans_2026-11-07/fold_rungs/EisensteinRung.lean; laid out at the pin as module Plans.Nov07.EisensteinRung = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit49 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Definitions.Def_RH_Triangle_TriangleGeometricScattering
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.GroupWithZero.Action.Defs
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Algebra.Star.Basic
import Mathlib.Analysis.CStarAlgebra.Module.Constructions
import Mathlib.Analysis.CStarAlgebra.Module.Defs
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Complex.Order
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Data.Complex.Basic
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Convert
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Set
import Mathlib.Tactic.SimpRw

namespace RH.EisensteinRung

section
open Complex
open RH.TriangleGeometric.Scattering
open scoped ComplexConjugate

/-- **The Maass–Selberg kernel of `PSL₂(ℤ)` at height `T`**, with `φ(s) = Λ(2s−1)/Λ(2s)`:
`(T^{s+t̄−1} − φ(s) φ̄(t) T^{1−s−t̄})/(s + t̄ − 1) + (φ̄(t) T^{s−t̄} − φ(s) T^{t̄−s})/(s − t̄)`, the inner product of the
truncated Eisenstein series `Λ^T E(·, s)` and `Λ^T E(·, t)`. -/
noncomputable def msKernel (T : ℝ) (s t : ℂ) : ℂ :=
  ((T : ℂ) ^ (s + conj t - 1) - phi s * conj (phi t) * (T : ℂ) ^ (1 - s - conj t)) / (s + conj t - 1)
    + (conj (phi t) * (T : ℂ) ^ (s - conj t) - phi s * (T : ℂ) ^ (conj t - s)) / (s - conj t)

end

end RH.EisensteinRung

namespace RH.EisensteinRung

section
open Complex
open RH.TriangleGeometric.Scattering
open scoped ComplexConjugate

/-- **The Maass–Selberg realisation at height `T`**: a complex inner product space and `U` (the truncated Eisenstein series
`s ↦ Λ^T E(·, s)`) whose Gram kernel is the Maass–Selberg kernel on `Re s > ½`, `Im s > 0`. The classical Maass–Selberg
relation for `PSL₂(ℤ)`; a named analytic input here. -/
def MaassSelbergRealisation (T : ℝ) : Prop :=
  ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℂ E) (U : ℂ → E),
    ∀ s t : ℂ, 1 / 2 < s.re → 0 < s.im → 1 / 2 < t.re → 0 < t.im → inner ℂ (U t) (U s) = msKernel T s t

end

end RH.EisensteinRung
