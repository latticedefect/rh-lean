-- GENERATED statement from intake/raw/plans_2026-11-19/flt_ramanujan/RamanujanFromWeil.lean@0c7dfaf9f (whole file; commit 0c7dfaf9f, plans 2026-11-19/flt ramanujan: RamanujanFromWeil) :: RH.FLTRamanujan.exists_hom_ne_zero
-- (intake copy intake/raw/plans_2026-11-19/flt_ramanujan/RamanujanFromWeil.lean; laid out at the pin as module Plans.Nov19.RamanujanFromWeil = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_FLTRamanujan_exists_hom_ne_zero
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.Group.Hom.Instances
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.Algebra.Group.Units.Defs
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.Matrix.Defs

namespace RH.FLTRamanujan

section
open Polynomial Matrix

/-- In an algebraically closed field of characteristic not `r`, a nonzero integer vector is seen by a homomorphism into
the `r`-power roots of unity. On the proof path: FLT's toric part of `J₀(p)` is `Hom(X_Σ, κ̄ˣ)`; this is what lets a
polynomial that kills `T_ℓ` on its `r`-power torsion kill the supersingular matrix on the lattice `X_Σ` itself. -/
@[blueprint "thm:rh-fltramanujan-exists-hom-ne-zero"]
theorem exists_hom_ne_zero (K : Type*) [Field K] [IsAlgClosed K] (r : ℕ) (hr : 1 < r) (hrK : (r : K) ≠ 0)
    {ι : Type*} (D : ι → ℤ) (hD : D ≠ 0) :
    ∃ (n : ℕ) (φ : (ι → ℤ) →+ Additive Kˣ), r ^ n • φ = 0 ∧ φ D ≠ 0 := by p2m_exact_reverting @P2MW.S_RH_FLTRamanujan_exists_hom_ne_zero.solution

end

end RH.FLTRamanujan
