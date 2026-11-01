-- GENERATED statement from intake/raw/plans_2026-10-31/cfsg/GaloisDickson.lean@95ba21d (namespace RH.Wiring and the Anthropic FLT closure; lines 46-82, 16391-20003, 20034-20172: its copy of Dickson.lean left out) :: RH.Wiring.finrank_torsion_eq_two
-- (intake copy intake/raw/plans_2026-10-31/cfsg/GaloisDickson.lean; laid out at the pin as module Plans.Oct31.GaloisDickson = config preamble + lines 46-82, 16391-20003, 20034-20172 of the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit17 (Stage 2 spans; namespaces `CFSG` -> `RH.CFSG`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Wiring_finrank_torsion_eq_two
import Definitions.Def_FLTPrelim_GaloisRep
import Definitions.Def_RH_Wiring_GaloisRep
import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.Module.NatInt
import Mathlib.Algebra.Module.Submodule.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Basic
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.AlgebraicGeometry.EllipticCurve.Weierstrass
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.SetLike.Basic
import Mathlib.Data.ZMod.Defs
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Logic.Basic

namespace RH.Wiring

section
universe r s v
open WeierstrassCurve WeierstrassCurve.Affine WeierstrassCurve.Affine.Point
open scoped WeierstrassCurve.Affine
variable {F K : Type*} [Field F] [Field K] [DecidableEq K] [Algebra F K] [IsAlgClosed K]
  (W : WeierstrassCurve F) [W.IsElliptic] (ℓ : ℕ) [Fact ℓ.Prime]

/-- **`E[ℓ] ≅ 𝔽_ℓ²`** over an algebraically closed `K` in which `ℓ ≠ 0` (FLT's `card E[ℓ] = ℓ²`, as a rank). -/
@[blueprint "thm:rh-wiring-finrank-torsion-eq-two"]
theorem finrank_torsion_eq_two (hℓ : (ℓ : K) ≠ 0) : Module.finrank (ZMod ℓ) (EllTors W K ℓ) = 2 := by p2m_exact_reverting @P2MW.S_RH_Wiring_finrank_torsion_eq_two.solution

end

end RH.Wiring
