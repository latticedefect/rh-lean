-- GENERATED statement from intake/raw/plans_2026-11-03/sheet_swap/SheetSwap.lean@150e2787 (whole file; commit 150e2787, the golden sheet swap (the GD namespace is a copy of golden_digamma/GoldenDigamma, kept as unnoded helpers)) :: RH.Plans.SheetSwap.sheetPair
-- (intake copy intake/raw/plans_2026-11-03/sheet_swap/SheetSwap.lean; laid out at the pin as module Plans.Nov03.SheetSwap = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit41 (Stage 2 spans; namespaces `RH.Plans.RHCurves` -> `RH.RHCurves`, `RH.Plans.Horn` -> `RH.Horn`, `RH.Plans.HornWick` -> `RH.HornWick`, `RH.Plans.SheetSwap` -> `RH.SheetSwap`, `RH.Plans.StepanovChase` -> `RH.StepanovChase`, `RH.Plans.Screw` -> `RH.Screw`, `RH.Plans.Companion` -> `RH.Companion`, `RH.Plans.TriangleFamily` -> `RH.TriangleFamily`, `RH.Plans.TriangleGeometric` -> `RH.TriangleGeometric`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_SheetSwap_sheetPair
import Definitions.Def_RH_Triangle_SheetSwap
import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.Algebra.Equiv
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Algebra.QuadraticAlgebra.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Algebra.Ring.Rat
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.LinearAlgebra.Matrix.Defs

namespace RH.SheetSwap

section
open Matrix
variable {A : Type*} [Ring A] [Algebra K5 A]

/-- If F is a ring endomorphism of a K5-algebra A with F (c • a) = sigma c • F a, and X*X = 1 - X and F X = X, then E(√5) X and E(-√5) X are complementary orthogonal idempotents with X-eigenvalues gold5⁻¹ and -gold5, exchanged by F. -/
@[blueprint "thm:rh-sheetswap-sheetpair"]
theorem sheetPair (F : A →+* A) (hF : ∀ (c : K5) (a : A), F (c • a) = sigma c • F a) (X : A)
    (hX : X * X = 1 - X) (hFX : F X = X) : SheetPair F X := by p2m_exact_reverting @P2MW.S_RH_SheetSwap_sheetPair.solution

end

end RH.SheetSwap
