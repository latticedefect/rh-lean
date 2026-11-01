-- GENERATED definitions from intake/raw/plans_2026-10-31/ricci/CMOrders.lean@39fc6d6 (namespace RH.Thesis.Ricci.CMOrders; lines 136-569, its private FLTPortCopy copy of the FLT definitions left out) :: RH.Thesis.Ricci.CMOrders.BA, RH.Thesis.Ricci.CMOrders.e0, RH.Thesis.Ricci.CMOrders.e1, RH.Thesis.Ricci.CMOrders.e2, RH.Thesis.Ricci.CMOrders.e3, RH.Thesis.Ricci.CMOrders.memO0, RH.Thesis.Ricci.CMOrders.Lam0, RH.Thesis.Ricci.CMOrders.jA, RH.Thesis.Ricci.CMOrders.BB, RH.Thesis.Ricci.CMOrders.f0, RH.Thesis.Ricci.CMOrders.f1, RH.Thesis.Ricci.CMOrders.f2, RH.Thesis.Ricci.CMOrders.f3, RH.Thesis.Ricci.CMOrders.memO1, RH.Thesis.Ricci.CMOrders.Lam1, RH.Thesis.Ricci.CMOrders.jB
-- (intake copy intake/raw/plans_2026-10-31/ricci/CMOrders.lean; laid out at the pin as module Plans.Oct31.CMOrders = config preamble + lines 136-569 of the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit17 (Stage 2 spans; namespaces `CFSG` -> `RH.CFSG`).
-- Do not edit; frozen at Gate A.
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Module.NatInt
import Mathlib.Algebra.Module.Submodule.Defs
import Mathlib.Algebra.Quaternion
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Algebra.Ring.Rat
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Set.Defs
import Mathlib.LinearAlgebra.Span.Defs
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

namespace RH.Thesis.Ricci.CMOrders

section
open scoped Quaternion
open _root_.QuaternionAlgebra

/-- The algebra `(−3, −p)_ℚ` with `p = 3m + 2`. -/
abbrev BA (m : ℤ) := QuaternionAlgebra ℚ (-3) 0 (-(3 * (m : ℚ) + 2))

end

end RH.Thesis.Ricci.CMOrders

namespace RH.Thesis.Ricci.CMOrders

section
open scoped Quaternion
open _root_.QuaternionAlgebra

def e0 (m : ℤ) : BA m := ⟨1, 0, 0, 0⟩

end

end RH.Thesis.Ricci.CMOrders

namespace RH.Thesis.Ricci.CMOrders

section
open scoped Quaternion
open _root_.QuaternionAlgebra

def e1 (m : ℤ) : BA m := ⟨1 / 2, 1 / 2, 0, 0⟩

end

end RH.Thesis.Ricci.CMOrders

namespace RH.Thesis.Ricci.CMOrders

section
open scoped Quaternion
open _root_.QuaternionAlgebra

def e2 (m : ℤ) : BA m := ⟨0, 0, 1 / 2, 1 / 2⟩

end

end RH.Thesis.Ricci.CMOrders

namespace RH.Thesis.Ricci.CMOrders

section
open scoped Quaternion
open _root_.QuaternionAlgebra

def e3 (m : ℤ) : BA m := ⟨0, 1 / 3, 0, 1 / 3⟩

end

end RH.Thesis.Ricci.CMOrders

namespace RH.Thesis.Ricci.CMOrders

section
open scoped Quaternion
open _root_.QuaternionAlgebra

/-- Membership in `O₀`: the `ℤ`-span of `e₀ e₁ e₂ e₃`. -/
def memO0 {m : ℤ} (x : BA m) : Prop :=
  ∃ a b c d : ℤ, x = a • e0 m + b • e1 m + c • e2 m + d • e3 m

end

end RH.Thesis.Ricci.CMOrders

namespace RH.Thesis.Ricci.CMOrders

section
open scoped Quaternion
open _root_.QuaternionAlgebra

def Lam0 (m : ℤ) : Submodule ℤ (BA m) := Submodule.span ℤ {e0 m, e1 m, e2 m, e3 m}

end

end RH.Thesis.Ricci.CMOrders

namespace RH.Thesis.Ricci.CMOrders

section
open scoped Quaternion
open _root_.QuaternionAlgebra

def jA (m : ℤ) : BA m := ⟨0, 0, 1, 0⟩

end

end RH.Thesis.Ricci.CMOrders

namespace RH.Thesis.Ricci.CMOrders

section
open scoped Quaternion
open _root_.QuaternionAlgebra

/-- The algebra `(−1, −p)_ℚ` with `p = 4m + 3`. -/
abbrev BB (m : ℤ) := QuaternionAlgebra ℚ (-1) 0 (-(4 * (m : ℚ) + 3))

end

end RH.Thesis.Ricci.CMOrders

namespace RH.Thesis.Ricci.CMOrders

section
open scoped Quaternion
open _root_.QuaternionAlgebra

def f0 (m : ℤ) : BB m := ⟨1, 0, 0, 0⟩

end

end RH.Thesis.Ricci.CMOrders

namespace RH.Thesis.Ricci.CMOrders

section
open scoped Quaternion
open _root_.QuaternionAlgebra

def f1 (m : ℤ) : BB m := ⟨0, 1, 0, 0⟩

end

end RH.Thesis.Ricci.CMOrders

namespace RH.Thesis.Ricci.CMOrders

section
open scoped Quaternion
open _root_.QuaternionAlgebra

def f2 (m : ℤ) : BB m := ⟨1 / 2, 0, 1 / 2, 0⟩

end

end RH.Thesis.Ricci.CMOrders

namespace RH.Thesis.Ricci.CMOrders

section
open scoped Quaternion
open _root_.QuaternionAlgebra

def f3 (m : ℤ) : BB m := ⟨0, 1 / 2, 0, 1 / 2⟩

end

end RH.Thesis.Ricci.CMOrders

namespace RH.Thesis.Ricci.CMOrders

section
open scoped Quaternion
open _root_.QuaternionAlgebra

/-- Membership in `O₁`: the `ℤ`-span of `f₀ f₁ f₂ f₃`. -/
def memO1 {m : ℤ} (x : BB m) : Prop :=
  ∃ a b c d : ℤ, x = a • f0 m + b • f1 m + c • f2 m + d • f3 m

end

end RH.Thesis.Ricci.CMOrders

namespace RH.Thesis.Ricci.CMOrders

section
open scoped Quaternion
open _root_.QuaternionAlgebra

def Lam1 (m : ℤ) : Submodule ℤ (BB m) := Submodule.span ℤ {f0 m, f1 m, f2 m, f3 m}

end

end RH.Thesis.Ricci.CMOrders

namespace RH.Thesis.Ricci.CMOrders

section
open scoped Quaternion
open _root_.QuaternionAlgebra

def jB (m : ℤ) : BB m := ⟨0, 0, 1, 0⟩

end

end RH.Thesis.Ricci.CMOrders
