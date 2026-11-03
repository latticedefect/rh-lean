import Mathlib
import Vendor.P2M.Definitions.Def_FiniteFields_Dwork_AdditiveCharacter
import P2M.Util -- rule WRAP: p2m_open

namespace P2MW.S_FiniteFields_Dwork_dworkTraceAdditiveCharacter_ne_zero -- rule WRAP: raw platform solution laid under its own namespace (vendor_p2m.py)
open scoped BigOperators WithZero
open FiniteFields.Dwork
variable (k : Type*) (p : ℕ) [Fact p.Prime] [Field k] [hpChar : CharP k p] [Finite k]
attribute [local instance] FiniteFields.Dwork.dw4eResiduePrimeAlgebra
attribute [local instance] FiniteFields.Dwork.dw4eDecidableEq
theorem solution :
    dworkTraceAdditiveCharacter k p ≠ 0 := by
  rw [AddChar.ne_zero_iff]
  have htr := (traceForm_nondegenerate (ZMod p) k).1 (1 : k)
  simp_rw [Algebra.traceForm_apply, one_mul] at htr
  have hex : ∃ x : k, Algebra.trace (ZMod p) k x ≠ 0 := by
    by_contra! hzero
    exact one_ne_zero (htr hzero)
  obtain ⟨x, hx⟩ := hex
  refine ⟨x, ?_⟩
  rw [dworkTraceAdditiveCharacter_apply]
  intro hpow
  have hpdiv : p ∣ (Algebra.trace (ZMod p) k x).val :=
    (dworkPrimitiveRoot_isPrimitiveRoot k p).dvd_of_pow_eq_one _ hpow
  have hval : (Algebra.trace (ZMod p) k x).val = 0 := by
    have hlt := ZMod.val_lt (Algebra.trace (ZMod p) k x)
    by_contra hne
    exact (not_le_of_gt hlt) (Nat.le_of_dvd (Nat.pos_of_ne_zero hne) hpdiv)
  exact hx ((ZMod.val_eq_zero _).mp hval)
