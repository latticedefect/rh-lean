-- VENDORED from intake/raw/plans_2026-10-31/cfsg/S3.lean@4cc612c (namespace RH.CFSG.S3): the module laid out at Gate A as Plans.Oct31.S3, minus the
-- declarations frozen in [], namespaces {'CFSG': 'RH.CFSG'} applied, node theorems renamed `_vendored`.
-- Generator: scripts/pipeline/vendor.py unit17. Do not edit; regenerate.
import Mathlib.GroupTheory.Sylow
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.Algebra.Field.ZMod

/-!
# GL(2,2) ≅ S₃, and "a non-abelian group of order 6 is S₃"   (RH.CFSG port, intake — not built)

Ported from AxiomMath/RH.CFSG <path> @ 69cb972f587a3ecc035e092253167ff2e303c962 (Apache-2.0), paths:
* `CFSG/GH74/M12/HypGroup.lean`
    (`eq_one_or_eq_of_mem_zpowers_of_orderOf_two`, `nonempty_mulEquiv_perm_three_of_card_six_vendored`)
* `CFSG/Quasithin/Vol2/Ch12Sec2H3.lean` (`card_GL2`, `nonempty_gl2_mulEquiv_perm3_vendored`)

Changes for our pin (Lean v4.33.1 / Mathlib 0df444a3...):
* dropped the `module` / `public import` / `public section` wrappers and the ~60 unrelated `public import Mathlib.*`
  and CFSG-internal imports; targeted `import Mathlib.*` lines instead;
* namespace `RH.CFSG.GH74.M12.Hyp` / `RH.CFSG.Quasithin.H13.GL4` → `RH.CFSG.S3`; `GL` is `Matrix.GeneralLinearGroup`
  through `open Matrix` (as in the source);
* statements verbatim; one proof edit (marked `PORT:`): `Nat.card_perm` does not exist at our pin, so the order of
  `Equiv.Perm (K ⧸ zpowers t)` is computed through `Fintype.card_perm`.

Axiom lines (checked with `lake env lean`; kept as comments):
-- #print axioms RH.CFSG.S3.nonempty_mulEquiv_perm_three_of_card_six_vendored
-- #print axioms RH.CFSG.S3.nonempty_gl2_mulEquiv_perm3_vendored
-/

namespace RH.CFSG.S3

open Subgroup Matrix

theorem eq_one_or_eq_of_mem_zpowers_of_orderOf_two {K : Type*} [Group K] {t x : K}
    (ht : orderOf t = 2) (hx : x ∈ zpowers t) : x = 1 ∨ x = t := by
  obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.1 hx
  rw [← zpow_mod_orderOf, ht]
  have : n % ((2 : ℕ) : ℤ) = 0 ∨ n % ((2 : ℕ) : ℤ) = 1 := by omega
  rcases this with h | h
  · left; rw [h]; simp
  · right; rw [h]; simp

theorem nonempty_mulEquiv_perm_three_of_card_six_vendored {K : Type*} [Group K] [Finite K]
    (hK : Nat.card K = 6) (a b : K) (hab : a * b ≠ b * a) :
    Nonempty (K ≃* Equiv.Perm (Fin 3)) := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨t, ht⟩ := exists_prime_orderOf_dvd_card' 2 (by rw [hK]; norm_num)
  have hSc : Nat.card (zpowers t) = 2 := by rw [Nat.card_zpowers, ht]
  have hidx : (zpowers t).index = 3 := by
    have := (zpowers t).card_mul_index
    rw [hSc, hK] at this
    omega
  have hcardQ : Nat.card (K ⧸ zpowers t) = 3 := by rw [← Subgroup.index_eq_card, hidx]
  let φ : K →* Equiv.Perm (K ⧸ zpowers t) := MulAction.toPermHom K (K ⧸ zpowers t)
  have hker : φ.ker = (zpowers t).normalCore := (Subgroup.normalCore_eq_ker _).symm
  have hkerle : φ.ker ≤ zpowers t := by rw [hker]; exact Subgroup.normalCore_le _
  have hker_bot : φ.ker = ⊥ := by
    by_contra hne
    have hcd : Nat.card φ.ker ∣ 2 := by
      rw [← hSc]; exact Subgroup.card_dvd_of_le hkerle
    have hne1 : Nat.card φ.ker ≠ 1 := fun h => hne (Subgroup.eq_bot_of_card_eq _ h)
    have h2 : Nat.card φ.ker = 2 := by
      rcases (Nat.dvd_prime Nat.prime_two).1 hcd with h | h
      · exact absurd h hne1
      · exact h
    have hSeq : φ.ker = zpowers t :=
      Subgroup.eq_of_le_of_card_ge hkerle (by rw [hSc, h2])
    have hnorm : (zpowers t).Normal := hSeq ▸ φ.normal_ker
    have hcentral : ∀ k : K, k * t = t * k := by
      intro k
      have hmem : k * t * k⁻¹ ∈ zpowers t := hnorm.conj_mem t (Subgroup.mem_zpowers t) k
      have hord : orderOf (k * t * k⁻¹) = 2 := by
        have := MulEquiv.orderOf_eq (MulAut.conj k) t
        simpa [ht] using this
      rcases eq_one_or_eq_of_mem_zpowers_of_orderOf_two ht hmem with h | h
      · rw [h] at hord; simp at hord
      · rw [mul_inv_eq_iff_eq_mul] at h; exact h
    have hle : (QuotientGroup.mk' (zpowers t)).ker ≤ Subgroup.center K := by
      rw [QuotientGroup.ker_mk']
      intro x hx
      rcases eq_one_or_eq_of_mem_zpowers_of_orderOf_two ht hx with rfl | rfl
      · exact Subgroup.one_mem _
      · rw [Subgroup.mem_center_iff]
        intro g
        exact hcentral g
    have : IsCyclic (K ⧸ zpowers t) := by
      have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
      exact isCyclic_of_prime_card hcardQ
    have hcomm : IsMulCommutative K :=
      MonoidHom.isMulCommutative_of_isCyclic_of_ker_le_center (QuotientGroup.mk' (zpowers t)) hle
    exact hab (hcomm.is_comm.comm a b)
  have hinj : Function.Injective φ := (MonoidHom.ker_eq_bot_iff φ).1 hker_bot
  have hcardP : Nat.card (Equiv.Perm (K ⧸ zpowers t)) = 6 := by
    -- PORT: `Nat.card_perm` is not in our Mathlib; go through `Fintype.card_perm`
    let : Fintype (K ⧸ zpowers t) := Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, ← Nat.card_eq_fintype_card, hcardQ]; rfl
  have hbij : Function.Bijective φ :=
    (Nat.bijective_iff_injective_and_card φ).2 ⟨hinj, by rw [hK, hcardP]⟩
  exact ⟨(MulEquiv.ofBijective φ hbij).trans
    (Equiv.permCongrHom (Finite.equivFinOfCardEq hcardQ))⟩

theorem card_GL2 : Nat.card (GL (Fin 2) (ZMod 2)) = 6 := by
  rw [Matrix.card_GL_field]
  decide

theorem nonempty_gl2_mulEquiv_perm3_vendored : Nonempty (GL (Fin 2) (ZMod 2) ≃* Equiv.Perm (Fin 3)) := by
  let ua : GL (Fin 2) (ZMod 2) := ⟨!![1, 1; 0, 1], !![1, 1; 0, 1], by decide, by decide⟩
  let ub : GL (Fin 2) (ZMod 2) := ⟨!![1, 0; 1, 1], !![1, 0; 1, 1], by decide, by decide⟩
  have hab : ua * ub ≠ ub * ua := fun h => absurd (congrArg Units.val h) (by decide)
  exact nonempty_mulEquiv_perm_three_of_card_six_vendored card_GL2 ua ub hab

end RH.CFSG.S3
