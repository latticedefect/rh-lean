import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.CharP.CharAndCard
import Mathlib.GroupTheory.Sylow
import Mathlib.GroupTheory.Transfer
import Mathlib.GroupTheory.GroupAction.Primitive
import Mathlib.GroupTheory.GroupAction.MultipleTransitivity
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup
import Mathlib.LinearAlgebra.Projectivization.PSL.PSL2

/-!
# PSL(2,5) ≅ A₅, and "a simple group of order 60 is A₅"   (CFSG port, intake — not built)

Ported from AxiomMath/CFSG <path> @ 69cb972f587a3ecc035e092253167ff2e303c962 (Apache-2.0), paths:
* `CFSG/ThirdParty/QiuzhenCFSG/Glauberman/DicksonClassification.lean`   (blob bd8aa4af)
    (`huppert_II_4_7_primitive_degree_six_order_sixty`, `huppert_II_8_25_transitive_degree_six_order_sixty`)
* `CFSG/StronglyEmbedded/Catalog.lean`   (blob 006492ae)   (`nonempty_mulEquiv_alternatingGroup_five`)
* `CFSG/ThirdParty/QiuzhenCFSG/GorensteinWalter/PSL2Cardinality.lean`   (blob da61608a)
    (`sl2_card_formula`, `rootsOfUnity_two_of_char_ne_two`, `psl2_card_formula`)
* `CFSG/Quasithin/Background/DicksonPerfectSL2.lean`   (blob d3980bbe)   (`card_psl2_five`, `nonempty_psl2_five_equiv_alt`)
* `CFSG/Quasithin/Background/DicksonPerfectPSL2.lean`   (blob 2d47a880)   (`card_alt_five`)
Provenance: the `ThirdParty/QiuzhenCFSG/` files are themselves copied by AxiomMath/CFSG from Qiuzhen-CFSG/CFSG
(Tianjiao Nie and contributors; Apache-2.0, upstream commit 96b2a02085dc678f3e0a97b334c31ada599c55fd). Modified here.

Changes for our pin (Lean v4.33.1 / Mathlib 0df444a3...):
* dropped the `module` / `public import` / `public section` / `@[expose]` / `public` wrappers; targeted `import Mathlib.*`
  lines instead of the CFSG-internal imports;
* CFSG-internal names replaced: `GorensteinWalter.PSL2 K` is unfolded to Mathlib's
  `Matrix.ProjectiveSpecialLinearGroup (Fin 2) K`, `GorensteinWalter.IsOddPrimePower q` is re-declared locally with the
  same body (`∃ p n, p.Prime ∧ Odd p ∧ 1 ≤ n ∧ q = p ^ n`), the `open TauCeti` / `Glauberman.Dickson.` prefixes are gone;
* statements and proofs are otherwise verbatim (no proof edits were needed at this pin).

Axiom lines (checked with `lake env lean`; kept as comments):
-- #print axioms RH.CFSG.A5.huppert_II_8_25_transitive_degree_six_order_sixty
-- #print axioms RH.CFSG.A5.nonempty_mulEquiv_alternatingGroup_five
-- #print axioms RH.CFSG.A5.psl2_card_formula
-- #print axioms RH.CFSG.A5.nonempty_psl2_five_equiv_alt
-/

namespace RH.CFSG.A5

universe u

open Matrix

/-- Huppert II.4.7, in the degree-six, order-sixty case used by II.8.25:
a faithful primitive permutation group of degree six and order sixty is `A5`. -/
theorem huppert_II_4_7_primitive_degree_six_order_sixty
    {G Ω : Type u} [Group G] [Finite G] [MulAction G Ω] [Finite Ω]
    [FaithfulSMul G Ω]
    (hprimitive : MulAction.IsPreprimitive G Ω)
    (hΩcard : Nat.card Ω = 6) (hGcard : Nat.card G = 60) :
    Nonempty (G ≃* alternatingGroup (Fin 5)) := by
  classical
  let : Fintype G := Fintype.ofFinite G
  let : Fintype Ω := Fintype.ofFinite Ω
  have : MulAction.IsPreprimitive G Ω := hprimitive
  have hΩfcard : Fintype.card Ω = 6 := by
    simpa [Nat.card_eq_fintype_card] using hΩcard
  let : Nonempty Ω := Fintype.card_pos_iff.mp (by rw [hΩfcard]; norm_num)
  have hnormal_transitive
      (N : Subgroup G) [N.Normal] (hN_ne_bot : N ≠ ⊥) :
      MulAction.IsPretransitive N Ω := by
    apply MulAction.IsQuasiPreprimitive.isPretransitive_of_normal
    intro hfixed
    apply hN_ne_bot
    apply le_antisymm
    · intro g hg
      have hg_one : g = 1 :=
        (faithfulSMul_iff.mp (inferInstance : FaithfulSMul G Ω)) g fun x =>
          (show x ∈ MulAction.fixedPoints N Ω by simp [hfixed]) ⟨g, hg⟩
      simp [hg_one]
    · exact bot_le
  have hnormal_card_dvd_six
      (N : Subgroup G) [N.Normal] (hN_ne_bot : N ≠ ⊥) :
      6 ∣ Nat.card N := by
    let : MulAction.IsPretransitive N Ω := hnormal_transitive N hN_ne_bot
    let a : Ω := Classical.arbitrary Ω
    have hdiv := (MulAction.stabilizer N a).index_dvd_card
    rw [MulAction.index_stabilizer_of_transitive, hΩcard] at hdiv
    exact hdiv
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let P : Sylow 2 G := default
  have hfac60_two : (Nat.factorization 60) 2 = 2 := by
    have hle : 2 ≤ (Nat.factorization 60) 2 :=
      (Nat.prime_two.pow_dvd_iff_le_factorization (by norm_num)).mp
        (by norm_num)
    have hnle : ¬ 3 ≤ (Nat.factorization 60) 2 := by
      intro h
      have hdvd :=
        (Nat.prime_two.pow_dvd_iff_le_factorization (by norm_num)).mpr h
      norm_num at hdvd
    omega
  have hPcard : Nat.card P = 4 := by
    rw [P.card_eq_multiplicity, hGcard]
    rw [hfac60_two]
    norm_num
  have hPindex : P.index = 15 := by
    have hmul := P.card_mul_index
    rw [hPcard, hGcard] at hmul
    omega
  have hSylow2_dvd : Nat.card (Sylow 2 G) ∣ 15 := by
    simpa [hPindex] using P.card_dvd_index
  have hSylow2_not_even : ¬ 2 ∣ Nat.card (Sylow 2 G) :=
    not_dvd_card_sylow 2 G
  have hSylow2_cases :
      Nat.card (Sylow 2 G) = 1 ∨
        Nat.card (Sylow 2 G) = 3 ∨
        Nat.card (Sylow 2 G) = 5 ∨
        Nat.card (Sylow 2 G) = 15 := by
    have hpos : 0 < Nat.card (Sylow 2 G) := Nat.card_pos
    have hle : Nat.card (Sylow 2 G) ≤ 15 :=
      Nat.le_of_dvd (by norm_num) hSylow2_dvd
    interval_cases h : Nat.card (Sylow 2 G) <;> norm_num [h] at *
  have hSylow2card5 : Nat.card (Sylow 2 G) = 5 := by
    rcases hSylow2_cases with hcard1 | hcard3 | hcard5 | hcard15
    · have : Subsingleton (Sylow 2 G) :=
        (Nat.card_eq_one_iff_unique.mp hcard1).1
      let : (P : Subgroup G).Normal := Sylow.normal_of_subsingleton P
      have hP_ne_bot : (P : Subgroup G) ≠ ⊥ := by
        rw [← Subgroup.one_lt_card_iff_ne_bot, hPcard]
        norm_num
      have hdiv := hnormal_card_dvd_six (P : Subgroup G) hP_ne_bot
      rw [hPcard] at hdiv
      norm_num at hdiv
    · let act3 := MulAction.toPermHom G (Sylow 2 G)
      have hker_le_normalizer (Q : Sylow 2 G) :
          act3.ker ≤
            Subgroup.normalizer (Q : Set G) := by
        intro x hx
        have hxperm : act3 x = 1 := hx
        have hxfix : x • Q = Q := by
          have h := DFunLike.congr_fun hxperm Q
          simpa [act3] using h
        exact Sylow.smul_eq_iff_mem_normalizer.mp hxfix
      have hnormalizer_card_twenty :
          Nat.card (Subgroup.normalizer (P : Set G)) = 20 := by
        have hindex :
            (Subgroup.normalizer (P : Set G)).index = 3 := by
          calc
            (Subgroup.normalizer (P : Set G)).index =
                Nat.card (Sylow 2 G) := P.card_eq_index_normalizer.symm
            _ = 3 := hcard3
        have hmul :=
          (Subgroup.normalizer (P : Set G)).card_mul_index
        rw [hindex, hGcard] at hmul
        omega
      have hker_card_dvd_twenty : Nat.card act3.ker ∣ 20 := by
        have hcard := Subgroup.card_dvd_of_le (hker_le_normalizer P)
        rw [hnormalizer_card_twenty] at hcard
        exact hcard
      have hker_bot : act3.ker = ⊥ := by
        by_contra hker
        have hdiv6 := hnormal_card_dvd_six act3.ker hker
        have : 6 ∣ 20 := dvd_trans hdiv6 hker_card_dvd_twenty
        norm_num at this
      have hact3_inj : Function.Injective act3 := by
        rw [← MonoidHom.ker_eq_bot_iff]
        exact hker_bot
      let : Fintype (Sylow 2 G) := Fintype.ofFinite (Sylow 2 G)
      have hSylow2fcard : Fintype.card (Sylow 2 G) = 3 := by
        simpa [Nat.card_eq_fintype_card] using hcard3
      have hcard_le := Nat.card_le_card_of_injective act3 hact3_inj
      have hperm_card : Nat.card (Equiv.Perm (Sylow 2 G)) = 6 := by
        rw [Nat.card_eq_fintype_card]
        simp [Fintype.card_perm, hSylow2fcard, Nat.factorial]
      rw [hGcard, hperm_card] at hcard_le
      omega
    · exact hcard5
    · have hnormalizer_card_four :
          Nat.card (Subgroup.normalizer (P : Set G)) = 4 := by
        have hindex :
            (Subgroup.normalizer (P : Set G)).index = 15 := by
          calc
            (Subgroup.normalizer (P : Set G)).index =
                Nat.card (Sylow 2 G) := P.card_eq_index_normalizer.symm
            _ = 15 := hcard15
        have hmul :=
          (Subgroup.normalizer (P : Set G)).card_mul_index
        rw [hindex, hGcard] at hmul
        omega
      have hnormalizer_eq :
          Subgroup.normalizer (P : Set G) =
            (P : Subgroup G) := by
        symm
        apply Subgroup.eq_of_le_of_card_ge
          (show (P : Subgroup G) ≤ Subgroup.normalizer (P : Set G) from
            Subgroup.le_normalizer)
        rw [hnormalizer_card_four, hPcard]
      have hnormalizer_le_centralizer :
          Subgroup.normalizer (P : Set G) ≤
            Subgroup.centralizer (P : Set G) := by
        rw [hnormalizer_eq]
        intro x hx
        rw [Subgroup.mem_centralizer_iff]
        intro y hy
        let xP : P := ⟨x, hx⟩
        let yP : P := ⟨y, hy⟩
        let : IsMulCommutative P :=
          IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 2) (by
            calc
              Nat.card P = 4 := by simpa only [P.coe_coe] using hPcard
              _ = 2 ^ 2 := by norm_num)
        exact congrArg Subtype.val
          ((@IsMulCommutative.is_comm P _ inferInstance).comm yP xP)
      let K : Subgroup G :=
        (MonoidHom.transferSylow P hnormalizer_le_centralizer).ker
      let : K.Normal := inferInstance
      have hcomp : K.IsComplement' P := by
        exact MonoidHom.ker_transferSylow_isComplement'
          P hnormalizer_le_centralizer
      have hKcard : Nat.card K = 15 := by
        have hmul := hcomp.card_mul_card
        rw [hPcard, hGcard] at hmul
        omega
      have hK_ne_bot : K ≠ ⊥ := by
        rw [← Subgroup.one_lt_card_iff_ne_bot, hKcard]
        norm_num
      have hdiv := hnormal_card_dvd_six K hK_ne_bot
      rw [hKcard] at hdiv
      norm_num at hdiv
  let act2 := MulAction.toPermHom G (Sylow 2 G)
  have hker_le_normalizer (Q : Sylow 2 G) :
      act2.ker ≤ Subgroup.normalizer (Q : Set G) := by
    intro x hx
    have hxperm : act2 x = 1 := hx
    have hxfix : x • Q = Q := by
      have h := DFunLike.congr_fun hxperm Q
      simpa [act2] using h
    exact Sylow.smul_eq_iff_mem_normalizer.mp hxfix
  have hnormalizer_card_twelve :
      Nat.card (Subgroup.normalizer (P : Set G)) = 12 := by
    have hindex :
        (Subgroup.normalizer (P : Set G)).index = 5 := by
      calc
        (Subgroup.normalizer (P : Set G)).index =
            Nat.card (Sylow 2 G) := P.card_eq_index_normalizer.symm
        _ = 5 := hSylow2card5
    have hmul :=
      (Subgroup.normalizer (P : Set G)).card_mul_index
    rw [hindex, hGcard] at hmul
    omega
  have hker_card_dvd_twelve : Nat.card act2.ker ∣ 12 := by
    have hcard := Subgroup.card_dvd_of_le (hker_le_normalizer P)
    rw [hnormalizer_card_twelve] at hcard
    exact hcard
  have hker_bot : act2.ker = ⊥ := by
    by_contra hker_ne_bot
    have hdiv6 := hnormal_card_dvd_six act2.ker hker_ne_bot
    have hker_cases : Nat.card act2.ker = 6 ∨ Nat.card act2.ker = 12 := by
      have hpos : 0 < Nat.card act2.ker := Nat.card_pos
      have hle : Nat.card act2.ker ≤ 12 :=
        Nat.le_of_dvd (by norm_num) hker_card_dvd_twelve
      interval_cases h : Nat.card act2.ker <;> norm_num [h] at *
    rcases hker_cases with hker6 | hker12
    · let K : Subgroup G := act2.ker
      let : K.Normal := inferInstance
      let : Fact (Nat.Prime 3) := ⟨by decide⟩
      let Q : Sylow 3 K := default
      have hfac6_three : (Nat.factorization 6) 3 = 1 := by
        rw [show 6 = 3 * 2 by norm_num,
          Nat.factorization_mul_apply_of_coprime (by norm_num : Nat.Coprime 3 2),
          Nat.prime_three.factorization_self,
          Nat.factorization_eq_zero_of_not_dvd (by norm_num : ¬ 3 ∣ 2)]
      have hQcard : Nat.card Q = 3 := by
        rw [Q.card_eq_multiplicity, show Nat.card K = 6 from hker6]
        rw [hfac6_three]
        norm_num
      have hQindex : Q.index = 2 := by
        have hmul := Q.card_mul_index
        rw [hQcard, show Nat.card K = 6 from hker6] at hmul
        omega
      have hSylow3_dvd : Nat.card (Sylow 3 K) ∣ 2 := by
        simpa [hQindex] using Q.card_dvd_index
      have hSylow3_mod := card_sylow_modEq_one 3 K
      have hSylow3card1 : Nat.card (Sylow 3 K) = 1 := by
        have hpos : 0 < Nat.card (Sylow 3 K) := Nat.card_pos
        have hle : Nat.card (Sylow 3 K) ≤ 2 :=
          Nat.le_of_dvd (by norm_num) hSylow3_dvd
        interval_cases h : Nat.card (Sylow 3 K)
        · rfl
        · have hfalse : ¬(2 : ℕ) ≡ 1 [MOD 3] := by decide
          exact (hfalse (h ▸ hSylow3_mod)).elim
      have : Subsingleton (Sylow 3 K) :=
        (Nat.card_eq_one_iff_unique.mp hSylow3card1).1
      let : (Q : Subgroup K).Characteristic :=
        Sylow.characteristic_of_subsingleton Q
      let QG : Subgroup G := (Q : Subgroup K).map K.subtype
      let : QG.Normal := inferInstance
      have hQGcard : Nat.card QG = 3 := by
        rw [Subgroup.card_map_of_injective K.subtype_injective, hQcard]
      have hQG_ne_bot : QG ≠ ⊥ := by
        rw [← Subgroup.one_lt_card_iff_ne_bot, hQGcard]
        norm_num
      have hdiv := hnormal_card_dvd_six QG hQG_ne_bot
      rw [hQGcard] at hdiv
      norm_num at hdiv
    · let K : Subgroup G := act2.ker
      let : K.Normal := inferInstance
      let Q : Sylow 2 K := default
      have hfac12_two : (Nat.factorization 12) 2 = 2 := by
        have hle : 2 ≤ (Nat.factorization 12) 2 :=
          (Nat.prime_two.pow_dvd_iff_le_factorization (by norm_num)).mp
            (by norm_num)
        have hnle : ¬ 3 ≤ (Nat.factorization 12) 2 := by
          intro h
          have hdvd :=
            (Nat.prime_two.pow_dvd_iff_le_factorization (by norm_num)).mpr h
          norm_num at hdvd
        omega
      have hQcard : Nat.card Q = 4 := by
        rw [Q.card_eq_multiplicity, show Nat.card K = 12 from hker12]
        rw [hfac12_two]
        norm_num
      obtain ⟨R, hQR⟩ := Q.exists_comap_subtype_eq
      have hK_le_normalizer : K ≤ Subgroup.normalizer (R : Set G) :=
        hker_le_normalizer R
      have hQnormal : (Q : Subgroup K).Normal := by
        rw [← hQR]
        change (R.subgroupOf K).Normal
        exact Subgroup.normal_subgroupOf_of_le_normalizer hK_le_normalizer
      let : (Q : Subgroup K).Characteristic :=
        Sylow.characteristic_of_normal Q hQnormal
      let QG : Subgroup G := (Q : Subgroup K).map K.subtype
      let : QG.Normal := inferInstance
      have hQGcard : Nat.card QG = 4 := by
        rw [Subgroup.card_map_of_injective K.subtype_injective, hQcard]
      have hQG_ne_bot : QG ≠ ⊥ := by
        rw [← Subgroup.one_lt_card_iff_ne_bot, hQGcard]
        norm_num
      have hdiv := hnormal_card_dvd_six QG hQG_ne_bot
      rw [hQGcard] at hdiv
      norm_num at hdiv
  have hact2_inj : Function.Injective act2 := by
    rw [← MonoidHom.ker_eq_bot_iff]
    exact hker_bot
  let : Fintype (Sylow 2 G) := Fintype.ofFinite (Sylow 2 G)
  have hSylow2fcard : Fintype.card (Sylow 2 G) = 5 := by
    simpa [Nat.card_eq_fintype_card] using hSylow2card5
  let eΩ2 : Sylow 2 G ≃ Fin 5 := Fintype.equivFinOfCardEq hSylow2fcard
  let actFin2 : G →* Equiv.Perm (Fin 5) :=
    (Equiv.permCongrHom eΩ2).toMonoidHom.comp act2
  have hactFin2_inj : Function.Injective actFin2 := by
    intro x y hxy
    apply hact2_inj
    apply (Equiv.permCongrHom eΩ2).injective
    simpa [actFin2] using hxy
  let A : Subgroup (Equiv.Perm (Fin 5)) := actFin2.range
  let eRange : G ≃* A :=
    MulEquiv.ofBijective actFin2.rangeRestrict
      ⟨fun x y hxy => hactFin2_inj (congrArg Subtype.val hxy),
        MonoidHom.rangeRestrict_surjective actFin2⟩
  have hAcard : Nat.card A = 60 := by
    rw [← Nat.card_congr eRange.toEquiv, hGcard]
  have hperm5card : Nat.card (Equiv.Perm (Fin 5)) = 120 := by
    norm_num [Fintype.card_perm, Nat.factorial]
  have hAindex : A.index = 2 := by
    have hmul := A.index_mul_card
    rw [hAcard, hperm5card] at hmul
    omega
  have hAalt : A = alternatingGroup (Fin 5) :=
    Equiv.Perm.eq_alternatingGroup_of_index_eq_two hAindex
  exact ⟨eRange.trans (MulEquiv.subgroupCongr hAalt)⟩

/-- Huppert II.8.25: a faithful transitive permutation group of degree six
and order sixty is `A5`. -/
theorem huppert_II_8_25_transitive_degree_six_order_sixty
    {G Ω : Type u} [Group G] [Finite G] [MulAction G Ω] [Finite Ω]
    [FaithfulSMul G Ω]
    (htransitive : MulAction.IsPretransitive G Ω)
    (hΩcard : Nat.card Ω = 6) (hGcard : Nat.card G = 60) :
    Nonempty (G ≃* alternatingGroup (Fin 5)) := by
  have htwo_transitive : MulAction.IsMultiplyPretransitive G Ω 2 := by
    classical
    let := Fintype.ofFinite Ω
    let : Fact (Nat.Prime 5) := ⟨by decide⟩
    have hΩfcard : Fintype.card Ω = 6 := by
      simpa [Nat.card_eq_fintype_card] using hΩcard
    have hfive : 5 ∣ Nat.card G := by
      rw [hGcard]
      norm_num
    obtain ⟨g, hgorder⟩ := exists_prime_orderOf_dvd_card' 5 hfive
    let σ : Equiv.Perm Ω := MulAction.toPerm g
    have hσorder : orderOf σ = 5 := by
      calc
        orderOf σ = orderOf g :=
          orderOf_injective (MulAction.toPermHom G Ω)
            (MulAction.toPerm_injective : Function.Injective
              (MulAction.toPerm : G → Equiv.Perm Ω)) g
        _ = 5 := hgorder
    have hσcycle : σ.IsCycle :=
      Equiv.Perm.isCycle_of_prime_order'
        (by simpa [hσorder] using (Fact.out : Nat.Prime 5))
        (by rw [hΩfcard, hσorder]; norm_num)
    have hfixed_card : Nat.card (Function.fixedPoints σ) = 1 := by
      rw [Nat.card_eq_fintype_card, σ.card_fixedPoints, hσcycle.cycleType,
        Multiset.sum_singleton, ← hσcycle.orderOf, hσorder, hΩfcard]
    have hfixed_nonempty : Nonempty (Function.fixedPoints σ) :=
      Finite.card_pos_iff.mp (by rw [hfixed_card]; norm_num)
    obtain ⟨x, hx⟩ := hfixed_nonempty
    have hσx : σ x = x := hx
    have hfixed_unique {y : Ω} (hy : σ y = y) : y = x := by
      have hsub : Subsingleton (Function.fixedPoints σ) :=
        (Nat.card_eq_one_iff_unique.mp hfixed_card).1
      exact congrArg Subtype.val
        (hsub.elim (⟨y, hy⟩ : Function.fixedPoints σ) ⟨x, hx⟩)
    rw [MulAction.is_two_pretransitive_iff]
    intro a b c d hab hcd
    obtain ⟨u, hu⟩ := htransitive.exists_smul_eq a x
    obtain ⟨v, hv⟩ := htransitive.exists_smul_eq x c
    have hub_ne : u • b ≠ x := by
      intro hub
      exact hab (smul_left_cancel u (hu.trans hub.symm))
    have hvd_ne : v⁻¹ • d ≠ x := by
      intro hvd
      apply hcd
      calc
        c = v • x := hv.symm
        _ = v • (v⁻¹ • d) := by rw [hvd]
        _ = d := smul_inv_smul v d
    have hσub : σ (u • b) ≠ u • b := by
      intro hfix
      exact hub_ne (hfixed_unique hfix)
    have hσvd : σ (v⁻¹ • d) ≠ v⁻¹ • d := by
      intro hfix
      exact hvd_ne (hfixed_unique hfix)
    obtain ⟨n, hn⟩ := hσcycle.exists_pow_eq hσub hσvd
    have hperm_pow : MulAction.toPerm (g ^ n) = σ ^ n := by
      change (MulAction.toPermHom G Ω) (g ^ n) = σ ^ n
      rw [map_pow]
      rfl
    have hgpow_b : (g ^ n) • (u • b) = v⁻¹ • d := by
      change (MulAction.toPerm (g ^ n)) (u • b) = v⁻¹ • d
      rw [hperm_pow]
      exact hn
    have hσpow_x (k : ℕ) : (σ ^ k) x = x := by
      induction k with
      | zero => simp
      | succ k ih =>
          rw [pow_succ, Equiv.Perm.mul_apply, hσx, ih]
    have hgpow_x : (g ^ n) • x = x := by
      change (MulAction.toPerm (g ^ n)) x = x
      rw [hperm_pow]
      exact hσpow_x n
    refine ⟨v * g ^ n * u, ?_, ?_⟩
    · simp only [mul_smul]
      rw [hu, hgpow_x, hv]
    · simp only [mul_smul]
      rw [hgpow_b, smul_inv_smul]
  have hprimitive : MulAction.IsPreprimitive G Ω :=
    MulAction.isPreprimitive_of_is_two_pretransitive htwo_transitive
  exact huppert_II_4_7_primitive_degree_six_order_sixty
    hprimitive hΩcard hGcard

theorem nonempty_mulEquiv_alternatingGroup_five {G : Type*} [Group G] [Finite G]
    [IsSimpleGroup G] (hG : Nat.card G = 60) : Nonempty (G ≃* alternatingGroup (Fin 5)) := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  obtain ⟨P⟩ : Nonempty (Sylow 5 G) := inferInstance
  have hP : Nat.card P = 5 := by
    rw [Sylow.card_eq_multiplicity, hG, show (60 : ℕ) = 5 * 12 by rfl,
      Nat.factorization_mul (by norm_num) (by norm_num), Finsupp.add_apply,
      Nat.Prime.factorization_self (by norm_num),
      Nat.factorization_eq_zero_of_not_dvd (by norm_num)]
    norm_num
  have hnot_normal : ¬ (P : Subgroup G).Normal := fun hN => by
    rcases hN.eq_bot_or_eq_top with h | h
    · rw [h, Subgroup.card_bot] at hP
      omega
    · rw [h, Subgroup.card_top, hG] at hP
      omega
  have hcard : Nat.card (Sylow 5 G) = 6 := by
    have hmod := card_sylow_modEq_one 5 G
    have hdvd : Nat.card (Sylow 5 G) ∣ 12 := by
      have h := P.card_dvd_index
      rwa [(P : Subgroup G).index_eq_card, show Nat.card (G ⧸ (P : Subgroup G)) = 12 by
        have := (P : Subgroup G).card_mul_index
        rw [hP, hG, (P : Subgroup G).index_eq_card] at this
        omega] at h
    have hpos : 0 < Nat.card (Sylow 5 G) := Nat.card_pos
    have hle := Nat.le_of_dvd (by norm_num) hdvd
    have hne1 : Nat.card (Sylow 5 G) ≠ 1 := fun h1 => by
      have : Subsingleton (Sylow 5 G) := (Nat.card_eq_one_iff_unique.mp h1).1
      exact hnot_normal (Sylow.normal_of_subsingleton P)
    unfold Nat.ModEq at hmod
    interval_cases h : Nat.card (Sylow 5 G) <;> simp_all
  have hfaithful : FaithfulSMul G (Sylow 5 G) := by
    let φ := MulAction.toPermHom G (Sylow 5 G)
    rcases (MonoidHom.normal_ker φ).eq_bot_or_eq_top with hk | hk
    · refine ⟨fun {g h} hgh => ?_⟩
      have : φ g = φ h := Equiv.ext hgh
      exact (MonoidHom.ker_eq_bot_iff φ).mp hk this
    · refine absurd ?_ hnot_normal
      rw [← Subgroup.normalizer_eq_top_iff, eq_top_iff]
      intro g _
      have hg : g ∈ φ.ker := hk ▸ Subgroup.mem_top g
      exact Sylow.smul_eq_iff_mem_normalizer.mp (congrArg (fun σ : Equiv.Perm (Sylow 5 G) => σ P) hg)
  exact huppert_II_8_25_transitive_degree_six_order_sixty
    (Ω := Sylow 5 G) inferInstance hcard hG

/-- A positive power of an odd prime (CFSG `GorensteinWalter.IsOddPrimePower`, same body). -/
def IsOddPrimePower (q : ℕ) : Prop :=
  ∃ p n : ℕ, p.Prime ∧ Odd p ∧ 1 ≤ n ∧ q = p ^ n

section Cardinalities

noncomputable section

open scoped MatrixGroups

private lemma specialLinearGroup_fin_two_card_eq_det_ker
    (K : Type*) [Field K] [Fintype K] :
    Nat.card (Matrix.SpecialLinearGroup (Fin 2) K) =
      Nat.card ((Matrix.GeneralLinearGroup.det :
        Matrix.GeneralLinearGroup (Fin 2) K →* Kˣ).ker) := by
  let f : Matrix.SpecialLinearGroup (Fin 2) K →*
      (Matrix.GeneralLinearGroup.det :
        Matrix.GeneralLinearGroup (Fin 2) K →* Kˣ).ker :=
    Matrix.SpecialLinearGroup.toGL.codRestrict _ (by
      intro A
      exact MonoidHom.mem_ker.mpr
        (Matrix.SpecialLinearGroup.coeToGL_det A))
  have hf_inj : Function.Injective f := by
    intro A B h
    apply Matrix.SpecialLinearGroup.toGL_injective
    exact congrArg Subtype.val h
  have hf_surj : Function.Surjective f := by
    intro A
    refine ⟨⟨(A : Matrix.GeneralLinearGroup (Fin 2) K).1, ?_⟩, ?_⟩
    · have hdet := MonoidHom.mem_ker.mp A.property
      change ((A : Matrix.GeneralLinearGroup (Fin 2) K).1).det = 1
      simpa [Matrix.GeneralLinearGroup.val_det_apply] using
        congrArg Units.val hdet
    · apply Subtype.ext
      apply Units.ext
      rfl
  exact Nat.card_congr (MulEquiv.ofBijective f ⟨hf_inj, hf_surj⟩).toEquiv

/-- The order formula `|SL₂(K)| = q(q² - 1)` for a finite field of order
`q = Nat.card K`. -/
theorem sl2_card_formula (K : Type*) [Field K] [Finite K] :
    Nat.card (Matrix.SpecialLinearGroup (Fin 2) K) =
      Nat.card K * (Nat.card K ^ 2 - 1) := by
  classical
  let : Fintype K := Fintype.ofFinite K
  let d : Matrix.GeneralLinearGroup (Fin 2) K →* Kˣ :=
    Matrix.GeneralLinearGroup.det
  have hdet_surj : Function.Surjective d :=
    Matrix.GeneralLinearGroup.det_surjective
  have hidx : d.ker.index = Nat.card Kˣ := by
    rw [Subgroup.index_ker, MonoidHom.range_eq_top.mpr hdet_surj,
      Subgroup.card_top]
  have hGL : Nat.card (Matrix.GeneralLinearGroup (Fin 2) K) =
      (Fintype.card K ^ 2 - 1) *
        (Fintype.card K ^ 2 - Fintype.card K) := by
    rw [Matrix.card_GL_field]
    norm_num [Fintype.card_fin]
  have hker : Nat.card d.ker * d.ker.index =
      Nat.card (Matrix.GeneralLinearGroup (Fin 2) K) :=
    Subgroup.card_mul_index d.ker
  have hunit : Fintype.card Kˣ = Fintype.card K - 1 :=
    Fintype.card_units K
  have hGL' : Fintype.card (Matrix.GeneralLinearGroup (Fin 2) K) =
      (Fintype.card K ^ 2 - 1) *
        (Fintype.card K ^ 2 - Fintype.card K) := by
    simpa only [Nat.card_eq_fintype_card] using hGL
  have hker' : Nat.card d.ker * (Fintype.card K - 1) =
      (Fintype.card K ^ 2 - 1) *
        (Fintype.card K ^ 2 - Fintype.card K) := by
    simpa [hidx, hunit, hGL'] using hker
  have hq : 1 < Fintype.card K :=
    Fintype.one_lt_card_iff_nontrivial.mpr inferInstance
  have hqsub : 0 < Fintype.card K - 1 := Nat.sub_pos_of_lt hq
  have hfactor : Fintype.card K ^ 2 - Fintype.card K =
      Fintype.card K * (Fintype.card K - 1) := by
    rw [pow_two, Nat.mul_sub_left_distrib]
    simp
  have hker'' : Nat.card d.ker * (Fintype.card K - 1) =
      (Fintype.card K * (Fintype.card K ^ 2 - 1)) *
        (Fintype.card K - 1) := by
    calc
      Nat.card d.ker * (Fintype.card K - 1) =
          (Fintype.card K ^ 2 - 1) *
            (Fintype.card K ^ 2 - Fintype.card K) := hker'
      _ = (Fintype.card K * (Fintype.card K ^ 2 - 1)) *
          (Fintype.card K - 1) := by rw [hfactor]; ac_rfl
  have hcardker : Nat.card d.ker =
      Fintype.card K * (Fintype.card K ^ 2 - 1) :=
    Nat.eq_of_mul_eq_mul_right hqsub hker''
  rw [specialLinearGroup_fin_two_card_eq_det_ker, hcardker]
  simp only [Nat.card_eq_fintype_card]

/-- Over a field of characteristic different from two, the two square roots
of one are exactly `1` and `-1`. -/
theorem rootsOfUnity_two_of_char_ne_two
    (K : Type*) [Field K] [Finite K] (hchar : (2 : K) ≠ 0) :
    Nat.card (rootsOfUnity 2 K) = 2 := by
  let : Fintype K := Fintype.ofFinite K
  let z : rootsOfUnity 2 K :=
    ⟨(-1 : Kˣ), by
      rw [mem_rootsOfUnity]
      apply Units.ext
      simp [pow_two]⟩
  have hz : z ≠ (1 : rootsOfUnity 2 K) := by
    intro hz
    have hvU : (-1 : Kˣ) = 1 := by
      simpa [z] using
        congrArg (fun x : rootsOfUnity 2 K ↦ (x : Kˣ)) hz
    have hv' : (-1 : K) = 1 := congrArg Units.val hvU
    apply hchar
    calc
      (2 : K) = 1 - (-1) := by ring
      _ = 1 - 1 := by rw [hv']
      _ = 0 := by ring
  apply (Nat.card_eq_two_iff' (1 : rootsOfUnity 2 K)).2
  refine ⟨z, hz, ?_⟩
  intro y hy
  have hyPow : (y : Kˣ) ^ 2 = 1 :=
    (mem_rootsOfUnity 2 (y : Kˣ)).mp y.property
  let a : K := ((y : Kˣ) : K)
  have hyPow' : a ^ 2 = 1 := by
    simpa [a] using congrArg Units.val hyPow
  have hfactor : (a - 1) * (a + 1) = 0 := by
    calc
      (a - 1) * (a + 1) = a ^ 2 - 1 := by ring
      _ = 0 := by rw [hyPow']; ring
  rcases mul_eq_zero.mp hfactor with hminus | hplus
  · exfalso
    apply hy
    apply Subtype.ext
    apply Units.ext
    change a = 1
    exact sub_eq_zero.mp hminus
  · apply Subtype.ext
    apply Units.ext
    change a = -1
    exact eq_neg_of_add_eq_zero_left hplus

/-- The order formula `|PSL₂(K)| = q(q² - 1) / 2` when the finite field
order `q = Nat.card K` is an odd prime power. -/
theorem psl2_card_formula
    (K : Type*) [Field K] [Finite K]
    (hodd : IsOddPrimePower (Nat.card K)) :
    Nat.card (Matrix.ProjectiveSpecialLinearGroup (Fin 2) K) = Nat.card K * (Nat.card K ^ 2 - 1) / 2 := by
  let : Fintype K := Fintype.ofFinite K
  rcases hodd with ⟨p, n, hp, hpOdd, _hn, hcard⟩
  have hcardF : Fintype.card K = p ^ n := by
    rw [← Nat.card_eq_fintype_card]
    exact hcard
  let : Fact p.Prime := ⟨hp⟩
  let : CharP K p := charP_of_card_eq_prime_pow hcardF
  have hchar : (2 : K) ≠ 0 := by
    intro h2
    have hpdiv : p ∣ 2 := (CharP.cast_eq_zero_iff K p 2).mp h2
    have hp2 : p = 2 :=
      (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hpdiv
    subst p
    rcases hpOdd with ⟨k, hk⟩
    omega
  have hc : Nat.card (Subgroup.center
      (Matrix.SpecialLinearGroup (Fin 2) K)) = 2 := by
    let e := Matrix.SpecialLinearGroup.center_equiv_rootsOfUnity'
      (i := (0 : Fin 2)) (R := K)
    rw [Nat.card_congr e.toEquiv]
    exact rootsOfUnity_two_of_char_ne_two K hchar
  change Nat.card (Matrix.SpecialLinearGroup (Fin 2) K ⧸
    Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) K)) = _
  rw [← Subgroup.index_eq_card]
  have hi := Subgroup.index_mul_card
    (Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) K))
  rw [hc, sl2_card_formula] at hi
  have heq : Nat.card K * (Nat.card K ^ 2 - 1) =
      2 * (Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) K)).index := by
    calc
      Nat.card K * (Nat.card K ^ 2 - 1) =
          (Subgroup.center
            (Matrix.SpecialLinearGroup (Fin 2) K)).index * 2 := hi.symm
      _ = 2 * (Subgroup.center
          (Matrix.SpecialLinearGroup (Fin 2) K)).index := Nat.mul_comm _ _
  have hdvd : 2 ∣ Nat.card K * (Nat.card K ^ 2 - 1) := ⟨_, heq⟩
  exact ((Nat.div_eq_iff_eq_mul_right (by norm_num) hdvd).2 heq).symm

end

end Cardinalities

theorem card_psl2_five :
    Nat.card (Matrix.ProjectiveSpecialLinearGroup (Fin 2) (ZMod 5)) = 60 := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have hF : Nat.card (ZMod 5) = 5 ^ 1 := by rw [Nat.card_zmod, pow_one]
  rw [psl2_card_formula (ZMod 5) ⟨5, 1, by norm_num, by decide, le_rfl, hF⟩,
    Nat.card_zmod]
  norm_num

theorem nonempty_psl2_five_equiv_alt :
    Nonempty (Matrix.ProjectiveSpecialLinearGroup (Fin 2) (ZMod 5) ≃*
      alternatingGroup (Fin 5)) := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have hsimple : IsSimpleGroup (Matrix.ProjectiveSpecialLinearGroup (Fin 2) (ZMod 5)) :=
    Matrix.ProjectiveSpecialLinearGroup.rank_two_simple (by rw [Nat.card_zmod]; norm_num)
  exact nonempty_mulEquiv_alternatingGroup_five card_psl2_five

theorem card_alt_five : Nat.card (alternatingGroup (Fin 5)) = 60 := by
  rw [Nat.card_eq_fintype_card]
  decide +kernel

end RH.CFSG.A5
