import Vendor.Whole.Dec13.AlpogeStatements.EffectiveSubspace
import Vendor.Whole.Dec13.AlpogeStatements.EffectiveRoth
import Vendor.Whole.Dec13.AlpogeStatements.EffectiveRidout
import Vendor.Whole.Dec13.AlpogeStatements.AbcInequalityRationals
import Vendor.Whole.Dec13.AlpogeStatements.ExtendedRiemannHypothesis
import Vendor.Whole.Dec13.AlpogeStatements.SzpiroConjecture
import Vendor.Whole.Dec14.AbcSubspace.AbcSubspace
import Vendor.Whole.Dec14.AbcFormalConjectures.AbcFormalConjectures
import Vendor.Whole.Dec14.ERHBridge.ERHBridge

/-!
# Alpöge's statements, verified outside the tree: what they close here

Tom: "Record them". Andrew Sutherland's verification report (https://math.mit.edu/~drew/alpoge-anon-claude/, last
updated 2026-12-14 16:28 UTC) lists all 41 of Levent Alpöge's `statements_only` statements as proved in the
Alpöge–Anonymous–Claude projects. The proofs are on Lean v4.34.1 and Mathlib `d13f23b7`, and the report rechecks them with
several independent kernels and comparators. The record of what was checked, with the hashes, is
`intake/raw/plans_2026-12-14/alpoge_verified/RECORD.md`. The statements checked there are the ones ported in
`Vendor/Whole/Dec13/AlpogeStatements`: the same `statements_only.tar.gz`, whose sha256 begins `8320c39d8c43ba74`.

Those proofs are NOT in this tree, which is on Lean v4.33.1 and Mathlib `0df444a`. Here they are one hypothesis,
`Verified`, holding the statements the tree uses. Every theorem below takes `Verified` and says what it closes. A
theorem here is "closed" in the sense that its only hypothesis is externally verified; the kernel of this tree has
not checked those proofs.

What `Verified` closes:
* `abc_explicit`: abc over `ℚ` with Alpöge's explicit constant `tower 3 (12n + 90)` at `ε = 1/(n+1)`, and through the
  bridge all three Formal Conjectures abc statements (`RH.AbcFormalConjectures.fc_all_of_port`).
* `abc_effective`: `c ≤ 2 e^B rad(abc)^B`, `B = 2^(96^76 · 2^14)` (`RH.AbcSubspace.abc_effective_mul`), now with no
  open hypothesis.
* `cm_form_all`, `totallyReal_form`, `cm_form`: the totally real / CM form of ERH, which also puts every zero with
  `re s ≥ 1`, `s ≠ 1` on the line, for every number field. OpenAI's theorem covers only the strip (`RH.ERHBridge.fc_all`).
* `szpiro_overRationals`: Szpiro over `ℚ` with Alpöge's explicit constant (his `OverRationals`).
* `effective_roth`, `effective_ridout`: Roth and Ridout with explicit thresholds.

What it does not close: nothing among Alpöge's 41 statements builds a Galois representation from Hecke data or transfers
forms between groups. GlobalHolonomy for the genus's matter (`QuadraticDescent`, `UnitaryTransfer`, the 5040 twist),
the Frey curve's ℓ-adic representation, modularity and Mazur–Ribet stay open.
-/

set_option autoImplicit false

namespace RH.AlpogeVerified

/-- **The statements of Alpöge that the tree uses, as one hypothesis.** Each is listed as proved in Sutherland's report
(`RECORD.md`): EffectiveSubspace and EffectiveRoth and AbcInequalityRationals in project 11, EffectiveRidout in project
03, ExtendedRiemannHypothesis in project `zeros`, SzpiroConjecture as `OverField ∧ ConstantComputable` (project 05)
and `OverRationals` (project 10). -/
structure Verified : Prop where
  subspace : Alpoge.EffectiveSubspace.Statement
  roth : Alpoge.EffectiveRoth.Statement
  ridout : Alpoge.EffectiveRidout.Statement
  abcRat : Alpoge.AbcInequalityRationals.Statement
  erh : Alpoge.ExtendedRiemannHypothesis.Statement
  szpiro : Alpoge.SzpiroConjecture.Statement

variable (h : Verified)
include h

/-- **abc over `ℚ` with Alpöge's explicit constant**, and the three Formal Conjectures abc statements through the
bridge. -/
theorem abc_explicit :
    Alpoge.AbcInequalityRationals.Statement ∧
      (RH.AbcFormalConjectures.FC.ABC.lt_constant_mul_statement ∧ RH.AbcFormalConjectures.FC.ABC.abc_statement ∧
        RH.AbcFormalConjectures.FC.ABC.quality_statement) :=
  ⟨h.abcRat, RH.AbcFormalConjectures.fc_all_of_port h.abcRat⟩

/-- **Effective abc with every constant explicit**: `c ≤ 2 e^B rad(abc)^B`, `B = singleBound 2 3 1 0`. -/
theorem abc_effective :
    ∀ a b c : ℕ, 0 < a → 0 < b → a.Coprime b → a + b = c →
      (c : ℝ) ≤ 2 * Real.exp (Alpoge.EffectiveSubspace.Arithmetic.Roth.Subspace.singleBound 2 3 1 0) *
        (OAI.NumberTheory.ABC.radical (a * b * c) : ℝ) ^
          Alpoge.EffectiveSubspace.Arithmetic.Roth.Subspace.singleBound 2 3 1 0 :=
  RH.AbcSubspace.abc_effective_mul h.subspace

omit h in
/-- **The totally real / CM form of ERH for one field**: a continuation of `ζ_K` holomorphic on `ℂ ∖ {1}` whose every
zero `s ≠ 1` with `re s > 0` is on the line, including `re s ≥ 1`. From Alpöge's statement: `Z / (s − 1)`. -/
theorem cm_form_of_statement (hE : Alpoge.ExtendedRiemannHypothesis.Statement) (K : Type) [Field K] [NumberField K] :
    RH.ERHBridge.CM.DedekindZetaZerosOnLine K := by
  obtain ⟨Z₀, hZ₀, hZ₀eq, hzero⟩ := hE K
  refine ⟨fun s : ℂ ↦ Z₀ s / (s - 1), ?_, ?_, ?_⟩
  · intro t ht
    have ht' : t - 1 ≠ 0 := sub_ne_zero.mpr ht
    exact ((hZ₀ t).div ((differentiableAt_id).sub_const 1) ht').differentiableWithinAt
  · intro t ht
    have ht' : t - 1 ≠ 0 := by
      intro h0
      rw [sub_eq_zero.mp h0] at ht
      simp at ht
    simp only [hZ₀eq t ht]
    field_simp
  · intro s hs0 hs1 hfs
    have hs' : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
    exact hzero s hs0 (by simpa [hs'] using hfs)

/-- **The CM form of ERH for every number field.** -/
theorem cm_form_all : ∀ (K : Type) [Field K] [NumberField K], RH.ERHBridge.CM.DedekindZetaZerosOnLine K :=
  fun K _ _ => cm_form_of_statement h.erh K

/-- **ERH for every totally real field, in the totally real / CM proof's form.** -/
theorem totallyReal_form : RH.ERHBridge.CM.TotallyRealDedekindZetaZerosOnLine :=
  fun F _ _ _ => cm_form_all h F

/-- **ERH for every CM field, in the totally real / CM proof's form.** -/
theorem cm_form : RH.ERHBridge.CM.CMDedekindZetaZerosOnLine :=
  fun E _ _ _ => cm_form_all h E

/-- The bridge's own copy of Alpöge's ERH statement holds. -/
theorem erh_bridge_copy : RH.ERHBridge.ExtendedRiemannHypothesis.Statement :=
  RH.ERHBridge.statement_iff_port.2 h.erh

/-- **Szpiro over `ℚ` with Alpöge's explicit constant** (his `OverRationals`). -/
theorem szpiro_overRationals : Alpoge.SzpiroConjecture.OverRationals :=
  h.szpiro.2.2

/-- **Roth with an explicit threshold.** -/
theorem effective_roth : Alpoge.EffectiveRoth.Statement := h.roth

/-- **Ridout with an explicit threshold.** -/
theorem effective_ridout : Alpoge.EffectiveRidout.Statement := h.ridout

/-- **What `Verified` closes, together.** -/
theorem closes :
    Alpoge.AbcInequalityRationals.Statement ∧
      (∀ (K : Type) [Field K] [NumberField K], RH.ERHBridge.CM.DedekindZetaZerosOnLine K) ∧
      Alpoge.SzpiroConjecture.OverRationals ∧ Alpoge.EffectiveSubspace.Statement ∧
      Alpoge.EffectiveRoth.Statement ∧ Alpoge.EffectiveRidout.Statement :=
  ⟨h.abcRat, cm_form_all h, szpiro_overRationals h, h.subspace, h.roth, h.ridout⟩

end RH.AlpogeVerified
