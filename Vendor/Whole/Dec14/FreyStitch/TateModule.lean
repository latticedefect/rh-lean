import Vendor.Whole.Dec14.FreyStitch.LevelTwo
import Definitions.Def_FLTPrelim_GaloisRep
import Vendor.FLT.Theorems.Thm_WeierstrassCurve_card_torsion_of_isAlgClosed

/-!
# The `ℓ`-adic Tate module of an elliptic curve

`tateModule W ℓ` is the group of sequences `(Pₙ)` of points over `K` with `ℓⁿ Pₙ = 0` and `ℓ Pₙ₊₁ = Pₙ`, the inverse
limit of the `E[ℓⁿ]` under `[ℓ]`. The Galois group `K ≃ₐ[F] K` acts on it pointwise (`instDistribMulActionTate`,
through the FLT tree's action on points).

* `tateProj n : T_ℓ → E[ℓⁿ]` is Galois-equivariant (`tateProj_smul`), with kernel `ℓⁿ T_ℓ` (`tateProj_eq_zero_iff`).
* `T_ℓ` has no `ℓ`-torsion (`tate_eq_zero_of_nsmul_eq_zero`).
* Over an algebraically closed `K` with `ℓ ≠ 0`, for an elliptic `W`:
  - `#E[ℓⁿ] = ℓ^{2n}` (`card_tateLevel`, from the FLT tree's `card_torsion_of_isAlgClosed`);
  - `[ℓ]` maps level `n + 1` onto level `n` (`tateMul_surjective`, by counting);
  - every point of `E[ℓⁿ]` lifts to `T_ℓ` (`tateProj_surjective`).

  So `T_ℓ / ℓⁿ T_ℓ ≅ E[ℓⁿ]`, of order `ℓ^{2n}`, at every level.
* For the FLT tree's Frey curve over `ℚ̄` this holds at every `ℓ` (`frey_tate`). The Galois action on `T_ℓ` reduces to
  the FLT tree's `galoisRep` on `E[ℓⁿ]`.
-/

set_option autoImplicit false

open WeierstrassCurve
open scoped WeierstrassCurve.Affine

namespace RH.FreyStitch

section Tate

variable {F K : Type*} [Field F] [Field K] [Algebra F K] [DecidableEq K]

/-- **The `ℓ`-adic Tate module** of `W` over `K`: sequences `(Pₙ)` of points with `ℓⁿ Pₙ = 0` and `ℓ Pₙ₊₁ = Pₙ`. -/
def tateModule (W : WeierstrassCurve F) (ℓ : ℕ) : AddSubgroup (ℕ → (W⁄K).Point) where
  carrier := {x | ∀ n, (ℓ ^ n : ℕ) • x n = 0 ∧ ℓ • x (n + 1) = x n}
  zero_mem' := by simp
  add_mem' {x y} hx hy n := by
    refine ⟨?_, ?_⟩
    · simp [smul_add, (hx n).1, (hy n).1]
    · simp [smul_add, (hx n).2, (hy n).2]
  neg_mem' {x} hx n := by
    refine ⟨?_, ?_⟩
    · simp [smul_neg, (hx n).1]
    · simp [smul_neg, (hx n).2]

/-- Membership in the Tate module. -/
theorem mem_tateModule {W : WeierstrassCurve F} {ℓ : ℕ} {x : ℕ → (W⁄K).Point} :
    x ∈ tateModule (K := K) W ℓ ↔ ∀ n, (ℓ ^ n : ℕ) • x n = 0 ∧ ℓ • x (n + 1) = x n := Iff.rfl

variable {W : WeierstrassCurve F} {ℓ : ℕ}

/-- The Galois action commutes with `ℕ`-multiples. -/
theorem smul_nsmul_point (σ : K ≃ₐ[F] K) (m : ℕ) (P : (W⁄K).Point) : σ • (m • P) = m • (σ • P) := by
  have := map_nsmul (DistribSMul.toAddMonoidHom (W⁄K).Point σ) m P
  simpa using this

/-- The Galois action on the Tate module, pointwise. -/
noncomputable instance instSMulTate : SMul (K ≃ₐ[F] K) (tateModule (K := K) W ℓ) where
  smul σ x := ⟨fun n => σ • x.1 n, fun n => by
    refine ⟨?_, ?_⟩
    · rw [← smul_nsmul_point, (x.2 n).1, smul_zero]
    · rw [← smul_nsmul_point, (x.2 n).2]⟩

/-- The Galois action on the Tate module is pointwise. -/
@[simp] theorem tate_smul_apply (σ : K ≃ₐ[F] K) (x : tateModule (K := K) W ℓ) (n : ℕ) :
    (σ • x).1 n = σ • x.1 n := rfl

/-- The Galois group acts on the Tate module by additive maps. -/
noncomputable instance instDistribMulActionTate : DistribMulAction (K ≃ₐ[F] K) (tateModule (K := K) W ℓ) where
  one_smul x := Subtype.ext (funext fun n => by simp)
  mul_smul σ τ x := Subtype.ext (funext fun n => by simp [mul_smul])
  smul_zero σ := Subtype.ext (funext fun n => by simp)
  smul_add σ x y := Subtype.ext (funext fun n => by simp [smul_add])

/-- The projection of the Tate module to its `n`-th level `E[ℓⁿ]`. -/
def tateProj (n : ℕ) : tateModule (K := K) W ℓ →+ Submodule.torsionBy ℤ (W⁄K).Point ((ℓ ^ n : ℕ) : ℤ) where
  toFun x := ⟨x.1 n, by rw [Submodule.mem_torsionBy_iff, natCast_zsmul]; exact (x.2 n).1⟩
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The `n`-th projection reads off the `n`-th point. -/
@[simp] theorem tateProj_apply (n : ℕ) (x : tateModule (K := K) W ℓ) : (tateProj n x : (W⁄K).Point) = x.1 n := rfl

/-- The level projections are Galois-equivariant. -/
theorem tateProj_smul (n : ℕ) (σ : K ≃ₐ[F] K) (x : tateModule (K := K) W ℓ) :
    ((tateProj n (σ • x) : (W⁄K).Point)) = σ • (tateProj n x : (W⁄K).Point) := rfl

/-- The Tate module has no `ℓ`-torsion. -/
theorem tate_eq_zero_of_nsmul_eq_zero {x : tateModule (K := K) W ℓ} (h : ℓ • x = 0) : x = 0 := by
  apply Subtype.ext; funext n
  have h1 := congrArg (fun y : tateModule (K := K) W ℓ => y.1 (n + 1)) h
  simp only [AddSubgroup.coe_nsmul, Pi.smul_apply, AddSubgroup.coe_zero, Pi.zero_apply] at h1
  rw [← (x.2 n).2, h1]; rfl

/-- **The kernel of the `n`-th projection is `ℓⁿ T_ℓ`.** -/
theorem tateProj_eq_zero_iff (n : ℕ) (x : tateModule (K := K) W ℓ) :
    tateProj n x = 0 ↔ ∃ y : tateModule (K := K) W ℓ, x = (ℓ ^ n) • y := by
  constructor
  · intro hx
    have hx0 : x.1 n = 0 := congrArg Subtype.val hx
    have hshift : ∀ m, ℓ ^ m • x.1 (m + n) = x.1 n := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [pow_succ, mul_smul, show m + 1 + n = (m + n) + 1 by omega, (x.2 (m + n)).2, ih]
    refine ⟨⟨fun m => x.1 (m + n), fun m => ⟨by show ℓ ^ m • x.1 (m + n) = 0; rw [hshift, hx0], by
      show ℓ • x.1 (m + 1 + n) = x.1 (m + n)
      rw [show m + 1 + n = (m + n) + 1 by omega, (x.2 (m + n)).2]⟩⟩, ?_⟩
    apply Subtype.ext; funext m
    simp only [AddSubgroup.coe_nsmul, Pi.smul_apply]
    have : ∀ j, ℓ ^ j • x.1 (m + j) = x.1 m := by
      intro j
      induction j with
      | zero => simp
      | succ j ih =>
        rw [pow_succ, mul_smul, show m + (j + 1) = (m + j) + 1 by omega, (x.2 (m + j)).2, ih]
    rw [show m + n = m + n from rfl, this]
  · rintro ⟨y, rfl⟩
    apply Subtype.ext
    simp only [tateProj_apply, AddSubgroup.coe_nsmul, Pi.smul_apply]
    exact (y.2 n).1

section AlgClosed

variable [IsAlgClosed K]

/-- **`#E[ℓⁿ](K) = ℓ^{2n}`** for `K` algebraically closed, `ℓ ≠ 0` in `K` (the FLT tree's
`card_torsion_of_isAlgClosed`). -/
theorem card_tateLevel (W : WeierstrassCurve F) [W.IsElliptic] (hℓ : (ℓ : K) ≠ 0) (n : ℕ) :
    Nat.card (Submodule.torsionBy ℤ (W⁄K).Point ((ℓ ^ n : ℕ) : ℤ)) = ℓ ^ (2 * n) := by
  have h := WeierstrassCurve.card_torsion_of_isAlgClosed (K := K) W (n := ℓ ^ n)
    (by push_cast; exact pow_ne_zero _ hℓ)
  rw [h, ← pow_mul, mul_comm]

/-- Multiplication by `ℓ`, from level `n + 1` to level `n`. -/
def tateMul (n : ℕ) : Submodule.torsionBy ℤ (W⁄K).Point ((ℓ ^ (n + 1) : ℕ) : ℤ) →+
    Submodule.torsionBy ℤ (W⁄K).Point ((ℓ ^ n : ℕ) : ℤ) where
  toFun P := ⟨ℓ • P.1, by
    have := P.2
    rw [Submodule.mem_torsionBy_iff, natCast_zsmul] at this ⊢
    rw [← mul_smul, ← pow_succ]; exact this⟩
  map_zero' := by ext; simp
  map_add' P Q := by ext; simp [smul_add]

/-- **`[ℓ]` maps level `n + 1` onto level `n`**: its kernel is `E[ℓ]`, of order `ℓ²`, so its image has `ℓ^{2n}`
points. -/
theorem tateMul_surjective (W : WeierstrassCurve F) [W.IsElliptic] (hℓ : (ℓ : K) ≠ 0) (n : ℕ) :
    Function.Surjective (tateMul (K := K) (W := W) (ℓ := ℓ) n) := by
  have hC := card_tateLevel (K := K) W hℓ n
  have hD := card_tateLevel (K := K) W hℓ (n + 1)
  have h1 := card_tateLevel (K := K) W hℓ 1
  have hℓ0 : ℓ ≠ 0 := fun h => hℓ (by simp [h])
  have hfinD : Finite (Submodule.torsionBy ℤ (W⁄K).Point ((ℓ ^ (n + 1) : ℕ) : ℤ)) :=
    Nat.finite_of_card_ne_zero (by rw [hD]; exact pow_ne_zero _ hℓ0)
  have hfinC : Finite (Submodule.torsionBy ℤ (W⁄K).Point ((ℓ ^ n : ℕ) : ℤ)) :=
    Nat.finite_of_card_ne_zero (by rw [hC]; exact pow_ne_zero _ hℓ0)
  set f := tateMul (K := K) (W := W) (ℓ := ℓ) n
  -- the kernel is `E[ℓ]`
  have hker : Nat.card f.ker = ℓ ^ 2 := by
    rw [← h1, pow_one]
    refine Nat.card_congr
      { toFun := fun P => ⟨P.1.1, by
          have := congrArg Subtype.val P.2
          rw [Submodule.mem_torsionBy_iff, natCast_zsmul]; exact this⟩
        invFun := fun Q => ⟨⟨Q.1, by
          have := Q.2
          rw [Submodule.mem_torsionBy_iff, natCast_zsmul] at this ⊢
          rw [pow_succ, mul_smul, this, smul_zero]⟩, by
          apply Subtype.ext
          have := Q.2
          rw [Submodule.mem_torsionBy_iff, natCast_zsmul] at this
          exact this⟩
        left_inv := fun P => rfl
        right_inv := fun Q => rfl }
  have hcard := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup f.ker
  rw [Nat.card_congr (QuotientAddGroup.quotientKerEquivRange f).toEquiv, hker, hD] at hcard
  have hrange : Nat.card f.range = ℓ ^ (2 * n) := by
    have h2 : ℓ ^ (2 * (n + 1)) = ℓ ^ (2 * n) * ℓ ^ 2 := by rw [← pow_add]; ring_nf
    rw [h2] at hcard
    exact Nat.eq_of_mul_eq_mul_right (pow_pos (Nat.pos_of_ne_zero hℓ0) 2) hcard.symm
  have htop : f.range = ⊤ := AddSubgroup.eq_top_of_card_eq _ (by rw [hrange, hC])
  intro Q
  have : Q ∈ f.range := by rw [htop]; trivial
  exact this

/-- Lifts of a point of `E[ℓⁿ]` up the levels, by `tateMul_surjective`. -/
noncomputable def tateLift (W : WeierstrassCurve F) [W.IsElliptic] (hℓ : (ℓ : K) ≠ 0) (n : ℕ)
    (P : Submodule.torsionBy ℤ (W⁄K).Point ((ℓ ^ n : ℕ) : ℤ)) :
    (k : ℕ) → Submodule.torsionBy ℤ (W⁄K).Point ((ℓ ^ (n + k) : ℕ) : ℤ)
  | 0 => P
  | k + 1 => Classical.choose (tateMul_surjective (K := K) W hℓ (n + k) (tateLift W hℓ n P k))

/-- **Every point of `E[ℓⁿ]` lifts to the Tate module**: the `n`-th projection is onto. -/
theorem tateProj_surjective (W : WeierstrassCurve F) [W.IsElliptic] (hℓ : (ℓ : K) ≠ 0) (n : ℕ) :
    Function.Surjective (tateProj (K := K) (W := W) (ℓ := ℓ) n) := by
  intro P
  let y : ℕ → (W⁄K).Point := fun k => (tateLift W hℓ n P k).1
  have hlift : ∀ k, ℓ • y (k + 1) = y k := fun k =>
    congrArg Subtype.val (Classical.choose_spec (tateMul_surjective (K := K) W hℓ (n + k) (tateLift W hℓ n P k)))
  have htor : ∀ k, (ℓ ^ (n + k) : ℕ) • y k = 0 := fun k => by
    have := (tateLift W hℓ n P k).2
    rw [Submodule.mem_torsionBy_iff, natCast_zsmul] at this; exact this
  have hy0 : y 0 = P.1 := rfl
  have hP : (ℓ ^ n : ℕ) • P.1 = 0 := by
    have := P.2; rw [Submodule.mem_torsionBy_iff, natCast_zsmul] at this; exact this
  let x : ℕ → (W⁄K).Point := fun m => if m ≤ n then ℓ ^ (n - m) • P.1 else y (m - n)
  have hx : x ∈ tateModule (K := K) W ℓ := by
    intro m
    refine ⟨?_, ?_⟩
    · by_cases hm : m ≤ n
      · simp only [x, if_pos hm]
        rw [← mul_smul, ← pow_add, show m + (n - m) = n by omega]; exact hP
      · simp only [x, if_neg hm]
        have := htor (m - n); rwa [show n + (m - n) = m by omega] at this
    · by_cases hm : m + 1 ≤ n
      · simp only [x, if_pos hm, if_pos (show m ≤ n by omega)]
        rw [← mul_smul, ← pow_succ', show n - (m + 1) + 1 = n - m by omega]
      · by_cases hmn : m = n
        · subst hmn
          simp only [x, if_neg hm, le_refl, if_true, Nat.sub_self, pow_zero, one_smul]
          rw [show m + 1 - m = 0 + 1 by omega, hlift 0, hy0]
        · simp only [x, if_neg hm, if_neg (show ¬ m ≤ n by omega)]
          rw [show m + 1 - n = (m - n) + 1 by omega, hlift]
  refine ⟨⟨x, hx⟩, ?_⟩
  apply Subtype.ext
  show x n = P.1
  simp [x]

end AlgClosed

end Tate


/-- **The Frey curve's Tate module.** Over `ℚ̄`, for `ℓ ≠ 0`, each level `E[ℓⁿ]` of the FLT tree's Frey curve has
`ℓ^{2n}` points, and the Tate module maps onto it. -/
theorem frey_tate (P : FreyPackage) {ℓ : ℕ} (hℓ : ℓ ≠ 0) (n : ℕ) :
    Nat.card (Submodule.torsionBy ℤ (P.freyCurve⁄(AlgebraicClosure ℚ)).Point ((ℓ ^ n : ℕ) : ℤ)) = ℓ ^ (2 * n) ∧
      Function.Surjective (tateProj (K := AlgebraicClosure ℚ) (W := P.freyCurve) (ℓ := ℓ) n) := by
  have : P.freyCurve.IsElliptic :=
    (WeierstrassCurve.isElliptic_iff _).mpr (isUnit_iff_ne_zero.mpr (freyCurve_Δ_ne_zero P))
  have hℓK : (ℓ : AlgebraicClosure ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hℓ
  exact ⟨card_tateLevel P.freyCurve hℓK n, tateProj_surjective P.freyCurve hℓK n⟩

end RH.FreyStitch
