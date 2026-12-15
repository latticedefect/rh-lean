import Vendor.Whole.Dec14.FreyStitch.TateModule
import Vendor.FLT.Definitions.Def_EllipticCurve_FrobeniusTrace
import Vendor.FLT.Theorems.Thm_WeierstrassCurve_finite_torsionBy_of_natCast_ne_zero

/-!
# Toward the trace of Frobenius: the mod-2 formula and the value at 1

The trace formula `tr ρ_ℓ(Frob_p) = a_p = p + 1 − #E(𝔽_p)` (with `det = p`) needs isogeny-degree theory in
characteristic `p`: `1 − φ` onto `E(𝔽̄_p)` with kernel `E(𝔽_p)`, the separable degree as the size of the kernel, and
duals adding. Neither Mathlib nor the tree has these. This file proves the two pieces reachable without them.

* **Mod `2`, for the Frey curve** (`freyAB_trace_mod_two`). All of `E_{A,B}[2](ℚ̄)` is rational: `0`, `(0, 0)`,
  `(A, 0)`, `(−B, 0)` (`galois_trivial_two`, with the FLT tree's count `#E[2] = 4`). So every `σ ∈ Gal(ℚ̄/ℚ)`, a
  Frobenius at `p` included, acts trivially, with trace `2 ≡ 0` and determinant `1`. And `a_p = p + 1 − #E(𝔽_p)` is even,
  since `(0, 0)` has order `2` mod `p`. So `tr ≡ a_p` and `det ≡ p` (mod 2) at every odd good `p`.
* **At `x = 1`, mod `ℓ`, for any curve over `𝔽_p`.**
  - The `p`-power Frobenius of an algebraic `k ⊇ 𝔽_p` fixes exactly the `𝔽_p`-points, since the roots of `X^p − X`
    are `𝔽_p` (`exists_algebraMap_eq_of_pow_eq`).
  - So it fixes a nonzero `ℓ`-torsion point iff `ℓ ∣ #E(𝔽_p)` (`exists_fixed_torsion_iff`, Cauchy and Lagrange).
  - So `det(1 − ρ̄_ℓ(Frob)) = 0` in `𝔽_ℓ` iff `ℓ ∣ 1 − a_p + p`, the value at `1` of `x² − a_p x + p`
    (`det_one_sub_frobenius_eq_zero_iff_charpoly`; for the Frey curve, `freyAB_det_one_sub_frobenius`).
-/

set_option autoImplicit false

open WeierstrassCurve Polynomial
open scoped WeierstrassCurve.Affine

namespace RH.FreyStitch

section ModTwoFrey

local notation "Qbar" => AlgebraicClosure ℚ

variable (A B : ℚ)

/-- `E_{A,B}` over `ℚ` is elliptic when `A, B, A + B ≠ 0`. -/
theorem freyAB_isElliptic_of (hA : A ≠ 0) (hB : B ≠ 0) (hAB : A + B ≠ 0) : (freyAB A B).IsElliptic :=
  (isElliptic_iff _).mpr (isUnit_iff_ne_zero.mpr (by rw [freyAB_Δ]; positivity))

/-- `(x, 0)` lies on `E_{A,B}` over `ℚ̄` for `x` a root of `x(x − A)(x + B)`. -/
theorem twoTorsion_equation (x : ℚ) (hx : x * (x - A) * (x + B) = 0) :
    ((freyAB A B)⁄Qbar).Equation (x : Qbar) 0 := by
  rw [WeierstrassCurve.Affine.equation_iff]
  have : ((x * (x - A) * (x + B) : ℚ) : Qbar) = 0 := by rw [hx]; simp
  push_cast at this
  simp [freyAB, WeierstrassCurve.baseChange]
  linear_combination -this

section Points

variable {A B}

/-- A point `(x, 0)` of order dividing `2` on `E_{A,B}` over `ℚ̄`. -/
noncomputable def twoTorsionPt [(freyAB A B).IsElliptic] (x : ℚ) (hx : x * (x - A) * (x + B) = 0) :
    ((freyAB A B)⁄Qbar).Point :=
  .some (x : Qbar) 0 (WeierstrassCurve.Affine.equation_iff_nonsingular.mp (twoTorsion_equation A B x hx))

/-- `2 (x, 0) = 0`. -/
theorem two_nsmul_twoTorsionPt [(freyAB A B).IsElliptic] (x : ℚ) (hx : x * (x - A) * (x + B) = 0) :
    2 • twoTorsionPt x hx = 0 := by
  have hneg : -twoTorsionPt x hx = twoTorsionPt x hx := by
    rw [twoTorsionPt, WeierstrassCurve.Affine.Point.neg_some]
    congr 1
    simp [WeierstrassCurve.Affine.negY, freyAB, WeierstrassCurve.baseChange]
  rw [two_nsmul]
  nth_rewrite 1 [← hneg]
  exact neg_add_cancel _

/-- The rational points `(x, 0)` are fixed by `Gal(ℚ̄/ℚ)`. -/
theorem smul_twoTorsionPt [(freyAB A B).IsElliptic] (σ : Qbar ≃ₐ[ℚ] Qbar) (x : ℚ)
    (hx : x * (x - A) * (x + B) = 0) : σ • twoTorsionPt x hx = twoTorsionPt x hx := by
  rw [twoTorsionPt, WeierstrassCurve.Affine.Point.algEquiv_smul_def, WeierstrassCurve.Affine.Point.map_some]
  congr 1 <;> simp

end Points

section Trivial

variable {A B} [(freyAB A B).IsElliptic]

omit [(freyAB A B).IsElliptic] in
/-- A point killed by `2` lies in `E[2]`. -/
theorem mem_two_torsion {P : ((freyAB A B)⁄Qbar).Point} (h : 2 • P = 0) :
    P ∈ Submodule.torsionBy ℤ ((freyAB A B)⁄Qbar).Point ((2 : ℕ) : ℤ) := by
  rw [Submodule.mem_torsionBy_iff, natCast_zsmul]; exact h

/-- `E_{A,B}[2](ℚ̄)` is the zero point and the three points `(0, 0)`, `(A, 0)`, `(−B, 0)`. -/
noncomputable def twoTorsionList :
    Fin 4 → Submodule.torsionBy ℤ ((freyAB A B)⁄Qbar).Point ((2 : ℕ) : ℤ) :=
  ![⟨0, Submodule.zero_mem _⟩,
    ⟨twoTorsionPt 0 (by ring), mem_two_torsion (two_nsmul_twoTorsionPt _ _)⟩,
    ⟨twoTorsionPt A (by ring), mem_two_torsion (two_nsmul_twoTorsionPt _ _)⟩,
    ⟨twoTorsionPt (-B) (by ring), mem_two_torsion (two_nsmul_twoTorsionPt _ _)⟩]

/-- The four points of `E_{A,B}[2]` are distinct. -/
theorem twoTorsionList_injective (hA : A ≠ 0) (hB : B ≠ 0) (hAB : A + B ≠ 0) :
    Function.Injective (twoTorsionList (A := A) (B := B)) := by
  have hA' : (A : Qbar) ≠ 0 := by exact_mod_cast hA
  have hB' : (B : Qbar) ≠ 0 := by exact_mod_cast hB
  have hAB' : (A : Qbar) ≠ -(B : Qbar) := by
    intro h; apply hAB; have : ((A + B : ℚ) : Qbar) = 0 := by push_cast; rw [h]; ring
    exact_mod_cast this
  intro i j h
  rw [Subtype.ext_iff] at h
  fin_cases i <;> fin_cases j <;>
    simp_all [twoTorsionList, twoTorsionPt, eq_comm]

/-- **The Galois group acts trivially on `E_{A,B}[2](ℚ̄)`**: all its points are rational. -/
theorem galois_trivial_two (hA : A ≠ 0) (hB : B ≠ 0) (hAB : A + B ≠ 0) (σ : Qbar ≃ₐ[ℚ] Qbar)
    (P : Submodule.torsionBy ℤ ((freyAB A B)⁄Qbar).Point ((2 : ℕ) : ℤ)) : σ • P.1 = P.1 := by
  have hcard : Nat.card (Submodule.torsionBy ℤ ((freyAB A B)⁄Qbar).Point ((2 : ℕ) : ℤ)) = 4 := by
    have := WeierstrassCurve.card_torsion_of_isAlgClosed (K := Qbar) (freyAB A B) (n := 2) (by norm_num)
    rw [this]; norm_num
  have hfin : Finite (Submodule.torsionBy ℤ ((freyAB A B)⁄Qbar).Point ((2 : ℕ) : ℤ)) :=
    Nat.finite_of_card_ne_zero (by rw [hcard]; norm_num)
  obtain ⟨i, rfl⟩ := ((twoTorsionList_injective hA hB hAB).bijective_of_nat_card_le
    (by rw [hcard, Nat.card_eq_fintype_card, Fintype.card_fin])).2 P
  fin_cases i <;> first | rfl | simp [twoTorsionList, smul_twoTorsionPt]

end Trivial

section ModTwo

open WeierstrassCurve.Affine.Point

/-- The Galois representation on `E_{A,B}[2]` is trivial. -/
theorem galoisRep_two_eq_one {A B : ℚ} (hA : A ≠ 0) (hB : B ≠ 0) (hAB : A + B ≠ 0) (σ : Qbar ≃ₐ[ℚ] Qbar) :
    haveI := freyAB_isElliptic_of A B hA hB hAB
    galoisRepModuleEnd ℚ (freyAB A B) 2 σ = 1 := by
  have := freyAB_isElliptic_of A B hA hB hAB
  apply LinearMap.ext
  intro P
  apply Subtype.ext
  exact galois_trivial_two hA hB hAB σ P

/-- On the Frey curve mod `p` (odd, good), the point `(0, 0)` has order `2`, so `#E(𝔽_p)` is even. -/
theorem two_dvd_card_freyAB {p : ℕ} [Fact p.Prime] (A B : ℤ) (hΔ : (freyAB (A : ZMod p) (B : ZMod p)).Δ ≠ 0) :
    2 ∣ Nat.card (freyAB (A : ZMod p) (B : ZMod p)).toAffine.Point := by
  have : (freyAB (A : ZMod p) (B : ZMod p)).IsElliptic := (isElliptic_iff _).mpr (isUnit_iff_ne_zero.mpr hΔ)
  let P : (freyAB (A : ZMod p) (B : ZMod p)).toAffine.Point :=
    .some 0 0 (WeierstrassCurve.Affine.equation_iff_nonsingular.mp (by
      rw [WeierstrassCurve.Affine.equation_iff]; simp [freyAB]))
  have hneg : -P = P := by
    simp only [P]
    rw [WeierstrassCurve.Affine.Point.neg_some]
    congr 1
    simp [WeierstrassCurve.Affine.negY, freyAB]
  have h2 : 2 • P = 0 := by
    rw [two_nsmul]; nth_rewrite 1 [← hneg]; exact neg_add_cancel _
  have hP : P ≠ 0 := by simp [P]
  have hord : addOrderOf P = 2 := by
    rcases (Nat.dvd_prime Nat.prime_two).mp (addOrderOf_dvd_of_nsmul_eq_zero h2) with h1 | h2'
    · exact absurd (AddMonoid.addOrderOf_eq_one_iff.mp h1) hP
    · exact h2'
  rw [← hord]; exact addOrderOf_dvd_natCard P

/-- **The trace formula mod `2` for the Frey curve.** For integers `A, B` with `A, B, A + B ≠ 0`, every `σ` in
`Gal(ℚ̄/ℚ)`, in particular a Frobenius at an odd prime `p` of good reduction, acts on `E_{A,B}[2]` with trace equal to
the FLT tree's `a_p` and determinant equal to `p`, both mod `2`. All of `E[2]` is rational, so `σ` acts trivially, and
`a_p = p + 1 − #E(𝔽_p)` is even because `(0, 0)` has order `2` mod `p`. -/
theorem freyAB_trace_mod_two {A B : ℤ} (hA : A ≠ 0) (hB : B ≠ 0) (hAB : A + B ≠ 0) (σ : Qbar ≃ₐ[ℚ] Qbar)
    {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) (hΔ : (freyAB (A : ZMod p) (B : ZMod p)).Δ ≠ 0) :
    galoisTrace ℚ (freyAB (A : ℚ) (B : ℚ)) 2 σ = ((freyAB A B).apOfModel p : ZMod 2) ∧
      LinearMap.det (galoisRepModuleEnd ℚ (freyAB (A : ℚ) (B : ℚ)) 2 σ) = (p : ZMod 2) := by
  have hA' : (A : ℚ) ≠ 0 := by exact_mod_cast hA
  have hB' : (B : ℚ) ≠ 0 := by exact_mod_cast hB
  have hAB' : (A : ℚ) + B ≠ 0 := by exact_mod_cast hAB
  have := freyAB_isElliptic_of (A : ℚ) B hA' hB' hAB'
  have hone := galoisRep_two_eq_one hA' hB' hAB' σ
  have hpodd : Odd p := (Fact.out : p.Prime).odd_of_ne_two hp
  have hp2 : (p : ZMod 2) = 1 := (ZMod.natCast_eq_one_iff_odd).mpr hpodd
  -- the `E[2]` module: 4 points, dimension 2
  have hcard : Nat.card (Submodule.torsionBy ℤ ((freyAB (A : ℚ) B)⁄Qbar).Point ((2 : ℕ) : ℤ)) = 4 := by
    have := WeierstrassCurve.card_torsion_of_isAlgClosed (K := Qbar) (freyAB (A : ℚ) B) (n := 2) (by norm_num)
    rw [this]; norm_num
  have hfin : Finite (Submodule.torsionBy ℤ ((freyAB (A : ℚ) B)⁄Qbar).Point ((2 : ℕ) : ℤ)) :=
    Nat.finite_of_card_ne_zero (by rw [hcard]; norm_num)
  have : Module.Finite (ZMod 2) (Submodule.torsionBy ℤ ((freyAB (A : ℚ) B)⁄Qbar).Point ((2 : ℕ) : ℤ)) :=
    Module.Finite.of_finite
  have hrank : Module.finrank (ZMod 2) (Submodule.torsionBy ℤ ((freyAB (A : ℚ) B)⁄Qbar).Point ((2 : ℕ) : ℤ)) = 2 := by
    have h := Module.natCard_eq_pow_finrank (K := ZMod 2)
      (V := Submodule.torsionBy ℤ ((freyAB (A : ℚ) B)⁄Qbar).Point ((2 : ℕ) : ℤ))
    rw [hcard, Nat.card_zmod] at h
    exact (Nat.pow_right_injective le_rfl (by simpa using h.symm))
  refine ⟨?_, ?_⟩
  · rw [galoisTrace_def, hone, LinearMap.trace_one, hrank, apOfModel_freyAB]
    have h2 := two_dvd_card_freyAB (p := p) A B hΔ
    obtain ⟨k, hk⟩ := h2
    rw [hk]
    push_cast
    rw [hp2]
    simp only [show (2 : ZMod 2) = 0 from rfl, zero_mul, sub_zero]
    decide
  · rw [hone, map_one, hp2]

end ModTwo


end ModTwoFrey

/-- In any field over `𝔽_p`, the roots of `X^p − X` are the elements of `𝔽_p`. -/
theorem exists_algebraMap_eq_of_pow_eq {p : ℕ} [Fact p.Prime] {k : Type*} [Field k] [Algebra (ZMod p) k]
    (x : k) (hx : x ^ p = x) : ∃ a : ZMod p, algebraMap (ZMod p) k a = x := by
  classical
  have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
  have hroots : (X ^ p - X : (ZMod p)[X]).roots = Finset.univ.val := by
    simpa [ZMod.card] using FiniteField.roots_X_pow_card_sub_X (ZMod p)
  have hdeg : (X ^ p - X : (ZMod p)[X]).natDegree = p := FiniteField.X_pow_card_sub_X_natDegree_eq _ hp1
  have hmon : (X ^ p - X : (ZMod p)[X]).Monic := by
    apply Polynomial.monic_X_pow_sub
    rw [degree_X]; exact_mod_cast hp1
  have hsplit := Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hmon
    (by rw [hroots, hdeg]; simp [ZMod.card])
  have h0 : Polynomial.aeval x (X ^ p - X : (ZMod p)[X]) = 0 := by simp [hx]
  rw [← hsplit, map_multiset_prod, Multiset.prod_eq_zero_iff, Multiset.map_map] at h0
  obtain ⟨a, -, ha⟩ := Multiset.mem_map.mp h0
  refine ⟨a, ?_⟩
  simp only [Function.comp_apply, map_sub, aeval_X, aeval_C] at ha
  exact (sub_eq_zero.mp ha).symm

section Fixed

open WeierstrassCurve.Affine

variable {p : ℕ} [Fact p.Prime] {k : Type*} [Field k] [DecidableEq k] [Algebra (ZMod p) k]
  [Algebra.IsAlgebraic (ZMod p) k] (W : WeierstrassCurve (ZMod p))

/-- Frobenius fixes the points of `E(𝔽_p)` in `E(k)`. -/
theorem frobenius_smul_map (Q : (W⁄(ZMod p)).Point) :
    (FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod p) k) • Point.map (Algebra.ofId (ZMod p) k) Q =
      Point.map (Algebra.ofId (ZMod p) k) Q := by
  cases Q with
  | zero => rfl
  | some x y h =>
    rw [Point.map_some, Point.algEquiv_smul_def, Point.map_some]
    congr 1 <;> simp

/-- **Fixed points of Frobenius.** For an elliptic curve over `𝔽_p`, a prime `ℓ`, and `k` algebraic over `𝔽_p`: the
`p`-power Frobenius fixes a nonzero point of `E(k)` killed by `ℓ` exactly when `ℓ ∣ #E(𝔽_p)`. The fixed points of
Frobenius are the `𝔽_p`-points, since the roots of `X^p − X` are `𝔽_p`. -/
theorem exists_fixed_torsion_iff [W.IsElliptic] (ℓ : ℕ) [hℓ : Fact ℓ.Prime] :
    (∃ P : (W⁄k).Point, P ≠ 0 ∧ ℓ • P = 0 ∧ (FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod p) k) • P = P) ↔
      ℓ ∣ Nat.card (W⁄(ZMod p)).Point := by
  set ι := Algebra.ofId (ZMod p) k
  constructor
  · rintro ⟨P, hP0, hℓP, hσP⟩
    cases P with
    | zero => exact absurd rfl hP0
    | some x y h =>
      rw [Point.algEquiv_smul_def, Point.map_some, Point.some.injEq] at hσP
      obtain ⟨hx, hy⟩ := hσP
      have hx' : x ^ p = x := by
        have h2 : (FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod p) k) x = x := hx
        rwa [FiniteField.frobeniusAlgEquivOfAlgebraic_apply, ZMod.card] at h2
      have hy' : y ^ p = y := by
        have h2 : (FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod p) k) y = y := hy
        rwa [FiniteField.frobeniusAlgEquivOfAlgebraic_apply, ZMod.card] at h2
      obtain ⟨a, rfl⟩ := exists_algebraMap_eq_of_pow_eq x hx'
      obtain ⟨b, rfl⟩ := exists_algebraMap_eq_of_pow_eq y hy'
      have h' : (W⁄(ZMod p)).Nonsingular a b := (W.toAffine.baseChange_nonsingular (f := ι)
        ι.toRingHom.injective a b).mp h
      have hQ : Point.map ι (.some a b h') = .some _ _ h := by rw [Point.map_some]; rfl
      have hQ0 : (Point.some a b h' : (W⁄(ZMod p)).Point) ≠ 0 := by simp
      have hℓQ : ℓ • (Point.some a b h' : (W⁄(ZMod p)).Point) = 0 :=
        Point.map_injective ι (by rw [map_nsmul, hQ, map_zero]; exact hℓP)
      have hord : addOrderOf (Point.some a b h' : (W⁄(ZMod p)).Point) = ℓ := by
        rcases (Nat.dvd_prime hℓ.out).mp (addOrderOf_dvd_of_nsmul_eq_zero hℓQ) with h1 | h1
        · exact absurd (AddMonoid.addOrderOf_eq_one_iff.mp h1) hQ0
        · exact h1
      rw [← hord]; exact addOrderOf_dvd_natCard _
  · intro hdvd
    obtain ⟨Q, hQ⟩ := exists_prime_addOrderOf_dvd_card' ℓ hdvd
    refine ⟨Point.map ι Q, ?_, ?_, frobenius_smul_map W Q⟩
    · intro h0
      have : Q = 0 := Point.map_injective ι (by rw [h0, map_zero])
      rw [this, addOrderOf_zero] at hQ
      exact hℓ.out.one_lt.ne' hQ.symm
    · rw [← map_nsmul, ← hQ, addOrderOf_nsmul_eq_zero, map_zero]

end Fixed

section Det

open WeierstrassCurve.Affine.Point

variable {p : ℕ} [Fact p.Prime] {k : Type*} [Field k] [DecidableEq k] [Algebra (ZMod p) k]
  [Algebra.IsAlgebraic (ZMod p) k] (W : WeierstrassCurve (ZMod p))

omit [Fact p.Prime] in
/-- Base change from `𝔽_p` to itself is the identity. -/
theorem baseChange_zmod_self : W.baseChange (ZMod p) = W := by
  simp [WeierstrassCurve.baseChange, Algebra.algebraMap_self, WeierstrassCurve.map_id]

omit [Fact p.Prime] in
/-- The `𝔽_p`-points of `W` over `𝔽_p` are its points. -/
theorem card_baseChange_zmod : Nat.card (W⁄(ZMod p)).Point = W.card := by
  rw [WeierstrassCurve.card]
  have hW := baseChange_zmod_self W
  simp only [hW]

/-- **`det(1 − ρ̄_ℓ(Frob_p)) = 0` exactly when `ℓ ∣ #E(𝔽_p)`.** For an elliptic curve over `𝔽_p`, a prime `ℓ` nonzero
in `k`, and the `p`-power Frobenius of `k` acting on `E[ℓ](k)` through the FLT tree's `galoisRepModuleEnd`. -/
theorem det_one_sub_frobenius_eq_zero_iff [W.IsElliptic] [(W.baseChange k).IsElliptic] (ℓ : ℕ) [hℓ : Fact ℓ.Prime]
    (hℓk : (ℓ : k) ≠ 0) :
    LinearMap.det (1 - galoisRepModuleEnd (ZMod p) W ℓ (FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod p) k)) = 0 ↔
      ℓ ∣ W.card := by
  have hfin : Finite (Submodule.torsionBy ℤ (W⁄k).Point ℓ) :=
    WeierstrassCurve.finite_torsionBy_of_natCast_ne_zero k (W.baseChange k) ℓ hℓk
  have : Module.Finite (ZMod ℓ) (Submodule.torsionBy ℤ (W⁄k).Point ℓ) := Module.Finite.of_finite
  rw [LinearMap.det_eq_zero_iff_ker_ne_bot, Submodule.ne_bot_iff, ← card_baseChange_zmod W,
    ← exists_fixed_torsion_iff (k := k) W ℓ]
  constructor
  · rintro ⟨v, hv, hv0⟩
    rw [LinearMap.mem_ker, LinearMap.sub_apply, Module.End.one_apply, sub_eq_zero] at hv
    refine ⟨v.1, fun h => hv0 (Subtype.ext h), ?_, ?_⟩
    · have := v.2; rw [Submodule.mem_torsionBy_iff, natCast_zsmul] at this; exact this
    · exact (congrArg Subtype.val hv).symm
  · rintro ⟨P, hP0, hℓP, hσP⟩
    refine ⟨⟨P, by rw [Submodule.mem_torsionBy_iff, natCast_zsmul]; exact hℓP⟩, ?_, fun h => hP0 (congrArg Subtype.val h)⟩
    rw [LinearMap.mem_ker, LinearMap.sub_apply, Module.End.one_apply, sub_eq_zero]
    exact Subtype.ext hσP.symm

/-- **The trace formula at `x = 1`, mod `ℓ`.** For an elliptic curve over `𝔽_p` with trace `a_p = p + 1 − #E(𝔽_p)`
(the FLT tree's `traceOfFrobenius`), `det(1 − ρ̄_ℓ(Frob_p)) = 0` in `𝔽_ℓ` exactly when `ℓ ∣ 1 − a_p + p`, the value
at `1` of `x² − a_p x + p`. -/
theorem det_one_sub_frobenius_eq_zero_iff_charpoly [W.IsElliptic] [(W.baseChange k).IsElliptic] (ℓ : ℕ)
    [Fact ℓ.Prime] (hℓk : (ℓ : k) ≠ 0) :
    LinearMap.det (1 - galoisRepModuleEnd (ZMod p) W ℓ (FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod p) k)) = 0 ↔
      (ℓ : ℤ) ∣ 1 - W.traceOfFrobenius + p := by
  rw [det_one_sub_frobenius_eq_zero_iff W ℓ hℓk, WeierstrassCurve.traceOfFrobenius, Nat.card_zmod]
  rw [show (1 : ℤ) - ((p : ℤ) + 1 - (W.card : ℤ)) + p = W.card by ring]
  exact Int.natCast_dvd_natCast.symm

end Det


/-- **The Frey curve at `x = 1`.** For the Frey curve mod `p` and a prime `ℓ ≠ 0` in `k`: `det(1 − ρ̄_ℓ(Frob_p)) = 0`
in `𝔽_ℓ` exactly when `ℓ ∣ 1 − a_p + p`, with `a_p` the FLT tree's `apOfModel`. -/
theorem freyAB_det_one_sub_frobenius {p : ℕ} [Fact p.Prime] {k : Type*} [Field k] [DecidableEq k]
    [Algebra (ZMod p) k] [Algebra.IsAlgebraic (ZMod p) k] (A B : ℤ)
    [(freyAB (A : ZMod p) (B : ZMod p)).IsElliptic] [((freyAB (A : ZMod p) (B : ZMod p)).baseChange k).IsElliptic]
    (ℓ : ℕ) [Fact ℓ.Prime] (hℓk : (ℓ : k) ≠ 0) :
    LinearMap.det (1 - WeierstrassCurve.Affine.Point.galoisRepModuleEnd (ZMod p) (freyAB (A : ZMod p) (B : ZMod p)) ℓ
      (FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod p) k)) = 0 ↔
      (ℓ : ℤ) ∣ 1 - (freyAB A B).apOfModel p + p := by
  rw [WeierstrassCurve.apOfModel, reductionMod_freyAB]
  exact det_one_sub_frobenius_eq_zero_iff_charpoly _ ℓ hℓk

end RH.FreyStitch
