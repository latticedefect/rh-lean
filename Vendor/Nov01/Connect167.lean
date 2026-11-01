-- VENDORED from intake/raw/plans_2026-11-01/connect_flt/Connect167.lean@ccc75e8 (lines 32-38 and 199-534: Parts A and B; lines 1-198 are flt167/Brandt167Isogeny.lean verbatim, imported as the module Plans.Nov01.Brandt167Isogeny instead of pasted): the module laid out at Gate A as Plans.Nov01.Connect167, minus the
-- declarations frozen in [], namespaces {'ClassicalRH': 'RH.Thesis', 'RHClose': 'RH.Thesis', 'RiemannHypothesis': 'RH.Thesis', 'Framework': 'RH.Thesis.Framework', 'RicciBrandt167': 'RH.Thesis.RicciBrandt167'} applied, node theorems renamed `_vendored`.
-- Generator: scripts/pipeline/vendor.py unit23w2. Do not edit; regenerate.
import Vendor.Nov01.Brandt167Isogeny
import Definitions.Def_RH_Thesis_FLT167

attribute [-instance] WeierstrassCurve.VeluQuotientJGates.instIsElliptic27a4

set_option autoImplicit false

namespace RH.Thesis.FLT167

open Polynomial ModularCurve Finset
open RH.Thesis.Ramanujan167

/-! # Part A. Unconditional `veluQuotient2_j_count_vendored` at every supersingular vertex (2026-11-01)

FLT's `fibrePoly_phiTwo_j_eq_prod_veluQuotient2_j` needs a curve with three distinct points of order 2 over the
field. Over `𝔽₁₆₇[i] = 𝔽₁₆₇²` every supersingular `j` has a model `y² = (x − e₀)(x − e₁)(x − e₂)` with all `eₗ ∈ 𝔽₁₆₇²`
(Sage 2026-11-01: for each `ssJ i` the Legendre equation `256(λ²−λ+1)³ = j λ²(λ−1)²` has roots in `𝔽₁₆₇²`; the
chosen `λ` are `legendreLam` below, `e = (0, 1, λ)`). The three 2-torsion points are `(eₗ, 0)`; `veluGy = −2y = 0` there,
the Vélu quotient's discriminant is `256 (eₗ−eₘ)(eₗ−eₙ)(eₘ−eₙ)⁴ ≠ 0` (a ring identity), and `W.j = ssJ i` is the kernel
check `Δ · ssJ i = c₄³`. The CM rows are the explicit `y² = x³ − x` (row 0, `e = (0, 1, −1)`) and `y² = x³ + 1` (row 11,
`e = (−1, −ω, −ω²)`, `ω = ⟨83, 31⟩ = (−1 + √−3)/2`, `√3 = 62` mod 167). -/

section Split

variable {K : Type*} [Field K]

/-- `y² = (x − e₀)(x − e₁)(x − e₂)` as a Weierstrass curve (`a₁ = a₃ = 0`). -/
def splitCurve (e : Fin 3 → K) : WeierstrassCurve K where
  a₁ := 0
  a₂ := -(e 0 + e 1 + e 2)
  a₃ := 0
  a₄ := e 0 * e 1 + e 0 * e 2 + e 1 * e 2
  a₆ := -(e 0 * e 1 * e 2)

theorem splitCurve_equation (e : Fin 3 → K) (l : Fin 3) :
    (splitCurve e).toAffine.Equation (e l) 0 := by
  rw [WeierstrassCurve.Affine.equation_iff]
  fin_cases l <;> simp [splitCurve] <;> ring

theorem splitCurve_veluGy (e : Fin 3 → K) (l : Fin 3) :
    (splitCurve e).veluGy (e l) 0 = 0 := by
  simp [WeierstrassCurve.veluGy, splitCurve]

theorem splitCurve_Δ (e : Fin 3 → K) :
    (splitCurve e).Δ = 16 * ((e 0 - e 1) * (e 0 - e 2) * (e 1 - e 2)) ^ 2 := by
  simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈, splitCurve]; ring

theorem splitCurve_quot_Δ_zero (e : Fin 3 → K) :
    ((splitCurve e).veluQuotient2 (e 0) 0).Δ = 256 * ((e 0 - e 1) * (e 0 - e 2)) * (e 1 - e 2) ^ 4 := by
  simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈, WeierstrassCurve.veluQuotient2, WeierstrassCurve.veluGx, splitCurve]; ring

theorem splitCurve_quot_Δ_one (e : Fin 3 → K) :
    ((splitCurve e).veluQuotient2 (e 1) 0).Δ = 256 * ((e 1 - e 0) * (e 1 - e 2)) * (e 0 - e 2) ^ 4 := by
  simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈, WeierstrassCurve.veluQuotient2, WeierstrassCurve.veluGx, splitCurve]; ring

theorem splitCurve_quot_Δ_two (e : Fin 3 → K) :
    ((splitCurve e).veluQuotient2 (e 2) 0).Δ = 256 * ((e 2 - e 0) * (e 2 - e 1)) * (e 0 - e 1) ^ 4 := by
  simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈, WeierstrassCurve.veluQuotient2, WeierstrassCurve.veluGx, splitCurve]; ring

/-- Distinct roots give a nonsingular curve. -/
theorem splitCurve_Δ_ne_zero (h2 : (2 : K) ≠ 0) {e : Fin 3 → K} (he : Function.Injective e) :
    (splitCurve e).Δ ≠ 0 := by
  have h01 : e 0 - e 1 ≠ 0 := sub_ne_zero.mpr fun h => absurd (he h) (by decide)
  have h02 : e 0 - e 2 ≠ 0 := sub_ne_zero.mpr fun h => absurd (he h) (by decide)
  have h12 : e 1 - e 2 ≠ 0 := sub_ne_zero.mpr fun h => absurd (he h) (by decide)
  have h16 : (16 : K) ≠ 0 := by
    have : (16 : K) = 2 ^ 4 := by norm_num
    rw [this]; exact pow_ne_zero _ h2
  rw [splitCurve_Δ]
  exact mul_ne_zero h16 (pow_ne_zero _ (mul_ne_zero (mul_ne_zero h01 h02) h12))

theorem splitCurve_quot_Δ_ne_zero (h2 : (2 : K) ≠ 0) {e : Fin 3 → K} (he : Function.Injective e)
    (l : Fin 3) : ((splitCurve e).veluQuotient2 (e l) 0).Δ ≠ 0 := by
  have h01 : e 0 - e 1 ≠ 0 := sub_ne_zero.mpr fun h => absurd (he h) (by decide)
  have h02 : e 0 - e 2 ≠ 0 := sub_ne_zero.mpr fun h => absurd (he h) (by decide)
  have h12 : e 1 - e 2 ≠ 0 := sub_ne_zero.mpr fun h => absurd (he h) (by decide)
  have h10 : e 1 - e 0 ≠ 0 := sub_ne_zero.mpr fun h => absurd (he h) (by decide)
  have h20 : e 2 - e 0 ≠ 0 := sub_ne_zero.mpr fun h => absurd (he h) (by decide)
  have h21 : e 2 - e 1 ≠ 0 := sub_ne_zero.mpr fun h => absurd (he h) (by decide)
  have h256 : (256 : K) ≠ 0 := by
    have : (256 : K) = 2 ^ 8 := by norm_num
    rw [this]; exact pow_ne_zero _ h2
  fin_cases l
  · simp only [Fin.zero_eta]
    rw [splitCurve_quot_Δ_zero]
    exact mul_ne_zero (mul_ne_zero h256 (mul_ne_zero h01 h02)) (pow_ne_zero _ h12)
  · simp only [Fin.mk_one]
    rw [splitCurve_quot_Δ_one]
    exact mul_ne_zero (mul_ne_zero h256 (mul_ne_zero h10 h12)) (pow_ne_zero _ h02)
  · show ((splitCurve e).veluQuotient2 (e 2) 0).Δ ≠ 0
    rw [splitCurve_quot_Δ_two]
    exact mul_ne_zero (mul_ne_zero h256 (mul_ne_zero h20 h21)) (pow_ne_zero _ h01)

/-- `e ↦ (eₗ, 0)` is injective. -/
theorem splitCurve_pts_injective {e : Fin 3 → K} (he : Function.Injective e) :
    Function.Injective fun l : Fin 3 => (e l, (0 : K)) := fun a b h => he (congrArg Prod.fst h)

/-- A nonsingular curve with `Δ · a = c₄³` has `j = a`. -/
theorem j_eq_of_Δ_mul (W : WeierstrassCurve K) [W.IsElliptic] (a : K) (h : W.Δ * a = W.c₄ ^ 3) :
    W.j = a := by
  have hΔ : W.Δ ≠ 0 := (isUnit_iff_ne_zero).mp W.isUnit_Δ
  have : W.Δ * W.j = W.c₄ ^ 3 := by
    rw [WeierstrassCurve.j, ← WeierstrassCurve.coe_Δ', ← mul_assoc, ← Units.val_mul, mul_inv_cancel,
      Units.val_one, one_mul]
  exact mul_left_cancel₀ hΔ (this.trans h.symm)

end Split

/-! ### The witnesses over `𝔽₁₆₇²` -/

/-- Roots `e` of the 2-division polynomial, per row: `y² = x(x−1)(x−λ)` for the rows other than the CM ones. -/
def rootsE : Fin 15 → Fin 3 → F167 := fun i =>
  ![![0, 1, -1], ![0, 1, ⟨6, 0⟩], ![0, 1, ⟨16, 0⟩], ![0, 1, ⟨94, 161⟩], ![0, 1, ⟨97, 139⟩],
    ![0, 1, ⟨97, 114⟩], ![0, 1, ⟨71, 139⟩], ![0, 1, ⟨65, 121⟩], ![0, 1, ⟨103, 121⟩], ![0, 1, ⟨12, 0⟩],
    ![0, 1, ⟨33, 0⟩], ![-1, ⟨84, 136⟩, ⟨84, 31⟩], ![0, 1, ⟨121, 132⟩], ![0, 1, ⟨84, 154⟩],
    ![0, 1, ⟨7, 0⟩]] i

theorem rootsE_injective : ∀ i, Function.Injective (rootsE i) := by decide +kernel

/-- The curve over `𝔽₁₆₇[i]` with all three 2-torsion points rational and `j = ssJ i`. -/
abbrev witCurve (i : Fin 15) : WeierstrassCurve F167 := splitCurve (rootsE i)

theorem witCurve_Δ_ne_zero (i : Fin 15) : (witCurve i).Δ ≠ 0 :=
  splitCurve_Δ_ne_zero (by decide +kernel) (rootsE_injective i)

/-- The kernel check `Δ · ssJ i = c₄³` for each row. -/
theorem witCurve_Δ_mul : ∀ i, (witCurve i).Δ * ssJ i = (witCurve i).c₄ ^ 3 := by decide +kernel

instance witCurve_isElliptic (i : Fin 15) : (witCurve i).IsElliptic :=
  ⟨isUnit_iff_ne_zero.mpr (witCurve_Δ_ne_zero i)⟩

theorem witCurve_j (i : Fin 15) : (witCurve i).j = ssJ i :=
  j_eq_of_Δ_mul _ _ (witCurve_Δ_mul i)

/-- Row 0 (`j = 1728`) is literally `y² = x³ − x`. -/
theorem witCurve_zero : witCurve 0 = { a₁ := 0, a₂ := 0, a₃ := 0, a₄ := -1, a₆ := 0 } := by
  ext <;> decide +kernel

/-- Row 11 (`j = 0`) is literally `y² = x³ + 1`. -/
theorem witCurve_eleven : witCurve 11 = { a₁ := 0, a₂ := 0, a₃ := 0, a₄ := 0, a₆ := 1 } := by
  ext <;> decide +kernel

/-- The 2-torsion points `(eₗ, 0)` of the witness curve. -/
def witPts (i : Fin 15) : Fin 3 → F167 × F167 := fun l => (rootsE i l, 0)

/-- **The hypotheses of FLT's `fibrePoly_phiTwo_j_eq_prod_veluQuotient2_j` hold at every supersingular vertex.** -/
structure Witness (i : Fin 15) : Prop where
  hj : (witCurve i).j = ssJ i
  hP : Function.Injective (witPts i)
  hPeq : ∀ l, (witCurve i).toAffine.Equation (witPts i l).1 (witPts i l).2
  hPgy : ∀ l, (witCurve i).veluGy (witPts i l).1 (witPts i l).2 = 0
  hΔ : ∀ l, ((witCurve i).veluQuotient2 (witPts i l).1 (witPts i l).2).Δ ≠ 0

theorem witness (i : Fin 15) : Witness i where
  hj := witCurve_j i
  hP := splitCurve_pts_injective (rootsE_injective i)
  hPeq := splitCurve_equation (rootsE i)
  hPgy := splitCurve_veluGy (rootsE i)
  hΔ := splitCurve_quot_Δ_ne_zero (by decide +kernel) (rootsE_injective i)

/-- **`veluQuotient2_j_count_vendored`, unconditional at every vertex.** For each supersingular vertex `i` there is an explicit
elliptic curve `W` over `𝔽₁₆₇[i]` with `j(W) = ssJ i` and three explicit 2-torsion points `P` with all of FLT's
hypotheses (`veluGy = 0`, `Δ(W/⟨P l⟩) ≠ 0`, injectivity) discharged, and the number of Vélu quotients `W/⟨P l⟩` with
`j = ssJ j` is `brandt167 i j`. -/
theorem veluQuotient2_j_count_unconditional_vendored (i j : Fin 15) :
    ∃ (W : WeierstrassCurve F167) (_ : W.IsElliptic) (P : Fin 3 → F167 × F167),
      W.j = ssJ i ∧ Function.Injective P ∧ (∀ l, W.toAffine.Equation (P l).1 (P l).2) ∧
      (∀ l, W.veluGy (P l).1 (P l).2 = 0) ∧
      (∃ hΔ : ∀ l, (W.veluQuotient2 (P l).1 (P l).2).Δ ≠ 0,
        ((univ.filter fun l => @WeierstrassCurve.j F167 _ (W.veluQuotient2 (P l).1 (P l).2)
          ⟨isUnit_iff_ne_zero.mpr (hΔ l)⟩ = ssJ j).card : ℤ) = brandt167 i j) := by
  have w := witness i
  exact ⟨witCurve i, inferInstance, witPts i, w.hj, w.hP, w.hPeq, w.hPgy, w.hΔ,
    veluQuotient2_j_count_vendored i (witCurve i) w.hj (by simp) (witPts i) w.hP w.hPeq w.hPgy w.hΔ j⟩

/-- The two CM vertices, with the explicit equations. -/
theorem veluQuotient2_j_count_CM (i : Fin 15) (hi : i = 0 ∨ i = 11) (j : Fin 15) :
    ∃ (a₄ a₆ : F167) (_ : (witCurve i) = { a₁ := 0, a₂ := 0, a₃ := 0, a₄ := a₄, a₆ := a₆ }),
      ((univ.filter fun l => @WeierstrassCurve.j F167 _
          ((witCurve i).veluQuotient2 (witPts i l).1 (witPts i l).2)
          ⟨isUnit_iff_ne_zero.mpr ((witness i).hΔ l)⟩ = ssJ j).card : ℤ) = brandt167 i j := by
  have w := witness i
  have hc := veluQuotient2_j_count_vendored i (witCurve i) w.hj (by simp) (witPts i) w.hP w.hPeq w.hPgy w.hΔ j
  rcases hi with rfl | rfl
  · exact ⟨-1, 0, witCurve_zero, hc⟩
  · exact ⟨0, 1, witCurve_eleven, hc⟩

/-! # Part B. Frobenius is the flip on the explicit 167 graph (2026-11-01)

`F167 = 𝔽₁₆₇[i]`. Its Galois group over `𝔽₁₆₇` is generated by Frobenius `x ↦ x^167`, and `x^167 = star x`
(`i ↦ −i`, `pow_167_eq_star_vendored`). On the 15 supersingular `j`'s it permutes: `ssJ (frob167 r) = (ssJ r)^167`, where
`frob167 = (4 6)(7 8)` is the swap of Ramanujan167.lean. Its fixed rows are exactly the `j ∈ 𝔽₁₆₇`, i.e. the rows
other than 4, 6, 7, 8. Two proofs that it is a symmetry of the `Φ₂`-graph `brandt167`: the kernel (`frob167_comm`) and
the conceptual one, `Φ₂ ∈ ℤ[X, Y]` is Galois-equivariant (`fibrePoly_phiTwo_map`, `brandt167_frob_invariant_vendored`). -/

theorem frob167_comm : brandt167.submatrix frob167 frob167 = brandt167 := by decide +kernel

theorem frob167_sq : frob167 * frob167 = 1 := by decide +kernel

/-! ### `x ^ 167 = star x` on `𝔽₁₆₇[i]` -/

theorem algebraMap_F167_injective : Function.Injective (algebraMap (ZMod 167) F167) := fun a b h => by
  simpa using congrArg QuadraticAlgebra.re h

instance : CharP F167 167 := charP_of_injective_algebraMap algebraMap_F167_injective 167

/-- Frobenius of `𝔽₁₆₇²` over `𝔽₁₆₇` is the conjugation `i ↦ −i`. -/
theorem pow_167_eq_star_vendored (x : F167) : x ^ 167 = star x := by
  haveI : ExpChar F167 167 := ExpChar.prime (Fact.out)
  let ω : F167 := ⟨0, 1⟩
  have hω2 : ω ^ 2 = -1 := by ext <;> simp [ω, sq] <;> rfl
  have hx : x = algebraMap (ZMod 167) F167 x.re + algebraMap (ZMod 167) F167 x.im * ω := by
    ext <;> simp [ω] <;> rfl
  have hω : ω ^ 167 = -ω := by
    have : ω ^ 167 = ω * (ω ^ 2) ^ 83 := by rw [← pow_mul, ← pow_succ']
    rw [this, hω2]; norm_num
  have hs : star x = algebraMap (ZMod 167) F167 x.re - algebraMap (ZMod 167) F167 x.im * ω := by
    ext <;> simp [ω] <;> rfl
  have hp : ∀ c : ZMod 167, (algebraMap (ZMod 167) F167 c) ^ 167 = algebraMap (ZMod 167) F167 c := fun c => by
    rw [← map_pow, ZMod.pow_card]
  conv_lhs => rw [hx]
  rw [add_pow_char _ , mul_pow, hp, hp, hω, hs]; ring

/-! ### The action on the 15 supersingular `j` -/

theorem ssJ_frob167_vendored (r : Fin 15) : ssJ (frob167 r) = star (ssJ r) := by revert r; decide +kernel

theorem ssJ_pow_167 (r : Fin 15) : (ssJ r) ^ 167 = ssJ (frob167 r) := by
  rw [pow_167_eq_star_vendored, ssJ_frob167_vendored]

/-- Frobenius moves a supersingular `j` only by the listed swaps. -/
theorem frob167_swaps : frob167 4 = 6 ∧ frob167 6 = 4 ∧ frob167 7 = 8 ∧ frob167 8 = 7 := by decide +kernel

/-- **The flip-fixed rows are the `j ∈ 𝔽₁₆₇`**: `Frob (e_r) = e_r` iff `ssJ r` has zero `i`-part iff `r ∉ {4,6,7,8}`. -/
theorem frob167_fixed_iff_vendored (r : Fin 15) : frob167 r = r ↔ (ssJ r).im = 0 := by
  revert r; decide +kernel

theorem frob167_fixed_iff' (r : Fin 15) : frob167 r = r ↔ r ∉ ({4, 6, 7, 8} : Finset (Fin 15)) := by
  revert r; decide +kernel

theorem ssJ_pow_167_eq_iff (r s : Fin 15) : (ssJ r) ^ 167 = ssJ s ↔ s = frob167 r := by
  rw [ssJ_pow_167]; exact ⟨fun h => (ssJ_injective h).symm, fun h => by rw [h]⟩

theorem card_frob167_fixed : (univ.filter fun r => frob167 r = r).card = 11 := by decide +kernel

/-- The two CM vertices (`j = 1728`, `j = 0`) are Frobenius-fixed. -/
theorem frob167_fixes_CM : frob167 0 = 0 ∧ frob167 11 = 11 := by decide +kernel

/-! ### Conceptual: `Φ₂` is Galois-equivariant, so Frobenius is a symmetry of the `Φ₂`-graph -/

/-- FLT's `fibrePoly phiTwo` commutes with any ring map (its coefficients are integer polynomials). -/
theorem fibrePoly_phiTwo_map {k L : Type*} [Field k] [Field L] (f : k →+* L) (a : k) :
    fibrePoly phiTwo (f a) = (fibrePoly phiTwo a).map f := by
  rw [fibrePoly_phiTwo_eq, fibrePoly_phiTwo_eq, eval₂_phiTwoC2, eval₂_phiTwoC1, eval₂_phiTwoC0,
    eval₂_phiTwoC2, eval₂_phiTwoC1, eval₂_phiTwoC0]
  simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
    Polynomial.map_C, Polynomial.map_neg, Polynomial.map_ofNat, map_add, map_sub, map_mul, map_pow, map_neg,
    map_ofNat]

/-- The multiplicity form of Galois-equivariance: `#{l | isoNbr (frob i) l = k} = #{l | frob (isoNbr i l) = k}`. -/
theorem isoNbr_frob167 (i k : Fin 15) :
    (univ.filter fun l => isoNbr (frob167 i) l = k).card = (univ.filter fun l => frob167 (isoNbr i l) = k).card := by
  have h1 := fibrePoly_phiTwo_ssJ_isoNbr (frob167 i)
  have h2 : fibrePoly phiTwo (ssJ (frob167 i)) = ∏ l, (X - C (ssJ (frob167 (isoNbr i l)))) := by
    have : ssJ (frob167 i) = starRingEnd F167 (ssJ i) := by rw [starRingEnd_apply, ssJ_frob167_vendored]
    rw [this, fibrePoly_phiTwo_map, fibrePoly_phiTwo_ssJ_isoNbr, Polynomial.map_prod]
    refine prod_congr rfl fun l _ => ?_
    simp [starRingEnd_apply, ssJ_frob167_vendored]
  rw [h2] at h1
  have hr := congrArg (fun p => Multiset.count (ssJ k) (Polynomial.roots p)) h1
  simp only [roots_prod_X_sub_C_fun, Multiset.count_map] at hr
  have hL : ∀ (g : Fin 15), (ssJ k = ssJ g) ↔ (g = k) := fun g => ⟨fun e => (ssJ_injective e).symm, fun e => by rw [e]⟩
  simp only [hL] at hr
  rw [Finset.card, Finset.card, Finset.filter_val, Finset.filter_val]
  exact hr.symm

/-- **Frobenius is a symmetry of `B₂(167)`**, proved from `Φ₂`'s Galois-equivariance (not by computing `frob167_comm`). -/
theorem brandt167_frob_invariant_vendored (i j : Fin 15) : brandt167 (frob167 i) (frob167 j) = brandt167 i j := by
  rw [brandt167_eq_card_isoNbr_vendored, brandt167_eq_card_isoNbr_vendored, isoNbr_frob167]
  congr 2
  ext l
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have hinv : ∀ x, frob167 (frob167 x) = x := by decide +kernel
  exact ⟨fun h => by simpa [hinv] using congrArg frob167 h, fun h => by rw [h]⟩

/-! ### The explicit level-involution package (the finite-model analogue of units 18–19) -/

/-- The permutation matrix of the Frobenius flip on the 15 classes. -/
def frobMat : Matrix (Fin 15) (Fin 15) ℤ := frob167.permMatrix ℤ

theorem frobMat_sq : frobMat * frobMat = 1 := by decide +kernel
theorem frobMat_transpose : Matrix.transpose frobMat = frobMat := by decide +kernel
theorem frobMat_mulVec_one : frobMat.mulVec (fun _ => 1) = fun _ => 1 := by decide +kernel
theorem frobMat_comm : frobMat * brandt167 = brandt167 * frobMat := by decide +kernel
theorem frobMat_trace : frobMat.trace = 11 := by decide +kernel
/-- The diagonal entry at the CM classes is `1` (the explicit analogue of `classSetHeckeMatrix_primeHeckeSet_one_one_Lam0/Lam1`). -/
theorem frobMat_CM : frobMat 0 0 = 1 ∧ frobMat 11 11 = 1 := by decide +kernel
/-- The `−1` eigenspace of Frobenius has dimension `(15 − 11)/2 = 2`: the genus of `X₀(167)⁺`. -/
theorem frobMat_minus_vectors : frobMat.mulVec (Pi.single 4 1 - Pi.single 6 1) = -(Pi.single 4 1 - Pi.single 6 1) ∧
    frobMat.mulVec (Pi.single 7 1 - Pi.single 8 1) = -(Pi.single 7 1 - Pi.single 8 1) := by decide +kernel

/-! # Provenance check against the thesis (source note, Tom: "not what was copied, what is in the thesis")
The literals below are copied character for character from
`/Users/tomblackburn/Developer/new-physics/thesis_final/lean/Framework/Brandt/BrandtMatrix167.lean` (`B167`) and
`/Users/tomblackburn/Developer/new-physics/openai-math/lean/OAI/Thesis/ClassicalRH/BrandtData.lean` (`eichlerWeights`, `D167`;
that file's `B167` is the same 225 entries). The thesis proves its trace facts by `na-tive_decide`; nothing of its proofs is used here. -/

/-- `B167` of the thesis (`thesis_final/lean/Framework/Brandt/BrandtMatrix167.lean`). -/
def thesisB167 : Matrix (Fin 15) (Fin 15) ℤ :=
  !![1,2,0,0,0,0,0,0,0,0,0,0,0,0,0;
     1,0,1,1,0,0,0,0,0,0,0,0,0,0,0;
     0,1,0,0,0,0,0,0,0,1,0,1,0,0,0;
     0,1,0,0,1,0,1,0,0,0,0,0,0,0,0;
     0,0,0,1,0,1,0,0,1,0,0,0,0,0,0;
     0,0,0,0,1,0,1,0,0,0,1,0,0,0,0;
     0,0,0,1,0,1,0,1,0,0,0,0,0,0,0;
     0,0,0,0,0,0,1,0,1,0,0,0,0,1,0;
     0,0,0,0,1,0,0,1,0,0,0,0,0,1,0;
     0,0,1,0,0,0,0,0,0,0,1,0,1,0,0;
     0,0,0,0,0,1,0,0,0,1,0,0,0,0,1;
     0,0,3,0,0,0,0,0,0,0,0,0,0,0,0;
     0,0,0,0,0,0,0,0,0,1,0,0,2,0,0;
     0,0,0,0,0,0,0,1,1,0,0,0,0,0,1;
     0,0,0,0,0,0,0,0,0,0,1,0,0,1,1]

theorem brandt167_eq_thesisB167 : brandt167 = thesisB167 := by decide +kernel

/-- `eichlerWeights` of `OAI/Thesis/ClassicalRH/BrandtData.lean` (= `|Aut(E)|/2`; `mass167 = 6 / weight`). -/
def thesisEichlerWeights : Fin 15 → ℤ := ![2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 1, 1, 1]

/-- The thesis's Eichler relation `B D = D Bᵀ`, for our `brandt167` (kernel). -/
theorem thesis_eichler_relation :
    brandt167 * Matrix.diagonal thesisEichlerWeights
      = Matrix.diagonal thesisEichlerWeights * Matrix.transpose brandt167 := by decide +kernel

/-- `frob167` also preserves the thesis weights. -/
theorem thesisEichlerWeights_frob : ∀ r, thesisEichlerWeights (frob167 r) = thesisEichlerWeights r := by
  decide +kernel

end RH.Thesis.FLT167
