import Mathlib
import Vendor.FLT.Definitions.Def_ModularCurve_ClassicalModularPolynomials
import Vendor.FLT.Definitions.Def_ModularCurve_FibrePoly
import Vendor.FLT.Theorems.Thm_ModularCurve_fibrePoly_phiTwo_j_eq_prod_veluQuotient2_j

/-!
# The Brandt matrix `B₂(167)` is the 2-isogeny graph of supersingular curves mod 167, via FLT's `Φ₂` (2026-11-01)
Tom: "but the flt gives us the elliptic curves", "we haven't fully leveraged the FLT and the finite group work".

`F167 = QuadraticAlgebra (ZMod 167) (-1) 0 = 𝔽₁₆₇[i]`, `i² = −1`, a genuine `Field` (Mathlib's instance, from
`−1` not being a square mod 167, `167 ≡ 3 mod 4`, checked by the kernel), i.e. a model of `𝔽₁₆₇²`. Its arithmetic
is computable, so finite identities in it are certified by `decide +kernel`.

`ssJ` lists the 15 supersingular `j`-invariants mod 167 (Sage 2026-11-01, `supersingular_j_polynomial(167)` over
`GF(167², x² + 1)`, data only) in the order of the rows of `brandt167` (Sage's `BrandtModule(167).hecke_matrix(2)`):
the order was found as a graph isomorphism from the `Φ₂`-root-multiplicity matrix onto `brandt167`; it is unique up
to the graph's only automorphism `(4 6)(7 8)`, which is the conjugation `i ↦ −i` of the two non-`𝔽₁₆₇` pairs.
`ssJ 0 = 1728`, `ssJ 11 = 0`.

* `fibrePoly_phiTwo_ssJ`: over the field `F167`, FLT's `fibrePoly phiTwo (ssJ i) = ∏ⱼ (X − C (ssJ j)) ^ B i j`:
  row `i` of `brandt167` is exactly the root multiset of `Φ₂(jᵢ, Y)`, with FLT's `ModularCurve.phiTwo` (not a retyped
  polynomial; the evaluation of `phiTwoC2/C1/C0` is rewritten by `simp` from FLT's definitions, `ssJ_vieta`).
* `veluQuotient2_j_count`: combined with FLT's proved `fibrePoly_phiTwo_j_eq_prod_veluQuotient2_j`, for any elliptic
  `W` over `F167` with `j(W) = ssJ i` and its three 2-torsion points, the number of Vélu quotients `W/⟨P⟩` with
  `j = ssJ j` is `brandt167 i j`. So `B₂(167)` is the adjacency matrix of the 2-isogeny graph on these 15 `j`'s.

`brandt167` is the literal of `ramanujan167/Ramanujan167.lean` (character for character; that file is not a built
module, so it cannot be imported here). Not done: supersingularity of each `ssJ i` via FLT's `ssJSetHasse` (it
quantifies over every curve with that `j`; see the report).
-/

attribute [-instance] WeierstrassCurve.VeluQuotientJGates.instIsElliptic27a4

set_option autoImplicit false

namespace RH.Thesis.FLT167

open Polynomial ModularCurve Finset

/-- `B₂(167)`, the literal of `RH.Thesis.Ramanujan167.brandt167`. -/
def brandt167 : Matrix (Fin 15) (Fin 15) ℤ := !![1, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0; 1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
  0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0; 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0;
  0, 0, 0, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0;
  0, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 1, 0;
  0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0; 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0;
  0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 1; 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
  0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 0; 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 1;
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1]

/-! ## The field `𝔽₁₆₇² = 𝔽₁₆₇[i]` -/

instance : Fact (Nat.Prime 167) := ⟨by norm_num⟩

/-- `−1` is not a square mod 167, so `𝔽₁₆₇[i]` is a field (Mathlib's `QuadraticAlgebra` instance). -/
instance : Fact (∀ r : ZMod 167, r ^ 2 ≠ -1 + 0 * r) := ⟨by decide +kernel⟩

/-- `𝔽₁₆₇[i]`, `i² = −1`: a computable model of `𝔽₁₆₇²`. -/
abbrev F167 := QuadraticAlgebra (ZMod 167) (-1) 0

example : Field F167 := inferInstance

/-- The 15 supersingular `j`-invariants mod 167, as `⟨a, b⟩ = a + b·i`, in the row order of `brandt167`. -/
def ssJ : Fin 15 → F167 := ![⟨58, 0⟩, ⟨89, 0⟩, ⟨59, 0⟩, ⟨131, 0⟩, ⟨88, 22⟩, ⟨30, 0⟩, ⟨88, 145⟩, ⟨79, 140⟩,
  ⟨79, 27⟩, ⟨112, 0⟩, ⟨15, 0⟩, ⟨0, 0⟩, ⟨132, 0⟩, ⟨27, 0⟩, ⟨151, 0⟩]

theorem ssJ_zero : ssJ 0 = 1728 := by decide +kernel

theorem ssJ_eleven : ssJ 11 = 0 := by decide +kernel

theorem ssJ_injective : Function.Injective ssJ := by decide +kernel

/-- The three `Φ₂`-neighbours of `ssJ i`, with multiplicity, as indices. -/
def isoNbr : Fin 15 → Fin 3 → Fin 15 := ![![0, 1, 1], ![0, 2, 3], ![1, 9, 11], ![1, 4, 6], ![3, 5, 8],
  ![4, 6, 10], ![3, 5, 7], ![6, 8, 13], ![4, 7, 13], ![2, 10, 12], ![5, 9, 14], ![2, 2, 2], ![9, 12, 12],
  ![7, 8, 14], ![10, 13, 14]]

/-- `brandt167` is the counting matrix of the neighbour lists `isoNbr`. -/
theorem brandt167_eq_of_isoNbr :
    brandt167 = Matrix.of fun i j => ((univ.filter fun l => isoNbr i l = j).card : ℤ) := by
  decide +kernel

/-- Row `i` of `brandt167` counts the neighbour list `isoNbr i`. -/
theorem brandt167_eq_card_isoNbr (i j : Fin 15) :
    brandt167 i j = ((univ.filter fun l => isoNbr i l = j).card : ℤ) := by
  rw [brandt167_eq_of_isoNbr]; rfl

/-! ## FLT's `Φ₂` at a point -/

section General

variable {k : Type*} [CommRing k]

theorem eval₂_phiTwoC2 (a : k) :
    phiTwoC2.eval₂ (Int.castRingHom k) a = -a ^ 2 + 1488 * a - 162000 := by
  simp [phiTwoC2]

theorem eval₂_phiTwoC1 (a : k) :
    phiTwoC1.eval₂ (Int.castRingHom k) a = 1488 * a ^ 2 + 40773375 * a + 8748000000 := by
  simp [phiTwoC1]

theorem eval₂_phiTwoC0 (a : k) :
    phiTwoC0.eval₂ (Int.castRingHom k) a
      = a ^ 3 - 162000 * a ^ 2 + 8748000000 * a - 157464000000000 := by
  simp [phiTwoC0]

/-- A monic cubic whose coefficients satisfy Vieta for `r, s, t` is `(X − r)(X − s)(X − t)`. -/
theorem cubic_eq_prod_of_vieta (c2 c1 c0 r s t : k) (h2 : r + s + t = -c2)
    (h1 : r * s + r * t + s * t = c1) (h0 : r * s * t = -c0) :
    X ^ 3 + C c2 * X ^ 2 + C c1 * X + C c0 = (X - C r) * (X - C s) * (X - C t) := by
  obtain rfl : c2 = -(r + s + t) := by rw [h2, neg_neg]
  obtain rfl : c1 = r * s + r * t + s * t := h1.symm
  obtain rfl : c0 = -(r * s * t) := by rw [h0, neg_neg]
  simp only [map_neg, map_add, map_mul]
  ring

/-- `∏ⱼ (X − C (J j)) ^ #{l | f l = j} = ∏ₗ (X − C (J (f l)))`. -/
theorem prod_pow_card_fiber {m n : ℕ} (f : Fin m → Fin n) (J : Fin n → k) :
    ∏ j, (X - C (J j)) ^ (univ.filter fun l => f l = j).card = ∏ l, (X - C (J (f l))) := by
  rw [← Finset.prod_fiberwise' univ f (fun j => X - C (J j))]
  exact prod_congr rfl fun j _ => (prod_const _).symm

end General

/-- FLT's `fibrePoly phiTwo a`, expanded: `Y³ + C₂(a) Y² + C₁(a) Y + C₀(a)` with `Cₖ = phiTwoCₖ`. -/
theorem fibrePoly_phiTwo_eq {k : Type*} [Field k] (a : k) :
    fibrePoly phiTwo a = X ^ 3 + C (phiTwoC2.eval₂ (Int.castRingHom k) a) * X ^ 2
      + C (phiTwoC1.eval₂ (Int.castRingHom k) a) * X + C (phiTwoC0.eval₂ (Int.castRingHom k) a) := by
  simp [fibrePoly, phiTwo]

/-- The raw kernel check, on the explicit coefficient formulas. -/
theorem ssJ_vieta_raw : ∀ i : Fin 15,
    ssJ (isoNbr i 0) + ssJ (isoNbr i 1) + ssJ (isoNbr i 2)
        = -(-ssJ i ^ 2 + 1488 * ssJ i - 162000) ∧
      ssJ (isoNbr i 0) * ssJ (isoNbr i 1) + ssJ (isoNbr i 0) * ssJ (isoNbr i 2)
          + ssJ (isoNbr i 1) * ssJ (isoNbr i 2)
        = 1488 * ssJ i ^ 2 + 40773375 * ssJ i + 8748000000 ∧
      ssJ (isoNbr i 0) * ssJ (isoNbr i 1) * ssJ (isoNbr i 2)
        = -(ssJ i ^ 3 - 162000 * ssJ i ^ 2 + 8748000000 * ssJ i - 157464000000000) := by
  decide +kernel

/-- **Vieta against FLT's `phiTwoC2/C1/C0`.** For every row `i`, the three neighbours of `ssJ i` listed (with
multiplicity) by row `i` of `brandt167` are the roots of `Φ₂(ssJ i, Y)`, in the sense of Vieta. -/
theorem ssJ_vieta (i : Fin 15) :
    ssJ (isoNbr i 0) + ssJ (isoNbr i 1) + ssJ (isoNbr i 2)
        = -(phiTwoC2.eval₂ (Int.castRingHom F167) (ssJ i)) ∧
      ssJ (isoNbr i 0) * ssJ (isoNbr i 1) + ssJ (isoNbr i 0) * ssJ (isoNbr i 2)
          + ssJ (isoNbr i 1) * ssJ (isoNbr i 2)
        = phiTwoC1.eval₂ (Int.castRingHom F167) (ssJ i) ∧
      ssJ (isoNbr i 0) * ssJ (isoNbr i 1) * ssJ (isoNbr i 2)
        = -(phiTwoC0.eval₂ (Int.castRingHom F167) (ssJ i)) := by
  rw [eval₂_phiTwoC2, eval₂_phiTwoC1, eval₂_phiTwoC0]
  exact ssJ_vieta_raw i

/-- `Φ₂(ssJ i, Y) = ∏ₗ (Y − ssJ (isoNbr i l))` over `F167`. -/
theorem fibrePoly_phiTwo_ssJ_isoNbr (i : Fin 15) :
    fibrePoly phiTwo (ssJ i) = ∏ l, (X - C (ssJ (isoNbr i l))) := by
  obtain ⟨h2, h1, h0⟩ := ssJ_vieta i
  rw [fibrePoly_phiTwo_eq, Fin.prod_univ_three]
  exact cubic_eq_prod_of_vieta _ _ _ _ _ _ h2 h1 h0

/-- **`B₂(167)` is the `Φ₂`-correspondence on the supersingular `j`'s.** Over the field `𝔽₁₆₇[i]`, FLT's
`fibrePoly phiTwo (ssJ i) = ∏ⱼ (X − C (ssJ j)) ^ (brandt167 i j)`. -/
theorem fibrePoly_phiTwo_ssJ (i : Fin 15) :
    fibrePoly phiTwo (ssJ i) = ∏ j, (X - C (ssJ j)) ^ (brandt167 i j).toNat := by
  have hB : ∀ j, (brandt167 i j).toNat = (univ.filter fun l => isoNbr i l = j).card := fun j => by
    rw [brandt167_eq_card_isoNbr, Int.toNat_natCast]
  simp only [hB]
  rw [prod_pow_card_fiber, fibrePoly_phiTwo_ssJ_isoNbr]

/-- The root multiset of `∏ₗ (X − C (g l))` is the image multiset of `g`. -/
theorem roots_prod_X_sub_C_fun {K ι : Type*} [Field K] [Fintype ι] (g : ι → K) :
    (∏ l, (X - C (g l))).roots = univ.val.map g := by
  rw [show (∏ l, (X - C (g l))) = ((univ.val.map g).map fun a => X - C a).prod by
    rw [Finset.prod_eq_multiset_prod, Multiset.map_map]; rfl]
  exact roots_multiset_prod_X_sub_C _

/-- **The 2-isogenies of a supersingular curve mod 167 are counted by `B₂(167)`.** Let `W` be an elliptic curve over
`𝔽₁₆₇[i]` with `j(W) = ssJ i`, and `P` its three (distinct) points of order 2. Then for each `j`, the number of
Vélu quotients `W/⟨P l⟩` (FLT's `veluQuotient2`) with `j`-invariant `ssJ j` is `brandt167 i j`. -/
theorem veluQuotient2_j_count (i : Fin 15) (W : WeierstrassCurve F167) [W.IsElliptic]
    (hj : W.j = ssJ i) {ι : Type*} [Fintype ι] (hι : Fintype.card ι = 3) (P : ι → F167 × F167)
    (hP : Function.Injective P) (hPeq : ∀ l, W.toAffine.Equation (P l).1 (P l).2)
    (hPgy : ∀ l, W.veluGy (P l).1 (P l).2 = 0)
    (hΔ : ∀ l, (W.veluQuotient2 (P l).1 (P l).2).Δ ≠ 0) (j : Fin 15) :
    ((univ.filter fun l => @WeierstrassCurve.j F167 _ (W.veluQuotient2 (P l).1 (P l).2)
        ⟨isUnit_iff_ne_zero.mpr (hΔ l)⟩ = ssJ j).card : ℤ) = brandt167 i j := by
  have h := fibrePoly_phiTwo_j_eq_prod_veluQuotient2_j (by decide +kernel : (2 : F167) ≠ 0) W hι P hP
    hPeq hPgy hΔ
  rw [hj, fibrePoly_phiTwo_ssJ_isoNbr] at h
  have hr := congrArg (fun p => Multiset.count (ssJ j) (Polynomial.roots p)) h
  simp only [roots_prod_X_sub_C_fun, Multiset.count_map] at hr
  rw [brandt167_eq_card_isoNbr]
  have hL : ∀ l : Fin 3, (ssJ j = ssJ (isoNbr i l)) ↔ (isoNbr i l = j) := fun l =>
    ⟨fun e => (ssJ_injective e).symm, fun e => by rw [e]⟩
  simp only [hL] at hr
  rw [Finset.card, Finset.card, Finset.filter_val, Finset.filter_val, hr]
  simp only [eq_comm]

end RH.Thesis.FLT167
