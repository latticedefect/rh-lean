-- MOVED from intake/raw/plans_2026-12-12/von_koch/FFWire.lean@b75b7a677 (whole file, raw).
import Vendor.Whole.Dec12.VonKoch.FFFrobenius
import Vendor.Whole.Dec12.VonKoch.FFCurves

/-!
# `y² = f(x)` over `F_p`: `hfix` closed, the `lcm` bound with no hypothesis, Lefschetz from one model bridge

For `f ∈ F_p[x]` of odd degree `d ≥ 3`, `hypCount p f m = #{(x, y) ∈ F_{p^m}² | y² = f(x)} + 1` counts the projective
points over `F_{p^m}`.
* `fixCount_frob`: on the points over any `K` with `#K = p^M`, the Frobenius `frob` has exactly `hypCount p f m` points
  fixed by `frob^m`, for every `m ∣ M` (`RH.FFFrobenius.natCard_fixed_frob_iterate`): the `hfix` of `RH.FFVonKoch`, closed.
* `hyperelliptic_lcmDeg_bound`: the degree of the `lcm` of the effective divisors of degree `≤ n` of the Frobenius system
  over any `K` that sees `F_{p^m}` for all `m ≤ n` is `Σ_{m ≤ n} (p^m + 1) + O(p^{n/2})`, one constant for all `n`, from
  the record's Stepanov theorem; no hypothesis left.
* `HyperellipticModel`: a curve `F/F_p` in the record's sense whose point counts are `hypCount p f`. Given it, Lefschetz for
  the concrete counts follows from the record's `L`-polynomial (`lefschetz_hyperelliptic`), and every Frobenius eigenvalue
  is on the light cone, from Stepanov through the `lcm` (`lightCone_hyperelliptic`). The model itself (the function field
  `F_p(x)[y]/(y² − f)` as a curve, its places matched to the points) is not in the record and is not built here.
-/

set_option autoImplicit false

namespace RH.FFWire

open Finset Polynomial RH.FFVonKoch RH.FFFrobenius

variable (p : ℕ) [Fact p.Prime]

/-- The projective points of `y² = f(x)` (odd degree: one point at infinity) over `F_{p^m}`. -/
noncomputable def hypCount (f : (ZMod p)[X]) (m : ℕ) : ℕ := Nat.card (AffPts p (GaloisField p m) f) + 1

/-- **`hfix`, closed.** The points of `y² = f(x)` over `K`, `#K = p^M`, fixed by the `m`-th power of the Frobenius, for
`m ∣ M`, number `hypCount p f m`. -/
theorem fixCount_frob (K : Type) [Field K] [Fintype K] [DecidableEq K] [CharP K p] [Algebra (ZMod p) K]
    (f : (ZMod p)[X]) (M : ℕ) (hK : Fintype.card K = p ^ M) (m : ℕ) (hm : 0 < m) (hmM : m ∣ M) :
    fixCount (frob p K f) m = hypCount p f m := by
  rw [hypCount, ← natCard_fixed_frob_iterate p K f M hK m hm hmM, fixCount, Nat.card_eq_fintype_card,
    Fintype.card_subtype]

/-- **The `lcm` bound for `y² = f(x)`, no hypothesis left.** One constant `C` for all `n`: for any finite field `K` with
`#K = p^M` and every `m ≤ n` dividing `M`, the `lcm` of the effective divisors of degree `≤ n` of the curve's Frobenius
system over `K` has degree `Σ_{m ≤ n} (p^m + 1) + O(p^{n/2})`. -/
theorem hyperelliptic_lcmDeg_bound (f : (ZMod p)[X]) (hd3 : 3 ≤ f.natDegree) (hodd : Odd f.natDegree) :
    ∃ C : ℝ, ∀ n, 1 ≤ n → ∀ (K : Type) [Field K] [Fintype K] [DecidableEq K] [CharP K p] [Algebra (ZMod p) K]
      (M : ℕ), Fintype.card K = p ^ M → (∀ m ∈ Icc 1 n, m ∣ M) →
      ‖(lcmDeg (frob p K f) n : ℂ) - ∑ m ∈ Icc 1 n, (((p : ℝ) : ℂ) ^ m + 1)‖ ≤ C * Real.sqrt p ^ n := by
  classical
  let _ : ∀ m, Fintype (GaloisField p m) := fun m => Fintype.ofFinite _
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hcard : ∀ m, 1 ≤ m → Fintype.card (GaloisField p m) = p ^ m := by
    intro m hm
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card p m (by omega)
  have hdeg : ∀ m, 1 ≤ m → (f.map (algebraMap (ZMod p) (GaloisField p m))).natDegree = f.natDegree :=
    fun m _ => natDegree_map _
  obtain ⟨C, hC⟩ := lcmDeg_bound_of_stepanov p f.natDegree hp2 hd3 hodd (fun m => GaloisField p m) hcard
    (fun m => f.map (algebraMap (ZMod p) (GaloisField p m))) hdeg
  refine ⟨C, fun n hn K _ _ _ _ _ M hK hM => hC n hn (Pts p K f) (frob p K f) fun m hm => ?_⟩
  have hm1 : 0 < m := (mem_Icc.1 hm).1
  rw [fixCount_frob p K f M hK m hm1 (hM m hm), hypCount, affCount, Nat.card_eq_fintype_card]

/-- The model bridge, not built: a curve `F/F_p` in the record's sense whose points over `F_{p^m}` are those of
`y² = f(x)`. -/
def HyperellipticModel (f : (ZMod p)[X]) : Prop :=
  ∃ (F : Type) (_ : Field F) (_ : Algebra (ZMod p) F) (_ : AlgebraicCurve.IsCurveOver (ZMod p) F)
    (_ : Algebra.EssFiniteType (ZMod p) F),
    AlgebraicCurve.ConstantsAreBase (ZMod p) F ∧ ∀ m, 1 ≤ m → RH.FFCurves.pointCount (ZMod p) F m = hypCount p f m

/-- **Lefschetz for `y² = f(x)`, from the model bridge and the record's `L`-polynomial.** -/
theorem lefschetz_hyperelliptic (f : (ZMod p)[X]) (h : HyperellipticModel p f) :
    ∃ (g : ℕ) (S : Multiset ℂ), LefschetzMS p (hypCount p f) g S := by
  obtain ⟨F, _, _, _, _, hC, hN⟩ := h
  obtain ⟨S, hcard, hprod, hS⟩ := RH.FFCurves.lefschetz (ZMod p) F hC
  refine ⟨AlgebraicCurve.genusFF (ZMod p) F, S, hcard, ?_, fun m hm => ?_⟩
  · rw [hprod, Nat.card_zmod]
  · rw [← hN m hm, hS m hm, Nat.card_zmod]

/-- **Weil for `y² = f(x)` through the `lcm`.** Given the model bridge, every Frobenius eigenvalue of the curve is on the
light cone `|α| = √p`, from the record's Stepanov theorem via von Koch's criterion. -/
theorem lightCone_hyperelliptic (f : (ZMod p)[X]) (hd3 : 3 ≤ f.natDegree) (hodd : Odd f.natDegree)
    (h : HyperellipticModel p f) :
    ∃ (g : ℕ) (S : Multiset ℂ), LefschetzMS p (hypCount p f) g S ∧ ∀ α ∈ S, ‖α‖ = Real.sqrt p := by
  classical
  obtain ⟨g, S, hL⟩ := lefschetz_hyperelliptic p f h
  let _ : ∀ m, Fintype (GaloisField p m) := fun m => Fintype.ofFinite _
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hcard : ∀ m, 1 ≤ m → Fintype.card (GaloisField p m) = p ^ m := by
    intro m hm
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card p m (by omega)
  have hcount : hypCount p f = fun m => affCount (f.map (algebraMap (ZMod p) (GaloisField p m))) + 1 := by
    funext m
    rw [hypCount, affCount, Nat.card_eq_fintype_card]
  refine ⟨g, S, hL, ?_⟩
  rw [hcount] at hL
  exact lightConeMS_of_stepanov p f.natDegree hp2 hd3 hodd (fun m => GaloisField p m) hcard
    (fun m => f.map (algebraMap (ZMod p) (GaloisField p m))) (fun m _ => natDegree_map _) hL

end RH.FFWire
