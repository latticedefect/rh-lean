-- MOVED from intake/raw/plans_2026-12-12/von_koch/FFFrobenius.lean@b75b7a677 (whole file, raw).
import Mathlib

/-!
# The Frobenius on the points of `y² = f(x)`, and its fixed points

For `f ∈ F_p[x]` and a finite field `K` of characteristic `p`, the projective curve `y² = f(x)` with one point at infinity
(odd degree) has points `Option {(x, y) ∈ K² | y² = f(x)}` over `K`, and the `p`-Frobenius `(x, y) ↦ (x^p, y^p)` acts on
them (`frob`). When `#K = p^M` and `m ∣ M`, the points fixed by `frob^m` are exactly the points over `F_{p^m}`: their number
is `#{(x, y) ∈ F_{p^m}² | y² = f(x)} + 1`, counted over `GaloisField p m` (`natCard_fixed_frob_iterate`). This is the
identification `hfix` of `RH.FFVonKoch`, for every `m ∣ M`.
-/

set_option autoImplicit false

namespace RH.FFFrobenius

open Polynomial

variable (p : ℕ) [Fact p.Prime]

/-- The affine points of `y² = f(x)` over `L`, for `f ∈ F_p[x]`. -/
abbrev AffPts (L : Type) [Field L] [Algebra (ZMod p) L] (f : (ZMod p)[X]) : Type :=
  {xy : L × L // xy.2 ^ 2 = (f.map (algebraMap (ZMod p) L)).eval xy.1}

/-- The points of the projective curve `y² = f(x)` (odd degree: one point at infinity, `none`) over `K`. -/
abbrev Pts (K : Type) [Field K] [Algebra (ZMod p) K] (f : (ZMod p)[X]) : Type :=
  Option (AffPts p K f)

variable (K : Type) [Field K] [Fintype K] [CharP K p] [Algebra (ZMod p) K] (f : (ZMod p)[X])

set_option linter.unusedSectionVars false in
/-- The Frobenius `(x, y) ↦ (x^p, y^p)` keeps `y² = f(x)`, since `f` has coefficients in `F_p`. -/
theorem frob_mem (xy : AffPts p K f) :
    (xy.1.2 ^ p) ^ 2 = (f.map (algebraMap (ZMod p) K)).eval (xy.1.1 ^ p) := by
  have hc : (frobenius K p).comp (algebraMap (ZMod p) K) = algebraMap (ZMod p) K := by
    ext c
    simp [frobenius_def, ← map_pow, ZMod.pow_card]
  rw [← pow_mul, mul_comm, pow_mul, xy.2, eval_map, eval_map, ← frobenius_def,
    Polynomial.hom_eval₂, hc, frobenius_def]

/-- The `p`-Frobenius on the points of the curve over `K`, fixing the point at infinity. -/
def frob : Pts p K f → Pts p K f
  | none => none
  | some xy => some ⟨(xy.1.1 ^ p, xy.1.2 ^ p), frob_mem p K f xy⟩

/-- `frob^m` sends an affine point `(x, y)` to `(x^(p^m), y^(p^m))`: the iterate that `natCard_fixed_frob_iterate`
counts the fixed points of. -/
theorem frob_iterate_some (m : ℕ) (xy : AffPts p K f) :
    ∃ h, (frob p K f)^[m] (some xy) = some ⟨(xy.1.1 ^ p ^ m, xy.1.2 ^ p ^ m), h⟩ := by
  induction m with
  | zero => exact ⟨by simpa using xy.2, by simp⟩
  | succ m ih =>
    obtain ⟨h, e⟩ := ih
    refine ⟨?_, ?_⟩
    · rw [pow_succ p m, pow_mul, pow_mul]
      exact frob_mem p K f ⟨_, h⟩
    · rw [Function.iterate_succ_apply', e]
      simp only [frob, pow_succ p m, pow_mul]

/-- `frob^m` fixes the point at infinity. -/
theorem frob_iterate_none (m : ℕ) : (frob p K f)^[m] none = none := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply', ih]; rfl

/-- An affine point is fixed by `frob^m` iff both coordinates satisfy `z^(p^m) = z`. -/
theorem frob_iterate_some_eq_iff (m : ℕ) (xy : AffPts p K f) :
    (frob p K f)^[m] (some xy) = some xy ↔ xy.1.1 ^ p ^ m = xy.1.1 ∧ xy.1.2 ^ p ^ m = xy.1.2 := by
  obtain ⟨h, e⟩ := frob_iterate_some p K f m xy
  rw [e, Option.some_inj, Subtype.ext_iff, Prod.ext_iff]

omit [CharP K p] in
/-- For `#K = p^M` and `0 < m ∣ M`, `GaloisField p m` embeds in `K` over `F_p`: the copy of `F_{p^m}` in `K`. -/
theorem nonempty_galoisField_algHom (M : ℕ) (hK : Fintype.card K = p ^ M) (m : ℕ) (hm : 0 < m)
    (hmM : m ∣ M) : Nonempty (GaloisField p m →ₐ[ZMod p] K) := by
  apply FiniteField.nonempty_algHom_of_finrank_dvd
  have hfin : Module.finrank (ZMod p) K = M :=
    Nat.pow_right_injective (Fact.out : p.Prime).two_le
      (by simp only [FiniteField.pow_finrank_eq_card, hK])
  rw [GaloisField.finrank p hm.ne', hfin]
  exact hmM

omit [Fintype K] [CharP K p] in
/-- For an embedding `ι` of `GaloisField p m` in `K` (`0 < m`), `z ∈ K` satisfies `z^(p^m) = z` iff `z` is in the image
of `ι`: the fixed coordinates of `frob^m` are the `F_{p^m}`-coordinates. -/
theorem pow_eq_self_iff_mem_range (m : ℕ) (hm : 0 < m) (ι : GaloisField p m →ₐ[ZMod p] K) (z : K) :
    z ^ p ^ m = z ↔ z ∈ Set.range ι := by
  classical
  let _ := Fintype.ofFinite (GaloisField p m)
  have hcard : Fintype.card (GaloisField p m) = p ^ m := by
    rw [Fintype.card_eq_nat_card, GaloisField.card p m hm.ne']
  have hpow : ∀ w : GaloisField p m, w ^ p ^ m = w := fun w => by
    rw [← hcard]; exact FiniteField.pow_card w
  have hinj : Function.Injective ι := ι.toRingHom.injective
  have hne : (X ^ p ^ m - X : K[X]) ≠ 0 :=
    FiniteField.X_pow_card_pow_sub_X_ne_zero K hm.ne' (Fact.out : p.Prime).one_lt
  have hmem : ∀ z : K, z ∈ (X ^ p ^ m - X : K[X]).roots.toFinset ↔ z ^ p ^ m = z := fun z => by
    rw [Multiset.mem_toFinset, mem_roots hne]
    simp [sub_eq_zero]
  constructor
  · intro hz
    have hsub : Finset.univ.image ι ⊆ (X ^ p ^ m - X : K[X]).roots.toFinset := by
      intro w hw
      obtain ⟨v, -, rfl⟩ := Finset.mem_image.mp hw
      rw [hmem, ← map_pow, hpow]
    have hle : (X ^ p ^ m - X : K[X]).roots.toFinset.card ≤ (Finset.univ.image ι).card := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, hcard]
      calc _ ≤ Multiset.card (X ^ p ^ m - X : K[X]).roots := Multiset.toFinset_card_le _
        _ ≤ (X ^ p ^ m - X : K[X]).natDegree := card_roots' _
        _ = p ^ m := FiniteField.X_pow_card_pow_sub_X_natDegree_eq K hm.ne' (Fact.out : p.Prime).one_lt
    have heq := Finset.eq_of_subset_of_card_le hsub hle
    have : z ∈ Finset.univ.image ι := by rw [heq, hmem]; exact hz
    obtain ⟨v, -, hv⟩ := Finset.mem_image.mp this
    exact ⟨v, hv⟩
  · rintro ⟨w, rfl⟩
    rw [← map_pow, hpow]

omit [Fintype K] [CharP K p] in
/-- An `F_p`-algebra map commutes with evaluating `f ∈ F_p[x]`: it carries points of `y² = f(x)` to points. -/
theorem algHom_eval_map {L : Type} [Field L] [Algebra (ZMod p) L] (ι : L →ₐ[ZMod p] K) (a : L) :
    ι ((f.map (algebraMap (ZMod p) L)).eval a) = (f.map (algebraMap (ZMod p) K)).eval (ι a) := by
  rw [eval_map_algebraMap, eval_map_algebraMap, aeval_algHom_apply]

/-- **The fixed points of `frob^m` are the points over `F_{p^m}`.** For `#K = p^M` and `m ∣ M`, `m ≥ 1`. -/
theorem natCard_fixed_frob_iterate (M : ℕ) (hK : Fintype.card K = p ^ M) (m : ℕ) (hm : 0 < m)
    (hmM : m ∣ M) :
    Nat.card {P : Pts p K f // (frob p K f)^[m] P = P} = Nat.card (AffPts p (GaloisField p m) f) + 1 := by
  obtain ⟨ι⟩ := nonempty_galoisField_algHom p K M hK m hm hmM
  have hinj : Function.Injective ι := ι.toRingHom.injective
  let Q : AffPts p K f → Prop := fun xy => xy.1.1 ^ p ^ m = xy.1.1 ∧ xy.1.2 ^ p ^ m = xy.1.2
  let e1 : {P : Pts p K f // (frob p K f)^[m] P = P} ≃ Option {xy : AffPts p K f // Q xy} :=
    { toFun := fun P => match P with
        | ⟨none, _⟩ => none
        | ⟨some xy, h⟩ => some ⟨xy, (frob_iterate_some_eq_iff p K f m xy).mp h⟩
      invFun := fun o => match o with
        | none => ⟨none, frob_iterate_none p K f m⟩
        | some xy => ⟨some xy.1, (frob_iterate_some_eq_iff p K f m xy.1).mpr xy.2⟩
      left_inv := by rintro ⟨_ | xy, h⟩ <;> rfl
      right_inv := by rintro (_ | ⟨xy, h⟩) <;> rfl }
  let g : AffPts p (GaloisField p m) f → {xy : AffPts p K f // Q xy} := fun ab =>
    ⟨⟨(ι ab.1.1, ι ab.1.2), by
        simp only
        rw [← map_pow, ab.2, algHom_eval_map]⟩,
      (pow_eq_self_iff_mem_range p K m hm ι _).mpr ⟨_, rfl⟩,
      (pow_eq_self_iff_mem_range p K m hm ι _).mpr ⟨_, rfl⟩⟩
  have hg : Function.Bijective g := by
    constructor
    · rintro ⟨⟨a, b⟩, hab⟩ ⟨⟨c, d⟩, hcd⟩ h
      simp only [g, Subtype.mk.injEq, Prod.mk.injEq] at h
      exact Subtype.ext (Prod.ext (hinj h.1) (hinj h.2))
    · rintro ⟨⟨⟨x, y⟩, hxy⟩, hx, hy⟩
      obtain ⟨a, rfl⟩ := (pow_eq_self_iff_mem_range p K m hm ι x).mp hx
      obtain ⟨b, rfl⟩ := (pow_eq_self_iff_mem_range p K m hm ι y).mp hy
      have hab : b ^ 2 = (f.map (algebraMap (ZMod p) (GaloisField p m))).eval a := by
        apply hinj
        rw [map_pow, algHom_eval_map]
        exact hxy
      exact ⟨⟨(a, b), hab⟩, rfl⟩
  rw [Nat.card_congr e1, Finite.card_option, Nat.card_congr (Equiv.ofBijective g hg).symm]

end RH.FFFrobenius
