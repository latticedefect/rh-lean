-- MOVED from intake/raw/plans_2026-11-07/weil_positivity/HasseElliptic.lean@b75b7a677 (whole file, raw).
import Vendor.FLT.Definitions.Def_DualIsogenyAPI
import Vendor.FLT.Definitions.Def_WeierstrassCurve_RationalEnd
import Vendor.FLT.Theorems.Thm_WeierstrassCurve_exists_mem_rationalHomSet_isDualPair_and_add_eq_smul_id
import Vendor.FLT.Theorems.Thm_WeierstrassCurve_mem_rationalEndSubring_iff_mem_rationalHomSet
import Vendor.FLT.Theorems.Thm_WeierstrassCurve_card_torsion_of_isAlgClosed
import Vendor.FLT.Theorems.Thm_WeierstrassCurve_surjective_of_mem_rationalHomSet
import Vendor.FLT.Theorems.Thm_WeierstrassCurve_add_mem_rationalHomSet
import Vendor.FLT.P2M.Sol.S_WeierstrassCurve_dualIsogenyExistence_rationalEndSubring
import Mathlib

/-!
Scratch (work_weil/pos): the positivity of the degree form in genus one, from Vendor/FLT.

For an elliptic curve `W` over a field `F` and an algebraically closed `F`-algebra `k`, every
endomorphism `φ` of `W(k)` in FLT's `rationalHomSet` is either an integer, or carries a
`DualEndData` (dual `φ'` rational, `φ + φ' = t`, `φ φ' = φ' φ = n`) with `t² < 4 n`.  In both cases
there is a `DualEndData` with `t² ≤ 4 n`, `0 ≤ n`; for the `q`-power Frobenius this is
`|t| ≤ 2 √n`, the Weil step in genus one.  The positivity used is FLT's: every nonzero rational
endomorphism has a rational dual with positive norm
(`exists_mem_rationalHomSet_isDualPair_and_add_eq_smul_id`), applied to `-t + 2 φ`.

Section `Degree` uses FLT's `x`-degree `d` (internal to the dual-existence solution file): `d π = q`,
so the Frobenius `DualEndData` of norm `q` and trace `t = d (1 + π) - 1 - q` has `t² ≤ 4 q`, i.e.
`|d (1 - π) - q - 1| ≤ 2 √q`.  The point-count form needs `#Fix(π) = d (1 - π)` (not proved here).
-/

namespace WeilPos

open AddMonoid.End

section Abstract

variable {A : Type*} [AddCommGroup A] {φ : AddMonoid.End A}

/-- The norm of `-t + 2 φ` is `4 n - t²`. -/
theorem norm_intLinComb_neg_trace_two (D : DualEndData φ) :
    (D.intLinComb (-D.trace) 2).norm = 4 * D.norm - D.trace ^ 2 := by
  simp only [DualEndData.intLinComb_norm]; ring

/-- `t² ≤ 4 n` is `|t| ≤ 2 √n`. -/
theorem abs_le_two_sqrt_of_sq_le {t n : ℤ} (h : t ^ 2 ≤ 4 * n) :
    |(t : ℝ)| ≤ 2 * Real.sqrt n := by
  have h' : (t : ℝ) ^ 2 ≤ 4 * (n : ℝ) := by exact_mod_cast h
  rw [show (2 : ℝ) * Real.sqrt n = Real.sqrt (4 * n) by
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), show Real.sqrt 4 = 2 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]]]
  exact Real.abs_le_sqrt h'

/-- Two `DualEndData` of the same `φ` satisfy `(t - t') φ = n - n'`. -/
theorem trace_sub_mul_eq (D D' : DualEndData φ) :
    ((D.trace - D'.trace : ℤ) : AddMonoid.End A) * φ = ((D.norm - D'.norm : ℤ) : AddMonoid.End A) := by
  have h1 : D.dual - D'.dual = ((D.trace - D'.trace : ℤ) : AddMonoid.End A) := by
    rw [D.dual_eq, D'.dual_eq]; push_cast; abel
  have h2 : φ * (D.dual - D'.dual) = ((D.norm - D'.norm : ℤ) : AddMonoid.End A) := by
    rw [mul_sub, D.mul_dual, D'.mul_dual]; push_cast; rfl
  rw [← h1, ← h2, h1]
  exact ((Int.cast_commute _ φ).eq)

/-- If no nonzero integer multiple of `φ` is an integer and the integers act faithfully, all
`DualEndData` of `φ` have the same trace and norm. -/
theorem trace_norm_unique
    (hfaith : ∀ c : ℤ, ((c : AddMonoid.End A) = 0) → c = 0)
    (hirr : ∀ e c : ℤ, e ≠ 0 → (e : AddMonoid.End A) * φ ≠ (c : AddMonoid.End A))
    (D D' : DualEndData φ) : D.trace = D'.trace ∧ D.norm = D'.norm := by
  have h := trace_sub_mul_eq D D'
  by_cases hs : D.trace - D'.trace = 0
  · refine ⟨by linarith, ?_⟩
    rw [hs, Int.cast_zero, zero_mul] at h
    have := hfaith _ h.symm
    linarith
  · exact absurd h (hirr _ _ hs)

/-- A dual pair `φ σ` of norm `n` with `φ + σ = t` is a `DualEndData`. -/
def dualEndDataOfPair {σ : AddMonoid.End A} {t n : ℤ} (hp : AddMonoidHom.IsDualPair φ σ n)
    (hs : φ + σ = t • AddMonoidHom.id A) : DualEndData φ where
  dual := σ
  trace := t
  norm := n
  add_dual := by
    rw [hs]; ext a
    rw [AddMonoid.End.intCast_apply]; rfl
  mul_dual := by
    ext a
    rw [AddMonoid.End.intCast_apply]; exact hp.comp_right a
  dual_mul := by
    ext a
    rw [AddMonoid.End.intCast_apply]; exact hp.comp_left a

/-- An integer root of a monic quadratic: if `c (e t - c) = e² n` with `e ≠ 0`, then `e ∣ c`. -/
theorem dvd_of_quadratic {e c t n : ℤ} (he : e ≠ 0) (h : c * (e * t - c) = e ^ 2 * n) : e ∣ c := by
  open Polynomial in
  have hmon : (X ^ 2 - C t * X + C n : ℤ[X]).Monic := by monicity!
  have he' : (e : ℚ) ≠ 0 := by exact_mod_cast he
  open Polynomial in
  have hroot : aeval ((c : ℚ) / e) (X ^ 2 - C t * X + C n : ℤ[X]) = 0 := by
    have hq : (c : ℚ) * (e * t - c) = e ^ 2 * n := by exact_mod_cast h
    simp only [map_add, map_sub, map_pow, aeval_X, map_mul, eq_intCast, map_intCast]
    field_simp
    linear_combination -hq
  obtain ⟨r, hr, -⟩ := exists_integer_of_is_root_of_monic hmon hroot
  refine ⟨r, ?_⟩
  rw [algebraMap_int_eq, eq_intCast] at hr
  have : (c : ℚ) = e * r := by rw [← hr]; field_simp
  exact_mod_cast this

end Abstract

section Elliptic

open WeierstrassCurve

variable {F : Type*} [Field F] (k : Type*) [Field k] [Algebra F k] [IsAlgClosed k] [DecidableEq k]
  (W : WeierstrassCurve F) [W.IsElliptic]

/-- The integers act faithfully on `W(k)`: a nonzero integer moves some point. -/
theorem exists_zsmul_ne_zero {e : ℤ} (he : e ≠ 0) :
    ∃ P : (W.baseChange k).toAffine.Point, e • P ≠ 0 := by
  -- a prime `ℓ` larger than `|e|` and than the characteristic
  obtain ⟨ℓ, hge, hℓ⟩ := Nat.exists_infinite_primes (e.natAbs + ringChar k + 1)
  have hℓk : (ℓ : k) ≠ 0 := by
    intro h0
    rw [ringChar.spec] at h0
    rcases (Nat.dvd_prime hℓ).1 h0 with h1 | h1
    · exact CharP.ringChar_ne_one h1
    · omega
  -- `W(k)[ℓ]` has `ℓ²` elements, so a nonzero `ℓ`-torsion point
  have hcard := W.card_torsion_of_isAlgClosed (K := k) hℓk
  have hfin : Finite (Submodule.torsionBy ℤ (W.baseChange k).toAffine.Point (ℓ : ℤ)) :=
    Nat.finite_of_card_ne_zero (by rw [hcard]; exact pow_ne_zero _ hℓ.ne_zero)
  have hnt : Nontrivial (Submodule.torsionBy ℤ (W.baseChange k).toAffine.Point (ℓ : ℤ)) := by
    rw [← Finite.one_lt_card_iff_nontrivial, hcard]; nlinarith [hℓ.two_le]
  obtain ⟨⟨P, hP⟩, hP0⟩ :=
    exists_ne (0 : Submodule.torsionBy ℤ (W.baseChange k).toAffine.Point (ℓ : ℤ))
  refine ⟨P, fun heP => hP0 ?_⟩
  rw [Submodule.mem_torsionBy_iff] at hP
  -- `e` and `ℓ` are coprime, so `e P = ℓ P = 0` forces `P = 0`
  have hcop : IsCoprime e (ℓ : ℤ) := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    have : Nat.Coprime e.natAbs ℓ := Nat.coprime_comm.1 ((Nat.Prime.coprime_iff_not_dvd hℓ).2
      fun hd => by have := Nat.le_of_dvd (Int.natAbs_pos.2 he) hd; omega)
    simpa [Int.gcd] using this
  obtain ⟨u, v, huv⟩ := hcop
  have hP' : P = 0 := by
    calc P = (u * e + v * ℓ) • P := by rw [huv, one_smul]
      _ = u • (e • P) + v • ((ℓ : ℤ) • P) := by rw [add_smul, mul_smul, mul_smul]
      _ = 0 := by rw [heP, hP, smul_zero, smul_zero, add_zero]
  exact Subtype.ext hP'

theorem intCast_ne_zero {e : ℤ} (he : e ≠ 0) :
    (e : AddMonoid.End (W.baseChange k).toAffine.Point) ≠ 0 := by
  intro h
  obtain ⟨P, hP⟩ := exists_zsmul_ne_zero k W he
  apply hP
  rw [← AddMonoid.End.intCast_apply, h]; rfl

theorem intCast_faithful (c : ℤ) (h : (c : AddMonoid.End (W.baseChange k).toAffine.Point) = 0) :
    c = 0 := by
  by_contra hc; exact intCast_ne_zero k W hc h

theorem intCast_mem_rationalHomSet (m : ℤ) :
    (m : AddMonoid.End (W.baseChange k).toAffine.Point) ∈ rationalHomSet k W W :=
  (mem_rationalEndSubring_iff_mem_rationalHomSet k W _).1 (intCast_mem _ m)

/-- `W(k)` is divisible: multiplication by a nonzero integer is surjective. -/
theorem zsmul_surjective {e : ℤ} (he : e ≠ 0) :
    Function.Surjective (fun P : (W.baseChange k).toAffine.Point => e • P) := by
  intro P
  obtain ⟨Q, hQ⟩ := surjective_of_mem_rationalHomSet k (intCast_mem_rationalHomSet k W e)
    (intCast_ne_zero k W he) P
  exact ⟨Q, (AddMonoid.End.intCast_apply e Q).symm.trans hQ⟩

/-- On a divisible group, `e φ = e r` with `e ≠ 0` forces `φ = r`. -/
theorem eq_intCast_of_mul_eq {φ : AddMonoid.End (W.baseChange k).toAffine.Point} {e r : ℤ}
    (he : e ≠ 0) (h : (e : AddMonoid.End _) * φ = ((e * r : ℤ) : AddMonoid.End _)) :
    φ = (r : AddMonoid.End _) := by
  ext P
  obtain ⟨Q, rfl⟩ := zsmul_surjective k W he P
  have h1 := DFunLike.congr_fun h Q
  change (e : AddMonoid.End _) (φ Q) = _ at h1
  rw [AddMonoid.End.intCast_apply, AddMonoid.End.intCast_apply] at h1
  show φ (e • Q) = (r : AddMonoid.End _) (e • Q)
  rw [map_zsmul, h1, AddMonoid.End.intCast_apply, smul_comm, mul_smul]

/-- A rational endomorphism with a nonzero integer multiple equal to an integer is an integer:
`e φ = c` makes `c / e` a root of `X² - t X + n`, so `e ∣ c`, and `W(k)` is divisible. -/
theorem exists_eq_intCast_of_mul_eq
    {φ : AddMonoid.End (W.baseChange k).toAffine.Point} (hφ : φ ∈ rationalHomSet k W W)
    {e c : ℤ} (he : e ≠ 0) (hec : (e : AddMonoid.End _) * φ = (c : AddMonoid.End _)) :
    ∃ r : ℤ, φ = r := by
  by_cases h0 : φ = 0
  · exact ⟨0, by rw [h0, Int.cast_zero]⟩
  obtain ⟨σ, -, t, n, -, hp, hs⟩ :=
    exists_mem_rationalHomSet_isDualPair_and_add_eq_smul_id k W hφ h0
  let D : DualEndData φ := dualEndDataOfPair hp hs
  let σE : AddMonoid.End (W.baseChange k).toAffine.Point := σ
  have hσt : σE = (t : AddMonoid.End _) - φ := D.dual_eq
  have hmul : φ * σE = (n : AddMonoid.End _) := D.mul_dual
  have h1 : (e : AddMonoid.End _) * σE = ((e * t - c : ℤ) : AddMonoid.End _) := by
    rw [hσt, mul_sub, hec, ← Int.cast_mul, ← Int.cast_sub]
  have hcomm : φ * (e : AddMonoid.End _) = (e : AddMonoid.End _) * φ :=
    (Int.cast_commute e φ).eq.symm
  have key : ((c * (e * t - c) : ℤ) : AddMonoid.End (W.baseChange k).toAffine.Point) =
      ((e ^ 2 * n : ℤ) : AddMonoid.End _) := by
    calc ((c * (e * t - c) : ℤ) : AddMonoid.End (W.baseChange k).toAffine.Point)
        = ((e : AddMonoid.End _) * φ) * ((e : AddMonoid.End _) * σE) := by
          rw [hec, h1, Int.cast_mul]
      _ = (e : AddMonoid.End _) * ((e : AddMonoid.End _) * (φ * σE)) := by
          rw [mul_assoc, ← mul_assoc φ, hcomm, mul_assoc]
      _ = ((e ^ 2 * n : ℤ) : AddMonoid.End _) := by
          rw [hmul, ← mul_assoc, ← Int.cast_mul, ← Int.cast_mul, sq]
  have key' : c * (e * t - c) = e ^ 2 * n := by
    have := intCast_faithful k W (c * (e * t - c) - e ^ 2 * n) (by rw [Int.cast_sub, key, sub_self])
    linarith
  obtain ⟨r, hr⟩ := dvd_of_quadratic he key'
  exact ⟨r, eq_intCast_of_mul_eq k W he (by rw [hec, hr])⟩

/-- **Genus-one positivity, strict form.**  If no nonzero integer multiple of the rational
endomorphism `φ` is an integer, then every `DualEndData` of `φ` has `t² < 4 n`: the norm of
`-t + 2 φ` is `4 n - t²`, and it equals the positive norm FLT attaches to `-t + 2 φ`. -/
theorem trace_sq_lt_four_norm_of_irrational
    {φ : AddMonoid.End (W.baseChange k).toAffine.Point} (hφ : φ ∈ rationalHomSet k W W)
    (hirr : ∀ e c : ℤ, e ≠ 0 → (e : AddMonoid.End _) * φ ≠ (c : AddMonoid.End _))
    (D : DualEndData φ) : D.trace ^ 2 < 4 * D.norm := by
  have hψmem : ((-D.trace : ℤ) : AddMonoid.End (W.baseChange k).toAffine.Point) +
      ((2 : ℤ) : AddMonoid.End _) * φ ∈ rationalHomSet k W W := by
    have h2 : ((2 : ℤ) : AddMonoid.End (W.baseChange k).toAffine.Point) * φ = φ + φ := by
      rw [Int.cast_two, two_mul]
    rw [h2]
    exact add_mem_rationalHomSet k W W (intCast_mem_rationalHomSet k W _)
      (add_mem_rationalHomSet k W W hφ hφ)
  have hirrψ : ∀ e c : ℤ, e ≠ 0 → (e : AddMonoid.End (W.baseChange k).toAffine.Point) *
      (((-D.trace : ℤ) : AddMonoid.End _) + ((2 : ℤ) : AddMonoid.End _) * φ) ≠
        (c : AddMonoid.End _) := by
    intro e c he h
    apply hirr (e * 2) (c - e * (-D.trace)) (mul_ne_zero he two_ne_zero)
    rw [mul_add, ← mul_assoc, ← Int.cast_mul, ← Int.cast_mul] at h
    rw [Int.cast_sub, ← h]
    abel
  have hψ0 : ((-D.trace : ℤ) : AddMonoid.End (W.baseChange k).toAffine.Point) +
      ((2 : ℤ) : AddMonoid.End _) * φ ≠ 0 := by
    intro h; apply hirrψ 1 0 one_ne_zero; rw [h, mul_zero, Int.cast_zero]
  obtain ⟨σ', -, t', n', hn', hp', hs'⟩ :=
    exists_mem_rationalHomSet_isDualPair_and_add_eq_smul_id k W hψmem hψ0
  have huniq := trace_norm_unique (intCast_faithful k W) hirrψ (D.intLinComb (-D.trace) 2)
    (dualEndDataOfPair hp' hs')
  have hnorm := huniq.2
  rw [norm_intLinComb_neg_trace_two] at hnorm
  change 4 * D.norm - D.trace ^ 2 = n' at hnorm
  linarith

/-- **Genus-one positivity (dichotomy).**  A rational endomorphism of `W(k)` is an integer, or it
has a `DualEndData` with rational dual and every `DualEndData` of it has `t² < 4 n`. -/
theorem eq_intCast_or_trace_sq_lt
    {φ : AddMonoid.End (W.baseChange k).toAffine.Point} (hφ : φ ∈ rationalHomSet k W W) :
    (∃ r : ℤ, φ = r) ∨
      ((∃ D : DualEndData φ, D.dual ∈ rationalHomSet k W W) ∧
        ∀ D : DualEndData φ, D.trace ^ 2 < 4 * D.norm) := by
  by_cases hrat : ∃ e c : ℤ, e ≠ 0 ∧ (e : AddMonoid.End _) * φ = (c : AddMonoid.End _)
  · obtain ⟨e, c, he, hec⟩ := hrat
    exact Or.inl (exists_eq_intCast_of_mul_eq k W hφ he hec)
  · push Not at hrat
    have h0 : φ ≠ 0 := by
      intro h; apply hrat 1 0 one_ne_zero; rw [h, mul_zero, Int.cast_zero]
    obtain ⟨σ, hσ, t, n, -, hp, hs⟩ :=
      exists_mem_rationalHomSet_isDualPair_and_add_eq_smul_id k W hφ h0
    exact Or.inr ⟨⟨dualEndDataOfPair hp hs, hσ⟩,
      trace_sq_lt_four_norm_of_irrational k W hφ hrat⟩

/-- **Genus-one positivity.**  Every rational endomorphism of `W(k)` has a `DualEndData` with
rational dual, `0 ≤ n` and `t² ≤ 4 n`. -/
theorem exists_dualEndData_trace_sq_le
    {φ : AddMonoid.End (W.baseChange k).toAffine.Point} (hφ : φ ∈ rationalHomSet k W W) :
    ∃ D : DualEndData φ, D.dual ∈ rationalHomSet k W W ∧ 0 ≤ D.norm ∧ D.trace ^ 2 ≤ 4 * D.norm := by
  rcases eq_intCast_or_trace_sq_lt k W hφ with ⟨r, rfl⟩ | ⟨⟨D, hD⟩, hlt⟩
  · exact ⟨dualEndData_intCast r, intCast_mem_rationalHomSet k W r, sq_nonneg r,
      by simp only [dualEndData_intCast_trace, dualEndData_intCast_norm]; ring_nf; rfl⟩
  · exact ⟨D, hD, by nlinarith [sq_nonneg D.trace, hlt D], (hlt D).le⟩

end Elliptic

section Frobenius

open WeierstrassCurve

variable {F : Type*} [Field F] [Fintype F] (k : Type*) [Field k] [Algebra F k] [IsAlgClosed k]
  [DecidableEq k] (W : WeierstrassCurve F) [W.IsElliptic]

/-- The `q`-power Frobenius `(x, y) ↦ (x ^ q, y ^ q)` on `W(k)`, `q = #F`. -/
noncomputable def frobeniusPoint : AddMonoid.End (W.baseChange k).toAffine.Point :=
  Affine.Point.map (W' := W) (FiniteField.frobeniusAlgHom F k)

omit [IsAlgClosed k] [W.IsElliptic] in
theorem frobeniusPoint_mem_rationalHomSet : frobeniusPoint k W ∈ rationalHomSet k W W :=
  Or.inr (isRationallyRepresented_map_of_pow k W _ (Fintype.card F) (fun _ => rfl))

/-- **The Weil step for the Frobenius of an elliptic curve over a finite field.**  The `q`-power
Frobenius `π` of `W(k)` has a `DualEndData` (rational dual `π'`, `π + π' = t`, `π π' = π' π = n`)
with `0 ≤ n` and `|t| ≤ 2 √n`. -/
theorem frobenius_abs_trace_le :
    ∃ D : DualEndData (frobeniusPoint k W), D.dual ∈ rationalHomSet k W W ∧ 0 ≤ D.norm ∧
      |(D.trace : ℝ)| ≤ 2 * Real.sqrt D.norm := by
  obtain ⟨D, hD, hn, hle⟩ :=
    exists_dualEndData_trace_sq_le k W (frobeniusPoint_mem_rationalHomSet k W)
  exact ⟨D, hD, hn, abs_le_two_sqrt_of_sq_le hle⟩

/-- **Hasse's inequality from `deg π = q`.**  A `DualEndData` of the Frobenius with norm `q`, whose
dual is `π` itself in case `π` is an integer, has `t² ≤ 4 q`. -/
theorem trace_sq_le_four_card_of_norm_eq (D : DualEndData (frobeniusPoint k W))
    (hnorm : D.norm = Fintype.card F)
    (hcanon : (∃ r : ℤ, frobeniusPoint k W = r) → D.dual = frobeniusPoint k W) :
    D.trace ^ 2 ≤ 4 * Fintype.card F := by
  rcases eq_intCast_or_trace_sq_lt k W (frobeniusPoint_mem_rationalHomSet k W) with
    ⟨r, hr⟩ | ⟨-, hlt⟩
  · have hd := hcanon ⟨r, hr⟩
    have e1 : (D.trace : AddMonoid.End (W.baseChange k).toAffine.Point) =
        (r : AddMonoid.End _) + (r : AddMonoid.End _) := by
      rw [← D.add_dual, hd, hr]
    have e2 : (D.norm : AddMonoid.End (W.baseChange k).toAffine.Point) =
        ((r * r : ℤ) : AddMonoid.End _) := by
      rw [← D.mul_dual, hd, hr, Int.cast_mul]
    have ht := intCast_faithful k W (D.trace - (r + r)) (by rw [Int.cast_sub, e1, Int.cast_add, sub_self])
    have hn := intCast_faithful k W (D.norm - r * r) (by rw [Int.cast_sub, e2, sub_self])
    rw [← hnorm, show D.trace = r + r by linarith, show D.norm = r * r by linarith]
    exact le_of_eq (by ring)
  · rw [← hnorm]; exact (hlt D).le

/-- **Hasse's bound from the two missing inputs**: `deg π = q` (with the integer-case convention)
and the point count `#Fix(π) = q + 1 - t`. -/
theorem hasse_of_inputs (D : DualEndData (frobeniusPoint k W))
    (hnorm : D.norm = Fintype.card F)
    (hcanon : (∃ r : ℤ, frobeniusPoint k W = r) → D.dual = frobeniusPoint k W)
    (hcount : (Nat.card {P : (W.baseChange k).toAffine.Point // frobeniusPoint k W P = P} : ℤ) =
      Fintype.card F + 1 - D.trace) :
    |((Nat.card {P : (W.baseChange k).toAffine.Point // frobeniusPoint k W P = P} : ℤ) : ℝ) -
        Fintype.card F - 1| ≤ 2 * Real.sqrt (Fintype.card F) := by
  have h := abs_le_two_sqrt_of_sq_le (trace_sq_le_four_card_of_norm_eq k W D hnorm hcanon)
  have hc : ((Nat.card {P : (W.baseChange k).toAffine.Point // frobeniusPoint k W P = P} : ℤ) : ℝ) -
      Fintype.card F - 1 = -(D.trace : ℝ) := by
    rw [hcount]; push_cast; ring
  rw [hc, abs_neg]
  exact_mod_cast h

end Frobenius

section Degree

/-! The degree `d` below is the one in FLT's proof of `dualIsogenyExistence_rationalEndSubring`
(declarations internal to `Vendor/FLT/P2M/Sol/S_WeierstrassCurve_dualIsogenyExistence_rationalEndSubring.lean`):
`d φ` is the degree of the numerator of the `x`-coordinate rational function of `φ`; FLT proves it
multiplicative and quadratic (parallelogram law) on the rational endomorphisms. -/

open WeierstrassCurve Polynomial
open P2MW.S_WeierstrassCurve_dualIsogenyExistence_rationalEndSubring.WeierstrassCurve.DualExist
  (d deg_eq XRep d_para d_mul d_one q_line q_zero q_charPoly d_eq_zero)

variable {F : Type*} [Field F] [Fintype F] (k : Type*) [Field k] [Algebra F k] [IsAlgClosed k]
  [DecidableEq k] (W : WeierstrassCurve F) [W.IsElliptic]

omit [IsAlgClosed k] [W.IsElliptic] in
/-- The `x`-coordinate of `π P` is `x ^ q`. -/
theorem xRep_frobeniusPoint :
    XRep (W.baseChange k) (frobeniusPoint k W) (X ^ Fintype.card F) 1 := by
  refine ⟨isCoprime_one_right, ?_, ∅, Set.finite_empty, fun x y h _ => ?_⟩
  · rw [natDegree_one, natDegree_X_pow]; exact Fintype.card_pos
  · exact ⟨_, _, _, Affine.Point.map_some (W' := W) (FiniteField.frobeniusAlgHom F k) h,
      by simp⟩

/-- `deg π = q`. -/
theorem d_frobeniusPoint : d k W (frobeniusPoint k W) = Fintype.card F := by
  simp only [d]
  rw [deg_eq (xRep_frobeniusPoint k W), natDegree_X_pow]

omit [Fintype F] in
/-- `deg [m] = m²`. -/
theorem d_intCast (m : ℤ) : d k W (m : AddMonoid.End (W.baseChange k).toAffine.Point) = m ^ 2 := by
  let S := rationalEndSubring k W
  let q : S → ℤ := fun x => d k W x.1
  have para : ∀ a b : S, q (a + b) + q (a - b) = 2 * q a + 2 * q b :=
    fun a b => d_para k W a.1 b.1 a.2 b.2
  have h := q_line q para 0 1 m
  have h0 : q 0 = 0 := q_zero q para
  have h1 : q 1 = 1 := d_one k W
  simp only [zero_add, mul_one] at h
  rw [h0, h1] at h
  have hm : q (m : S) = d k W (m : AddMonoid.End (W.baseChange k).toAffine.Point) := by
    simp only [q, SubringClass.coe_intCast]
  rw [← hm, h]; ring

theorem frobeniusPoint_mem_rationalEndSubring :
    frobeniusPoint k W ∈ rationalEndSubring k W :=
  (mem_rationalEndSubring_iff_mem_rationalHomSet k W _).2 (frobeniusPoint_mem_rationalHomSet k W)

/-- The trace of Frobenius in FLT's degree form: `t = deg (1 + π) - 1 - q`. -/
noncomputable def frobeniusTrace : ℤ :=
  d k W (1 + frobeniusPoint k W) - 1 - Fintype.card F

/-- `π² - t π + q = 0` on `W(k)`. -/
theorem frobenius_charPoly :
    frobeniusPoint k W * frobeniusPoint k W -
        (frobeniusTrace k W : AddMonoid.End (W.baseChange k).toAffine.Point) * frobeniusPoint k W +
      ((Fintype.card F : ℤ) : AddMonoid.End _) = 0 := by
  let S := rationalEndSubring k W
  let q : S → ℤ := fun x => d k W x.1
  have para : ∀ a b : S, q (a + b) + q (a - b) = 2 * q a + 2 * q b :=
    fun a b => d_para k W a.1 b.1 a.2 b.2
  have one : q 1 = 1 := d_one k W
  have mul : ∀ a b : S, q (a * b) = q a * q b := fun a b => d_mul k W a.1 b.1 a.2 b.2
  let πS : S := ⟨frobeniusPoint k W, frobeniusPoint_mem_rationalEndSubring k W⟩
  have hchar := q_charPoly q para one mul πS (Fintype.card F) (frobeniusTrace k W)
    (d_frobeniusPoint k W) (by simp only [q, frobeniusTrace]; push_cast; ring)
  have hzero := d_eq_zero k W (SetLike.coe_mem _) hchar
  push_cast at hzero
  exact hzero

/-- The Frobenius `DualEndData` with norm `q` and trace `deg (1 + π) - 1 - q` (dual `t - π`). -/
noncomputable def frobeniusDualEndData : DualEndData (frobeniusPoint k W) :=
  DualEndData.ofCharPoly _ (frobeniusTrace k W) (Fintype.card F) (frobenius_charPoly k W)

/-- If `π = [r]`, the dual `t - π` is `π`: `q = deg [r] = r²` and `t = (1 + r)² - 1 - r² = 2 r`. -/
theorem frobeniusDualEndData_dual_of_eq_intCast
    (h : ∃ r : ℤ, frobeniusPoint k W = r) :
    (frobeniusDualEndData k W).dual = frobeniusPoint k W := by
  obtain ⟨r, hr⟩ := h
  have hq : (Fintype.card F : ℤ) = r ^ 2 := by
    rw [← d_frobeniusPoint k W, hr, d_intCast]
  have ht : frobeniusTrace k W = 2 * r := by
    have e : (1 : AddMonoid.End (W.baseChange k).toAffine.Point) + frobeniusPoint k W =
        ((1 + r : ℤ) : AddMonoid.End _) := by rw [hr]; push_cast; rfl
    simp only [frobeniusTrace]
    rw [e, d_intCast, hq]; ring
  change ((frobeniusTrace k W : ℤ) : AddMonoid.End _) - frobeniusPoint k W = frobeniusPoint k W
  rw [ht, hr]; push_cast; rw [two_mul, add_sub_cancel_right]

/-- **Hasse's inequality, degree form.**  `t² ≤ 4 q` for `t = deg (1 + π) - 1 - q`. -/
theorem frobeniusTrace_sq_le : frobeniusTrace k W ^ 2 ≤ 4 * Fintype.card F :=
  trace_sq_le_four_card_of_norm_eq k W (frobeniusDualEndData k W) rfl
    (frobeniusDualEndData_dual_of_eq_intCast k W)

/-- **Hasse's bound, degree form.**  `|deg (1 - π) - q - 1| ≤ 2 √q`. -/
theorem abs_deg_one_sub_frobenius_sub_le :
    |(d k W (1 - frobeniusPoint k W) : ℝ) - Fintype.card F - 1| ≤
      2 * Real.sqrt (Fintype.card F) := by
  have hpara := d_para k W 1 (frobeniusPoint k W) (one_mem _)
    (frobeniusPoint_mem_rationalEndSubring k W)
  rw [d_one, d_frobeniusPoint] at hpara
  have hd : d k W (1 - frobeniusPoint k W) - Fintype.card F - 1 = -frobeniusTrace k W := by
    simp only [frobeniusTrace]; linarith
  have h := abs_le_two_sqrt_of_sq_le (frobeniusTrace_sq_le k W)
  have hd' : (d k W (1 - frobeniusPoint k W) : ℝ) - Fintype.card F - 1 =
      -(frobeniusTrace k W : ℝ) := by exact_mod_cast hd
  rw [hd', abs_neg]
  exact_mod_cast h

/-- **Hasse's bound from one missing input**: if the number of `k`-points fixed by `π` equals
`deg (1 - π)`, then `|#Fix(π) - q - 1| ≤ 2 √q`. -/
theorem hasse_of_card_fix_eq_deg
    (hcount : (Nat.card {P : (W.baseChange k).toAffine.Point // frobeniusPoint k W P = P} : ℤ) =
      d k W (1 - frobeniusPoint k W)) :
    |((Nat.card {P : (W.baseChange k).toAffine.Point // frobeniusPoint k W P = P} : ℤ) : ℝ) -
        Fintype.card F - 1| ≤ 2 * Real.sqrt (Fintype.card F) := by
  rw [hcount]; exact abs_deg_one_sub_frobenius_sub_le k W

end Degree

end WeilPos


#print axioms WeilPos.norm_intLinComb_neg_trace_two
#print axioms WeilPos.abs_le_two_sqrt_of_sq_le
#print axioms WeilPos.trace_sub_mul_eq
#print axioms WeilPos.trace_norm_unique
#print axioms WeilPos.dualEndDataOfPair
#print axioms WeilPos.dvd_of_quadratic
#print axioms WeilPos.exists_zsmul_ne_zero
#print axioms WeilPos.intCast_ne_zero
#print axioms WeilPos.intCast_faithful
#print axioms WeilPos.intCast_mem_rationalHomSet
#print axioms WeilPos.zsmul_surjective
#print axioms WeilPos.eq_intCast_of_mul_eq
#print axioms WeilPos.exists_eq_intCast_of_mul_eq
#print axioms WeilPos.trace_sq_lt_four_norm_of_irrational
#print axioms WeilPos.eq_intCast_or_trace_sq_lt
#print axioms WeilPos.exists_dualEndData_trace_sq_le
#print axioms WeilPos.frobeniusPoint_mem_rationalHomSet
#print axioms WeilPos.frobenius_abs_trace_le
#print axioms WeilPos.trace_sq_le_four_card_of_norm_eq
#print axioms WeilPos.hasse_of_inputs
#print axioms WeilPos.xRep_frobeniusPoint
#print axioms WeilPos.d_frobeniusPoint
#print axioms WeilPos.d_intCast
#print axioms WeilPos.frobenius_charPoly
#print axioms WeilPos.frobeniusDualEndData_dual_of_eq_intCast
#print axioms WeilPos.frobeniusTrace_sq_le
#print axioms WeilPos.abs_deg_one_sub_frobenius_sub_le
#print axioms WeilPos.hasse_of_card_fix_eq_deg
