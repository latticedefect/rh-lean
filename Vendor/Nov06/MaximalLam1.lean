-- VENDORED from intake/raw/plans_2026-11-06/flt_laws/MaximalLam1.lean@12f6c46d (whole file; commit 12f6c46d, the sealed CM order Lam1 m is maximal in H[Q,-1,-(4m+3)] for every prime p = 4m+3 (isMaximalOrder_Lam1)): the module laid out at Gate A as Plans.Nov06.MaximalLam1, minus the
-- declarations frozen in ['Def_RH_MaximalLam1'], namespaces {} applied, node theorems renamed `_vendored`.
-- Generator: scripts/pipeline/vendor.py unit33. Do not edit; regenerate.
import Theorems.Thm_RH_Thesis_Ricci_CMOrders_isOrder_Lam1
import Theorems.Thm_RH_Thesis_Ricci_CMOrders_mem_Lam1
import Vendor.FLT.Definitions.Def_QuaternionAlgebra_EichlerOrder
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Tactic
import Definitions.Def_RH_MaximalLam1

/-!
# Maximality of the sealed orders `Lam1 m` for every prime `p = 4m + 3` (2026-11-06)

Tom: "Generalise to all p". `RH.Thesis.Ricci.CMOrders.Lam1 m = ℤ⟨1, i, (1 + j)/2, (i + k)/2⟩ ⊂ BB m = ℍ[ℚ, −1, −(4m + 3)]`
is an order for every `m` (sealed `isOrder_Lam1`). **`isMaximalOrder_Lam1_vendored`**: it is a maximal order whenever
`p = 4m + 3` is prime; `isEichlerOrder_Lam1_vendored` (level 1); `isMaximalOrder_Lam1_41_vendored` (`p = 167`). The proof generalises
`Order167.lean`: `dvd_of_sq_add_sq_vendored` (`−1` is not a square mod `p ≡ 3 (mod 4)`), `coords_of_integral_vendored` (integral traces
against the basis and integral norms of `x`, `x + f₂` force `x ∈ Lam1 m`, via the sealed `mem_Lam1`), `trd_nrd_int_vendored`
(integral ⟹ integral trace and norm: minimal polynomial over `ℚ`, `Polynomial.isIntegral_coeff_of_dvd`),
`isIntegral_of_isOrder_vendored` (`IsIntegral.of_mem_of_fg`). Covers the Brandt levels `p ≡ 3 (mod 4)` of FillM8 (23, 67, 107,
167, 191, 199, 251, …). Intake (not built). Pure trio.
-/

open scoped Quaternion
open QuaternionAlgebra Polynomial RH.Thesis.Ricci.CMOrders

namespace RH.MaximalLam1

/-- `u² + w² ≡ 0 (mod p)` forces `p ∣ u`, `p ∣ w` when `p ≡ 3 (mod 4)` (`−1` is not a square mod `p`). -/
theorem dvd_of_sq_add_sq_vendored (p : ℕ) [Fact p.Prime] (hp3 : p % 4 = 3) (u w : ℤ) (h : (p : ℤ) ∣ u ^ 2 + w ^ 2) :
    (p : ℤ) ∣ u ∧ (p : ℤ) ∣ w := by
  have hns : ¬ IsSquare (-1 : ZMod p) := by
    rw [ZMod.exists_sq_eq_neg_one_iff]; omega
  have hz : ((u : ZMod p)) ^ 2 + ((w : ZMod p)) ^ 2 = 0 := by
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr h
    push_cast at this; exact this
  have hw : (w : ZMod p) = 0 := by
    by_contra hw
    apply hns
    refine ⟨(u : ZMod p) / w, ?_⟩
    field_simp
    linear_combination (-1 : ZMod p) * hz
  have hu : (u : ZMod p) = 0 := by
    have : (u : ZMod p) ^ 2 = 0 := by rw [hw] at hz; simpa using hz
    exact pow_eq_zero_iff (two_ne_zero) |>.mp this
  exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hu, (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hw⟩

theorem parity4_vendored : ∀ a b c d : ZMod 4, a ^ 2 + b ^ 2 + 3 * c ^ 2 + 3 * d ^ 2 = 0 →
    (a + 1) ^ 2 + b ^ 2 + 3 * (c + 1) ^ 2 + 3 * d ^ 2 = 0 →
    (a - c = 0 ∨ a - c = 2) ∧ (b - d = 0 ∨ b - d = 2) := by decide

theorem two_dvd_of_zmod4_vendored {x : ℤ} (h : (x : ZMod 4) = 0 ∨ (x : ZMod 4) = 2) : (2 : ℤ) ∣ x := by
  rcases h with h | h
  · have := (ZMod.intCast_zmod_eq_zero_iff_dvd x 4).mp h; omega
  · have : ((x - 2 : ℤ) : ZMod 4) = 0 := by push_cast; rw [h]; ring
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mp this; omega

/-- **The arithmetic of maximality, for a prime `p ≡ 3 (mod 4)`.** -/
theorem coords_of_integral_vendored (p : ℕ) [Fact p.Prime] (hp3 : p % 4 = 3) (q0 q1 q2 q3 : ℚ)
    (h0 : ∃ m : ℤ, 2 * q0 = m) (h1 : ∃ m : ℤ, 2 * q1 = m)
    (h2 : ∃ m : ℤ, q0 - p * q2 = m) (h3 : ∃ m : ℤ, q1 + p * q3 = m)
    (hn : ∃ m : ℤ, q0 ^ 2 + q1 ^ 2 + p * q2 ^ 2 + p * q3 ^ 2 = m)
    (hn' : ∃ m : ℤ, (q0 + 1 / 2) ^ 2 + q1 ^ 2 + p * (q2 + 1 / 2) ^ 2 + p * q3 ^ 2 = m) :
    ∃ a b c d : ℤ, q0 = a + c / 2 ∧ q1 = b + d / 2 ∧ q2 = c / 2 ∧ q3 = d / 2 := by
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  obtain ⟨t0, ht0⟩ := h0; obtain ⟨t1, ht1⟩ := h1; obtain ⟨t2, ht2⟩ := h2; obtain ⟨t3, ht3⟩ := h3
  obtain ⟨n, hn⟩ := hn; obtain ⟨n', hn'⟩ := hn'
  have hu : (2 * p : ℚ) * q2 = (t0 - 2 * t2 : ℤ) := by push_cast; linarith
  have hw : (2 * p : ℚ) * q3 = (2 * t3 - t1 : ℤ) := by push_cast; linarith
  set u : ℤ := t0 - 2 * t2
  set w : ℤ := 2 * t3 - t1
  have hE : ((p : ℤ) * (t0 ^ 2 + t1 ^ 2) + u ^ 2 + w ^ 2 : ℤ) = 4 * p * n := by
    have hq0 : q0 = t0 / 2 := by linarith
    have hq1 : q1 = t1 / 2 := by linarith
    have hq2 : q2 = u / (2 * p) := by rw [← hu]; field_simp
    have hq3 : q3 = w / (2 * p) := by rw [← hw]; field_simp
    rw [hq0, hq1, hq2, hq3] at hn
    have : (((p : ℤ) * (t0 ^ 2 + t1 ^ 2) + u ^ 2 + w ^ 2 : ℤ) : ℚ) = ((4 * p * n : ℤ) : ℚ) := by
      push_cast; rw [← hn]; field_simp; ring
    exact_mod_cast this
  obtain ⟨⟨c, hc⟩, ⟨d, hd⟩⟩ := dvd_of_sq_add_sq_vendored p hp3 u w ⟨4 * n - t0 ^ 2 - t1 ^ 2, by linarith⟩
  have hq2 : q2 = c / 2 := by
    have : (2 * p : ℚ) * q2 = p * c := by rw [hu]; exact_mod_cast hc
    have h' := mul_left_cancel₀ hp0 (by linear_combination this : (p : ℚ) * (2 * q2) = p * c)
    linarith
  have hq3 : q3 = d / 2 := by
    have : (2 * p : ℚ) * q3 = p * d := by rw [hw]; exact_mod_cast hd
    have h' := mul_left_cancel₀ hp0 (by linear_combination this : (p : ℚ) * (2 * q3) = p * d)
    linarith
  have hq0 : q0 = t0 / 2 := by linarith
  have hq1 : q1 = t1 / 2 := by linarith
  have E1 : t0 ^ 2 + t1 ^ 2 + p * c ^ 2 + p * d ^ 2 = 4 * n := by
    have : ((t0 ^ 2 + t1 ^ 2 + p * c ^ 2 + p * d ^ 2 : ℤ) : ℚ) = ((4 * n : ℤ) : ℚ) := by
      push_cast; rw [← hn, hq0, hq1, hq2, hq3]; ring
    exact_mod_cast this
  have E2 : (t0 + 1) ^ 2 + t1 ^ 2 + p * (c + 1) ^ 2 + p * d ^ 2 = 4 * n' := by
    have : (((t0 + 1) ^ 2 + t1 ^ 2 + p * (c + 1) ^ 2 + p * d ^ 2 : ℤ) : ℚ) = ((4 * n' : ℤ) : ℚ) := by
      push_cast; rw [← hn', hq0, hq1, hq2, hq3]; ring
    exact_mod_cast this
  have hp4 : ((p : ℤ) : ZMod 4) = 3 := by
    have : ((p : ℕ) : ZMod 4) = ((p % 4 : ℕ) : ZMod 4) := (ZMod.natCast_mod p 4).symm
    rw [hp3] at this; push_cast; rw [this]; rfl
  have Z1 : ((t0 : ZMod 4)) ^ 2 + (t1 : ZMod 4) ^ 2 + 3 * (c : ZMod 4) ^ 2 + 3 * (d : ZMod 4) ^ 2 = 0 := by
    have := congrArg (Int.cast : ℤ → ZMod 4) E1; push_cast at this
    rw [show ((p : ℕ) : ZMod 4) = 3 by exact_mod_cast hp4, show (4 : ZMod 4) = 0 by decide, zero_mul] at this
    exact this
  have Z2 : ((t0 : ZMod 4) + 1) ^ 2 + (t1 : ZMod 4) ^ 2 + 3 * ((c : ZMod 4) + 1) ^ 2 + 3 * (d : ZMod 4) ^ 2 = 0 := by
    have := congrArg (Int.cast : ℤ → ZMod 4) E2; push_cast at this
    rw [show ((p : ℕ) : ZMod 4) = 3 by exact_mod_cast hp4, show (4 : ZMod 4) = 0 by decide, zero_mul] at this
    exact this
  obtain ⟨p1, p2⟩ := parity4_vendored _ _ _ _ Z1 Z2
  obtain ⟨a, ha⟩ := two_dvd_of_zmod4_vendored (x := t0 - c) (by push_cast; exact p1)
  obtain ⟨b, hb⟩ := two_dvd_of_zmod4_vendored (x := t1 - d) (by push_cast; exact p2)
  refine ⟨a, b, c, d, ?_, ?_, hq2, hq3⟩
  · rw [hq0]; have : (t0 : ℚ) = 2 * a + c := by exact_mod_cast (by linarith : t0 = 2 * a + c)
    rw [this]; ring
  · rw [hq1]; have : (t1 : ℚ) = 2 * b + d := by exact_mod_cast (by linarith : t1 = 2 * b + d)
    rw [this]; ring


/-! ## Integrality in `BB m` -/

variable (m : ℤ)




theorem algebraMap_eq_mk_vendored (r : ℚ) : algebraMap ℚ (BB m) r = (⟨r, 0, 0, 0⟩ : BB m) := by ext <;> simp

theorem sq_sub_vendored (x : BB m) : x * x - (2 * x.re : ℚ) • x + algebraMap ℚ (BB m) (nrd m x) = 0 := by
  rw [algebraMap_eq_mk_vendored]
  ext <;> simp [nrd, Algebra.smul_def, algebraMap_eq_mk_vendored] <;> ring

theorem int_of_isIntegral_vendored {r : ℚ} (h : IsIntegral ℤ r) : ∃ n : ℤ, r = n := by
  obtain ⟨n, hn⟩ := IsIntegrallyClosed.isIntegral_iff.mp h
  exact ⟨n, by rw [← hn]; simp⟩

/-- **Integral elements of `BB m` have integral trace and norm.** -/
theorem trd_nrd_int_vendored (x : BB m) (hx : IsIntegral ℤ x) : (∃ n : ℤ, 2 * x.re = n) ∧ ∃ n : ℤ, nrd m x = n := by
  by_cases hr : x ∈ (algebraMap ℚ (BB m)).range
  · obtain ⟨r, rfl⟩ := hr
    have hri : IsIntegral ℤ r :=
      (isIntegral_algHom_iff ((Algebra.ofId ℚ (BB m)).restrictScalars ℤ) (algebraMap ℚ (BB m)).injective).mp hx
    obtain ⟨n, hn⟩ := int_of_isIntegral_vendored hri
    rw [algebraMap_eq_mk_vendored]
    exact ⟨⟨2 * n, by simp [hn]⟩, ⟨n ^ 2, by simp [nrd, hn]⟩⟩
  · set q : ℚ[X] := X ^ 2 + C (-(2 * x.re)) * X + C (nrd m x) with hq
    have hqm : q.Monic := by rw [hq]; monicity!
    have hqd : q.natDegree = 2 := by rw [hq]; compute_degree!
    have hq0 : aeval x q = 0 := by
      have := sq_sub_vendored m x
      rw [Algebra.smul_def] at this
      simp only [map_mul] at this
      rw [hq]; simp only [map_add, map_mul, aeval_X, aeval_C, map_pow, map_neg, neg_mul]
      rw [← sub_eq_add_neg, pow_two]; exact this
    have hint : IsIntegral ℚ x := ⟨q, hqm, hq0⟩
    have hdvd : minpoly ℚ x ∣ q := minpoly.dvd ℚ x hq0
    have hdeg : 2 ≤ (minpoly ℚ x).natDegree := by
      have h1 : (minpoly ℚ x).natDegree ≠ 1 := fun h => hr (minpoly.natDegree_eq_one_iff.mp h)
      have h0 := minpoly.natDegree_pos hint
      omega
    have heq : q = minpoly ℚ x :=
      eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint) hqm hdvd (by rw [hqd]; exact hdeg)
    have hdvd' : q ∣ (minpoly ℤ x).map (algebraMap ℤ ℚ) := by
      rw [heq]; apply minpoly.dvd ℚ x
      rw [aeval_map_algebraMap, minpoly.aeval]
    have c1 := isIntegral_coeff_of_dvd (minpoly ℤ x) q (minpoly.monic hx) hqm hdvd' 1
    have c0 := isIntegral_coeff_of_dvd (minpoly ℤ x) q (minpoly.monic hx) hqm hdvd' 0
    have e1 : q.coeff 1 = -(2 * x.re) := by rw [hq]; simp
    have e0 : q.coeff 0 = nrd m x := by rw [hq]; simp
    rw [e1] at c1; rw [e0] at c0
    obtain ⟨n1, hn1⟩ := int_of_isIntegral_vendored c1
    obtain ⟨n0, hn0⟩ := int_of_isIntegral_vendored c0
    exact ⟨⟨-n1, by push_cast; linarith⟩, ⟨n0, hn0⟩⟩

/-- Elements of an order are integral over `ℤ`. -/
theorem isIntegral_of_isOrder_vendored {a b : ℚ} {Λ : Submodule ℤ ℍ[ℚ, a, b]} (hΛ : IsOrder Λ) {x : ℍ[ℚ, a, b]}
    (hx : x ∈ Λ) : IsIntegral ℤ x := by
  let S : Subalgebra ℤ ℍ[ℚ, a, b] :=
    { carrier := Λ
      mul_mem' := fun ha hb => hΛ.mul_mem ha hb
      add_mem' := fun ha hb => Λ.add_mem ha hb
      algebraMap_mem' := fun n => by
        rw [Algebra.algebraMap_eq_smul_one]; exact Λ.smul_mem n hΛ.one_mem }
  have hS : (Subalgebra.toSubmodule S).FG := by
    have : Subalgebra.toSubmodule S = Λ := by ext; rfl
    rw [this]; exact hΛ.fg
  exact IsIntegral.of_mem_of_fg S hS x hx

/-- **`Lam1 m` is a maximal order of `ℍ[ℚ, −1, −p]` for every prime `p = 4m + 3`.** -/
theorem isMaximalOrder_Lam1_vendored (p : ℕ) [Fact p.Prime] (hpm : (p : ℤ) = 4 * m + 3) : IsMaximalOrder (Lam1 m) := by
  have hp3 : p % 4 = 3 := by omega
  have hP : (4 * (m : ℚ) + 3) = p := by exact_mod_cast hpm.symm
  refine ⟨isOrder_Lam1 m, fun Λ hΛ hle => le_antisymm (fun x hx => ?_) hle⟩
  have hf : ∀ z ∈ ({f0 m, f1 m, f2 m, f3 m} : Set (BB m)), z ∈ Λ := fun z hz => hle (Submodule.subset_span hz)
  have hint : ∀ y ∈ Λ, (∃ n : ℤ, 2 * y.re = n) ∧ ∃ n : ℤ, nrd m y = n := fun y hy =>
    trd_nrd_int_vendored m y (isIntegral_of_isOrder_vendored hΛ hy)
  obtain ⟨⟨t0, ht0⟩, ⟨n, hn⟩⟩ := hint x hx
  obtain ⟨⟨t1, ht1⟩, -⟩ := hint _ (hΛ.mul_mem hx (hf (f1 m) (by simp)))
  obtain ⟨⟨t2, ht2⟩, -⟩ := hint _ (hΛ.mul_mem hx (hf (f2 m) (by simp)))
  obtain ⟨⟨t3, ht3⟩, -⟩ := hint _ (hΛ.mul_mem hx (hf (f3 m) (by simp)))
  obtain ⟨-, ⟨n', hn'⟩⟩ := hint _ (Λ.add_mem hx (hf (f2 m) (by simp)))
  simp [f1, f2, f3] at ht1 ht2 ht3
  simp [nrd, f2] at hn hn'
  obtain ⟨a, b, c, d, h0, h1, h2, h3⟩ := coords_of_integral_vendored p hp3 x.re x.imI x.imJ x.imK ⟨t0, ht0⟩
    ⟨-t1, by push_cast; linarith⟩ ⟨t2, by rw [← hP]; linear_combination ht2⟩
    ⟨-t3, by rw [← hP]; push_cast; linear_combination -ht3⟩ ⟨n, by rw [← hP]; linear_combination hn⟩
    ⟨n', by rw [← hP]; linear_combination hn'⟩
  rw [mem_Lam1]
  exact ⟨a, b, c, d, by ext <;> simp [f0, f1, f2, f3, h0, h1, h2, h3] <;> ring⟩

theorem isEichlerOrder_Lam1_vendored (p : ℕ) [Fact p.Prime] (hpm : (p : ℤ) = 4 * m + 3) : IsEichlerOrder (Lam1 m) 1 :=
  ⟨Lam1 m, Lam1 m, isMaximalOrder_Lam1_vendored m p hpm, isMaximalOrder_Lam1_vendored m p hpm, (inf_idem _).symm,
    AddSubgroup.relIndex_self _⟩

/-- The case `p = 167` (`m = 41`). -/
theorem isMaximalOrder_Lam1_41_vendored : IsMaximalOrder (Lam1 41) :=
  haveI : Fact (Nat.Prime 167) := ⟨by norm_num⟩
  isMaximalOrder_Lam1_vendored 41 167 (by norm_num)

end RH.MaximalLam1
