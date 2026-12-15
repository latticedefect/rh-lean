-- MOVED from intake/raw/plans_2026-11-06/flt_laws/Order167.lean@b75b7a677 (whole file, raw).
import Definitions.Def_QuaternionAlgebra_Order
import Mathlib.Algebra.Quaternion
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Tactic
import Vendor.FLT.Definitions.Def_QuaternionAlgebra_EichlerOrder
import Theorems.Thm_RH_Thesis_Ricci_CMOrders_isOrder_Lam1

/-!
# The order `ℤ⟨1, i, (1 + j)/2, (i + k)/2⟩` in `ℍ[ℚ, −1, −167]` (2026-11-06)

Tom: "go for it". First step towards a `Bridge167` instance (`Definitions/Def_RH_Thesis_Bridge167.lean`, the unproved
link between FLT's class sets and `brandt167`). `B = ℍ[ℚ, −1, −167]` (`i² = −1`, `j² = −167`, `k = ij`, definite:
`definite`). `O = span_ℤ {1, i, (1 + j)/2, (i + k)/2}`; `basis_mul_mem` (the 16 basis products are integer combinations
of the basis; coefficients from Sage, every identity kernel-checked), **`isOrder_O`**: `O` is an order (FLT's
`IsOrder`: `1 ∈ O`, closed under products, spans `B` over `ℚ`, finitely generated). Sage (not kernel-checked): the
discriminant of `O` is 167, so `O` is maximal. `coords_of_integral` (with `dvd_of_sq_add_sq`, `parity4`): integral
traces against the basis and integral norms of `x`, `x + e₂` force `x ∈ O`. `trd_nrd_int`: an element integral over `ℤ`
has integral trace and norm (minimal polynomial over `ℚ`, Gauss's lemma `Polynomial.isIntegral_coeff_of_dvd`);
`isIntegral_of_isOrder`: elements of an order are integral (`IsIntegral.of_mem_of_fg`). `isMaximalOrder_O`: `O` is a maximal
order (FLT's `IsMaximalOrder`). **The sealed order**: `O` is literally `RH.Thesis.Ricci.CMOrders.Lam1 41` in
`BB 41 = ℍ[ℚ, −1, −(4·41 + 3)]` (`BB41_eq`), whose order property is the sealed `isOrder_Lam1` (so `isOrder_O` here is a
working duplicate); **`isMaximalOrder_Lam1_41`**, `isEichlerOrder_Lam1_41` state maximality on the sealed object (by
`isMaximalOrder_span`, transport along `−(4·41 + 3) = −167`). Open for `Bridge167`:
`IsDefiniteRamifiedExactlyAt (−1) (−167) 167` (Mathlib has no Hilbert symbol, source grep at the pin: 0 matches; through
the norm form), the class set `≃ Fin 15`, and FLT's `T₂` on it `= brandt167`.
Intake (not built). Pure trio.
-/

open scoped Quaternion
open QuaternionAlgebra

namespace RH.Order167

/-- The definite quaternion algebra `(−1, −167)`: `i² = −1`, `j² = −167`, `k = ij`. -/
abbrev B := ℍ[ℚ, -1, -167]

def e0 : B := ⟨1, 0, 0, 0⟩
def e1 : B := ⟨0, 1, 0, 0⟩
noncomputable def e2 : B := ⟨1 / 2, 0, 1 / 2, 0⟩
noncomputable def e3 : B := ⟨0, 1 / 2, 0, 1 / 2⟩

/-- The basis `1, i, (1 + j)/2, (i + k)/2`. -/
noncomputable def basisSet : Set B := {e0, e1, e2, e3}

/-- **The order `O = ℤ⟨1, i, (1 + j)/2, (i + k)/2⟩`.** -/
noncomputable def O : Submodule ℤ B := Submodule.span ℤ basisSet

theorem comb_mem (n0 n1 n2 n3 : ℤ) : n0 • e0 + n1 • e1 + n2 • e2 + n3 • e3 ∈ O := by
  have h : ∀ x ∈ basisSet, x ∈ O := fun x hx => Submodule.subset_span hx
  refine add_mem (add_mem (add_mem ?_ ?_) ?_) ?_ <;> refine Submodule.smul_mem _ _ (h _ ?_) <;> simp [basisSet]

theorem e0_eq_one : e0 = 1 := by ext <;> simp [e0]

theorem basis_mul_mem : ∀ s ∈ basisSet, ∀ t ∈ basisSet, s * t ∈ O := by
  intro s hs t ht
  simp only [basisSet, Set.mem_insert_iff, Set.mem_singleton_iff] at hs ht
  rcases hs with rfl | rfl | rfl | rfl <;> rcases ht with rfl | rfl | rfl | rfl
  -- e0 row
  · convert comb_mem 1 0 0 0 using 1; ext <;> simp [e0, e1, e2, e3] <;> norm_num
  · convert comb_mem 0 1 0 0 using 1; ext <;> simp [e0, e1, e2, e3] <;> norm_num
  · convert comb_mem 0 0 1 0 using 1; ext <;> simp [e0, e1, e2, e3] <;> norm_num
  · convert comb_mem 0 0 0 1 using 1; ext <;> simp [e0, e1, e2, e3] <;> norm_num
  -- e1 row
  · convert comb_mem 0 1 0 0 using 1; ext <;> simp [e0, e1, e2, e3] <;> norm_num
  · convert comb_mem (-1) 0 0 0 using 1; ext <;> simp [e0, e1, e2, e3] <;> norm_num
  · convert comb_mem 0 0 0 1 using 1; ext <;> simp [e0, e1, e2, e3] <;> norm_num
  · convert comb_mem 0 0 (-1) 0 using 1; ext <;> simp [e0, e1, e2, e3] <;> norm_num
  -- e2 row
  · convert comb_mem 0 0 1 0 using 1; ext <;> simp [e0, e1, e2, e3] <;> norm_num
  · convert comb_mem 0 1 0 (-1) using 1; ext <;> simp [e0, e1, e2, e3] <;> norm_num
  · convert comb_mem (-42) 0 1 0 using 1; ext <;> simp [e0, e1, e2, e3] <;> norm_num
  · convert comb_mem 0 42 0 0 using 1; ext <;> simp [e0, e1, e2, e3] <;> norm_num
  -- e3 row
  · convert comb_mem 0 0 0 1 using 1; ext <;> simp [e0, e1, e2, e3] <;> norm_num
  · convert comb_mem (-1) 0 1 0 using 1; ext <;> simp [e0, e1, e2, e3] <;> norm_num
  · convert comb_mem 0 (-42) 0 1 using 1; ext <;> simp [e0, e1, e2, e3] <;> norm_num
  · convert comb_mem (-42) 0 0 0 using 1; ext <;> simp [e0, e1, e2, e3] <;> norm_num


theorem mul_mem_O {x y : B} (hx : x ∈ O) (hy : y ∈ O) : x * y ∈ O := by
  induction hx using Submodule.span_induction with
  | mem s hs =>
    induction hy using Submodule.span_induction with
    | mem t ht => exact basis_mul_mem s hs t ht
    | zero => simp
    | add u w _ _ hu hw => rw [mul_add]; exact add_mem hu hw
    | smul n u _ hu => rw [mul_smul_comm]; exact Submodule.smul_mem _ n hu
  | zero => simp
  | add u w _ _ hu hw => rw [add_mul]; exact add_mem hu hw
  | smul n u _ hu => rw [smul_mul_assoc]; exact Submodule.smul_mem _ n hu

theorem spanTop_O : Submodule.span ℚ (O : Set B) = ⊤ := by
  refine top_unique fun x _ => ?_
  have hO : ∀ z ∈ basisSet, z ∈ Submodule.span ℚ (O : Set B) := fun z hz =>
    Submodule.subset_span (Submodule.subset_span hz)
  have h0 := hO e0 (by simp [basisSet])
  have h1 := hO e1 (by simp [basisSet])
  have h2 := hO e2 (by simp [basisSet])
  have h3 := hO e3 (by simp [basisSet])
  have hx : x = (x.re - x.imJ) • e0 + (x.imI - x.imK) • e1 + (2 * x.imJ) • e2 + (2 * x.imK) • e3 := by
    ext <;> simp [e0, e1, e2, e3] <;> ring
  rw [hx]
  exact add_mem (add_mem (add_mem (Submodule.smul_mem _ _ h0) (Submodule.smul_mem _ _ h1))
    (Submodule.smul_mem _ _ h2)) (Submodule.smul_mem _ _ h3)

theorem fg_O : O.FG := Submodule.fg_span ((((Set.finite_singleton e3).insert e2).insert e1).insert e0)

/-- **`O` is an order** (FLT's `IsOrder`) in `ℍ[ℚ, −1, −167]`. -/
theorem isOrder_O : IsOrder O where
  one_mem := by rw [← e0_eq_one]; exact Submodule.subset_span (by simp [basisSet])
  mul_mem := fun _ _ hx hy => mul_mem_O hx hy
  spanTop := spanTop_O
  fg := fg_O

/-- The algebra is definite: both parameters are negative. -/
theorem definite : (-1 : ℚ) < 0 ∧ (-167 : ℚ) < 0 := by norm_num

/-! ## Towards maximality: the arithmetic -/

/-- `u² + w² ≡ 0 (mod 167)` forces `167 ∣ u` and `167 ∣ w` (`−1` is not a square mod `167`, as `167 ≡ 3 (mod 4)`). -/
theorem dvd_of_sq_add_sq (u w : ℤ) (h : (167 : ℤ) ∣ u ^ 2 + w ^ 2) : (167 : ℤ) ∣ u ∧ (167 : ℤ) ∣ w := by
  have : Fact (Nat.Prime 167) := ⟨by norm_num⟩
  have hns : ¬ IsSquare (-1 : ZMod 167) := by
    rw [ZMod.exists_sq_eq_neg_one_iff]; norm_num
  have hz : ((u : ZMod 167)) ^ 2 + ((w : ZMod 167)) ^ 2 = 0 := by
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 167).mpr h
    push_cast at this; exact this
  have hw : (w : ZMod 167) = 0 := by
    by_contra hw
    apply hns
    refine ⟨(u : ZMod 167) / w, ?_⟩
    field_simp
    linear_combination (-1 : ZMod 167) * hz
  have hu : (u : ZMod 167) = 0 := by
    have : (u : ZMod 167) ^ 2 = 0 := by rw [hw] at hz; simpa using hz
    exact pow_eq_zero_iff (two_ne_zero) |>.mp this
  exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd _ 167).mp hu, (ZMod.intCast_zmod_eq_zero_iff_dvd _ 167).mp hw⟩

theorem parity4 : ∀ a b c d : ZMod 4, a ^ 2 + b ^ 2 + 3 * c ^ 2 + 3 * d ^ 2 = 0 →
    (a + 1) ^ 2 + b ^ 2 + 3 * (c + 1) ^ 2 + 3 * d ^ 2 = 0 →
    (a - c = 0 ∨ a - c = 2) ∧ (b - d = 0 ∨ b - d = 2) := by decide

theorem two_dvd_of_zmod4 {x : ℤ} (h : (x : ZMod 4) = 0 ∨ (x : ZMod 4) = 2) : (2 : ℤ) ∣ x := by
  rcases h with h | h
  · have := (ZMod.intCast_zmod_eq_zero_iff_dvd x 4).mp h; omega
  · have : ((x - 2 : ℤ) : ZMod 4) = 0 := by push_cast; rw [h]; ring
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mp this; omega

/-- **The arithmetic of maximality.** If `x = q₀ + q₁ i + q₂ j + q₃ k` has integral traces against the basis of `O`
(`2q₀`, `2q₁`, `q₀ − 167 q₂`, `q₁ + 167 q₃`) and integral norms `nrd x`, `nrd (x + e₂)`, its coordinates are those of an
element of `O`. -/
theorem coords_of_integral (q0 q1 q2 q3 : ℚ) (h0 : ∃ m : ℤ, 2 * q0 = m) (h1 : ∃ m : ℤ, 2 * q1 = m)
    (h2 : ∃ m : ℤ, q0 - 167 * q2 = m) (h3 : ∃ m : ℤ, q1 + 167 * q3 = m)
    (hn : ∃ m : ℤ, q0 ^ 2 + q1 ^ 2 + 167 * q2 ^ 2 + 167 * q3 ^ 2 = m)
    (hn' : ∃ m : ℤ, (q0 + 1 / 2) ^ 2 + q1 ^ 2 + 167 * (q2 + 1 / 2) ^ 2 + 167 * q3 ^ 2 = m) :
    ∃ a b c d : ℤ, q0 = a + c / 2 ∧ q1 = b + d / 2 ∧ q2 = c / 2 ∧ q3 = d / 2 := by
  obtain ⟨t0, ht0⟩ := h0; obtain ⟨t1, ht1⟩ := h1; obtain ⟨t2, ht2⟩ := h2; obtain ⟨t3, ht3⟩ := h3
  obtain ⟨n, hn⟩ := hn; obtain ⟨n', hn'⟩ := hn'
  have hu : (334 : ℚ) * q2 = (t0 - 2 * t2 : ℤ) := by push_cast; linarith
  have hw : (334 : ℚ) * q3 = (2 * t3 - t1 : ℤ) := by push_cast; linarith
  set u : ℤ := t0 - 2 * t2
  set w : ℤ := 2 * t3 - t1
  have hE : (167 * (t0 ^ 2 + t1 ^ 2) + u ^ 2 + w ^ 2 : ℤ) = 668 * n := by
    have hq0 : q0 = t0 / 2 := by linarith
    have hq1 : q1 = t1 / 2 := by linarith
    have hq2 : q2 = u / 334 := by rw [← hu]; ring
    have hq3 : q3 = w / 334 := by rw [← hw]; ring
    rw [hq0, hq1, hq2, hq3] at hn
    have : ((167 * (t0 ^ 2 + t1 ^ 2) + u ^ 2 + w ^ 2 : ℤ) : ℚ) = ((668 * n : ℤ) : ℚ) := by
      push_cast; rw [← hn]; ring
    exact_mod_cast this
  obtain ⟨⟨c, hc⟩, ⟨d, hd⟩⟩ := dvd_of_sq_add_sq u w ⟨4 * n - t0 ^ 2 - t1 ^ 2, by linarith⟩
  have hq2 : q2 = c / 2 := by
    have : (334 : ℚ) * q2 = 167 * c := by rw [hu]; exact_mod_cast hc
    linarith
  have hq3 : q3 = d / 2 := by
    have : (334 : ℚ) * q3 = 167 * d := by rw [hw]; exact_mod_cast hd
    linarith
  have hq0 : q0 = t0 / 2 := by linarith
  have hq1 : q1 = t1 / 2 := by linarith
  have E1 : t0 ^ 2 + t1 ^ 2 + 167 * c ^ 2 + 167 * d ^ 2 = 4 * n := by
    have : ((t0 ^ 2 + t1 ^ 2 + 167 * c ^ 2 + 167 * d ^ 2 : ℤ) : ℚ) = ((4 * n : ℤ) : ℚ) := by
      push_cast; rw [← hn, hq0, hq1, hq2, hq3]; ring
    exact_mod_cast this
  have E2 : (t0 + 1) ^ 2 + t1 ^ 2 + 167 * (c + 1) ^ 2 + 167 * d ^ 2 = 4 * n' := by
    have : (((t0 + 1) ^ 2 + t1 ^ 2 + 167 * (c + 1) ^ 2 + 167 * d ^ 2 : ℤ) : ℚ) = ((4 * n' : ℤ) : ℚ) := by
      push_cast; rw [← hn', hq0, hq1, hq2, hq3]; ring
    exact_mod_cast this
  have Z1 : ((t0 : ZMod 4)) ^ 2 + (t1 : ZMod 4) ^ 2 + 3 * (c : ZMod 4) ^ 2 + 3 * (d : ZMod 4) ^ 2 = 0 := by
    have := congrArg (Int.cast : ℤ → ZMod 4) E1; push_cast at this
    rw [show (167 : ZMod 4) = 3 by decide, show (4 : ZMod 4) = 0 by decide, zero_mul] at this; exact this
  have Z2 : ((t0 : ZMod 4) + 1) ^ 2 + (t1 : ZMod 4) ^ 2 + 3 * ((c : ZMod 4) + 1) ^ 2 + 3 * (d : ZMod 4) ^ 2 = 0 := by
    have := congrArg (Int.cast : ℤ → ZMod 4) E2; push_cast at this
    rw [show (167 : ZMod 4) = 3 by decide, show (4 : ZMod 4) = 0 by decide, zero_mul] at this; exact this
  obtain ⟨p1, p2⟩ := parity4 _ _ _ _ Z1 Z2
  obtain ⟨a, ha⟩ := two_dvd_of_zmod4 (x := t0 - c) (by push_cast; exact p1)
  obtain ⟨b, hb⟩ := two_dvd_of_zmod4 (x := t1 - d) (by push_cast; exact p2)
  refine ⟨a, b, c, d, ?_, ?_, hq2, hq3⟩
  · rw [hq0]; have : (t0 : ℚ) = 2 * a + c := by exact_mod_cast (by linarith : t0 = 2 * a + c)
    rw [this]; ring
  · rw [hq1]; have : (t1 : ℚ) = 2 * b + d := by exact_mod_cast (by linarith : t1 = 2 * b + d)
    rw [this]; ring


/-! ## Integrality and maximality -/

open Polynomial in
/-- The reduced norm of `B`. -/
def nrd (x : B) : ℚ := x.re ^ 2 + x.imI ^ 2 + 167 * x.imJ ^ 2 + 167 * x.imK ^ 2

theorem algebraMap_eq_mk (r : ℚ) : algebraMap ℚ B r = (⟨r, 0, 0, 0⟩ : B) := by ext <;> simp

/-- `x² − trd(x) x + nrd(x) = 0`. -/
theorem sq_sub (x : B) : x * x - (2 * x.re : ℚ) • x + algebraMap ℚ B (nrd x) = 0 := by
  rw [algebraMap_eq_mk]
  ext <;> simp [nrd, Algebra.smul_def, algebraMap_eq_mk] <;> ring

theorem int_of_isIntegral {r : ℚ} (h : IsIntegral ℤ r) : ∃ m : ℤ, r = m := by
  obtain ⟨m, hm⟩ := IsIntegrallyClosed.isIntegral_iff.mp h
  exact ⟨m, by rw [← hm]; simp⟩

open Polynomial in
/-- **Integral elements have integral trace and norm** (through the minimal polynomial over `ℚ` and Gauss's lemma,
`Polynomial.isIntegral_coeff_of_dvd`). -/
theorem trd_nrd_int (x : B) (hx : IsIntegral ℤ x) : (∃ m : ℤ, 2 * x.re = m) ∧ ∃ m : ℤ, nrd x = m := by
  by_cases hr : x ∈ (algebraMap ℚ B).range
  · obtain ⟨r, rfl⟩ := hr
    have hri : IsIntegral ℤ r :=
      (isIntegral_algHom_iff ((Algebra.ofId ℚ B).restrictScalars ℤ) (algebraMap ℚ B).injective).mp hx
    obtain ⟨m, hm⟩ := int_of_isIntegral hri
    rw [algebraMap_eq_mk]
    exact ⟨⟨2 * m, by simp [hm]⟩, ⟨m ^ 2, by simp [nrd, hm]⟩⟩
  · set q : ℚ[X] := X ^ 2 + C (-(2 * x.re)) * X + C (nrd x) with hq
    have hqm : q.Monic := by rw [hq]; monicity!
    have hqd : q.natDegree = 2 := by rw [hq]; compute_degree!
    have hq0 : aeval x q = 0 := by
      have := sq_sub x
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
    have e0 : q.coeff 0 = nrd x := by rw [hq]; simp
    rw [e1] at c1; rw [e0] at c0
    obtain ⟨m1, hm1⟩ := int_of_isIntegral c1
    obtain ⟨m0, hm0⟩ := int_of_isIntegral c0
    exact ⟨⟨-m1, by push_cast; linarith⟩, ⟨m0, hm0⟩⟩

/-- **Elements of an order are integral over `ℤ`** (an order is a finitely generated `ℤ`-subalgebra). -/
theorem isIntegral_of_isOrder {Λ : Submodule ℤ B} (hΛ : IsOrder Λ) {x : B} (hx : x ∈ Λ) : IsIntegral ℤ x := by
  let S : Subalgebra ℤ B :=
    { carrier := Λ
      mul_mem' := fun ha hb => hΛ.mul_mem ha hb
      add_mem' := fun ha hb => Λ.add_mem ha hb
      algebraMap_mem' := fun n => by
        rw [Algebra.algebraMap_eq_smul_one]; exact Λ.smul_mem n hΛ.one_mem }
  have hS : (Subalgebra.toSubmodule S).FG := by
    have : Subalgebra.toSubmodule S = Λ := by ext; rfl
    rw [this]; exact hΛ.fg
  exact IsIntegral.of_mem_of_fg S hS x hx

/-- **`O` is a maximal order.** -/
theorem isMaximalOrder_O : IsMaximalOrder O := by
  refine ⟨isOrder_O, fun Λ hΛ hle => le_antisymm (fun x hx => ?_) hle⟩
  have hO : ∀ y ∈ O, y ∈ Λ := fun y hy => hle hy
  have he : ∀ z ∈ basisSet, z ∈ O := fun z hz => Submodule.subset_span hz
  have hint : ∀ y ∈ Λ, (∃ m : ℤ, 2 * y.re = m) ∧ ∃ m : ℤ, nrd y = m := fun y hy =>
    trd_nrd_int y (isIntegral_of_isOrder hΛ hy)
  have hm : ∀ z ∈ basisSet, x * z ∈ Λ := fun z hz => hΛ.mul_mem hx (hO z (he z hz))
  obtain ⟨⟨t0, ht0⟩, ⟨n, hn⟩⟩ := hint x hx
  obtain ⟨⟨t1, ht1⟩, -⟩ := hint _ (hm e1 (by simp [basisSet]))
  obtain ⟨⟨t2, ht2⟩, -⟩ := hint _ (hm e2 (by simp [basisSet]))
  obtain ⟨⟨t3, ht3⟩, -⟩ := hint _ (hm e3 (by simp [basisSet]))
  obtain ⟨-, ⟨n', hn'⟩⟩ := hint _ (Λ.add_mem hx (hO e2 (he e2 (by simp [basisSet]))))
  simp [e1, e2, e3] at ht1 ht2 ht3
  simp [nrd, e2] at hn hn'
  obtain ⟨a, b, c, d, h0, h1, h2, h3⟩ := coords_of_integral x.re x.imI x.imJ x.imK ⟨t0, ht0⟩
    ⟨-t1, by push_cast; linarith⟩ ⟨t2, by linarith⟩ ⟨-t3, by push_cast; linarith⟩ ⟨n, by rw [← hn]⟩
    ⟨n', by rw [← hn']; ring⟩
  have hx' : x = a • e0 + b • e1 + c • e2 + d • e3 := by
    ext <;> simp [e0, e1, e2, e3, h0, h1, h2, h3] <;> ring
  rw [hx']; exact comb_mem a b c d

/-- `O` is an Eichler order of level 1. -/
theorem isEichlerOrder_O : IsEichlerOrder O 1 :=
  ⟨O, O, isMaximalOrder_O, isMaximalOrder_O, (inf_idem O).symm, AddSubgroup.relIndex_self _⟩


open RH.Thesis.Ricci.CMOrders in
theorem BB41_eq : RH.Thesis.Ricci.CMOrders.BB 41 = B := by
  show QuaternionAlgebra ℚ (-1) 0 (-(4 * ((41 : ℤ) : ℚ) + 3)) = QuaternionAlgebra ℚ (-1) 0 (-167)
  norm_num

/-- Maximality of the span of `1, i, (1 + j)/2, (i + k)/2` in `ℍ[ℚ, −1, c]` for any parameter `c = −167`. -/
theorem isMaximalOrder_span (c : ℚ) (hc : c = -167) :
    IsMaximalOrder (Submodule.span ℤ ({⟨1, 0, 0, 0⟩, ⟨0, 1, 0, 0⟩, ⟨1 / 2, 0, 1 / 2, 0⟩, ⟨0, 1 / 2, 0, 1 / 2⟩} :
      Set ℍ[ℚ, -1, c])) := by
  subst hc; exact isMaximalOrder_O

open RH.Thesis.Ricci.CMOrders in
/-- **The sealed order `Lam1 41` (`RH.Thesis.Ricci.CMOrders`) is a maximal order** of `BB 41 = ℍ[ℚ, −1, −(4·41 + 3)]
`= ℍ[ℚ, −1, −167]`. -/
theorem isMaximalOrder_Lam1_41 : IsMaximalOrder (Lam1 41) :=
  isMaximalOrder_span (-(4 * ((41 : ℤ) : ℚ) + 3)) (by norm_num)

open RH.Thesis.Ricci.CMOrders in
theorem isEichlerOrder_Lam1_41 : IsEichlerOrder (Lam1 41) 1 :=
  ⟨Lam1 41, Lam1 41, isMaximalOrder_Lam1_41, isMaximalOrder_Lam1_41, (inf_idem _).symm, AddSubgroup.relIndex_self _⟩

end RH.Order167

