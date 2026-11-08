import Definitions.Def_QuaternionAlgebra_Order
import Mathlib.Algebra.Quaternion
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Tactic

/-!
# The order `ℤ⟨1, i, (1 + j)/2, (i + k)/2⟩` in `ℍ[ℚ, −1, −167]` (2026-11-06)

Tom: "go for it". First step towards a `Bridge167` instance (`Definitions/Def_RH_Thesis_Bridge167.lean`, the unproved
link between FLT's class sets and `brandt167`). `B = ℍ[ℚ, −1, −167]` (`i² = −1`, `j² = −167`, `k = ij`, definite:
`definite`). `O = span_ℤ {1, i, (1 + j)/2, (i + k)/2}`; `basis_mul_mem` (the 16 basis products are integer combinations
of the basis; coefficients from Sage, every identity kernel-checked), **`isOrder_O`**: `O` is an order (FLT's
`IsOrder`: `1 ∈ O`, closed under products, spans `B` over `ℚ`, finitely generated). Sage (not kernel-checked): the
discriminant of `O` is 167, so `O` is maximal. `coords_of_integral` (with `dvd_of_sq_add_sq`, `parity4`): integral
traces against the basis and integral norms of `x`, `x + e₂` force `x ∈ O`, the arithmetic half of maximality. Open for
`Bridge167`: `IsMaximalOrder O` (the integrality half: elements of an order have integral `trd`, `nrd`) (`IsEichlerOrder O 1`),
`IsDefiniteRamifiedExactlyAt (−1) (−167) 167`, the class set `≃ Fin 15`, and FLT's `T₂` on it `= brandt167`.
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


end RH.Order167

#print axioms RH.Order167.coords_of_integral
#print axioms RH.Order167.isOrder_O
