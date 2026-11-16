-- VENDORED from intake/raw/plans_2026-11-07/fold_rungs/MaximalLam0.lean@14912453 (whole file, sealed as it is; source sha256 68eb73153b83b7a1b1b66dc3df9d926b47fe6d5babaae7adcea23a885ff43e21): only the import lines are mapped to the
-- build's modules.
-- Generator: scripts/seal_whole.py. Do not edit; regenerate.
import Mathlib
import Vendor.Nov06.MaximalLam1
import Theorems.Thm_RH_Thesis_Ricci_CMOrders_isOrder_Lam0
import Theorems.Thm_RH_Thesis_Ricci_CMOrders_mem_Lam0

/-!
# The `j = 0` vertex: maximality of `Lam0` and its Gross lattice

For an odd prime `p = 3m + 2`, the sealed order `Lam0 m = ℤ⟨1, (1 + i)/2, (j + k)/2, (i + k)/3⟩` of
`BA m = ℍ[ℚ, −3, −p]` is a maximal order (`isMaximalOrder_Lam0`). It contains `(1 + i)/2`, a sixth root of unity, so it
is the endomorphism ring of the supersingular curve with `j = 0`. The proof follows `isMaximalOrder_Lam1`: an element of an
order containing `Lam0 m` has integral traces against the basis and integral norm. The `p`-part of the denominators dies
because `−3` is not a square mod `p` (`sq_ne_neg_three`, from an element of order `3` in `(ℤ/p)ˣ`), and the `2`- and
`3`-parts die by a congruence mod `4` and the relation `p ≡ 2 (mod 3)`.

Its Gross lattice `{2x − Tr x : x ∈ Lam0 m}` is the set of `(b + 2d/3) i + c j + (c + 2d/3) k` for `b, c, d ∈ ℤ`, with norm
form `Q(b, c, d) = 3b² + 4bd + 4p c² + 4p cd + 4(m + 1) d²`, Gram determinant `4p²`, and the plane `c = 0` of
determinant `4p`. Its successive minima are `3, 4m + 3, 4m + 3`, attained by `(−1, 0, 0)`, `(−1, −1, 1)`, `(−1, −1, 2)`,
which form a basis. At the Leech prime `23` (`m = 7`) the minima are `3, 31, 31`; at `167` (`m = 55`) they are
`3, 223, 223`.
-/

set_option autoImplicit false

open scoped Quaternion
open QuaternionAlgebra Polynomial RH.Thesis.Ricci.CMOrders Matrix

namespace RH.MaximalLam0

/-! ## `−3` is not a square mod `p ≡ 2 (mod 3)` -/

/-- **`−3` is not a square mod an odd prime `p ≡ 2 (mod 3)`.** A square root `z` of `−3` gives `ω = (z − 1)/2` of order `3`
in `(ℤ/p)ˣ`, forcing `3 ∣ p − 1`.
Proof path: kills the `p`-part of the denominators in the maximality of `Lam0`. -/
theorem sq_ne_neg_three (p : ℕ) [hp : Fact p.Prime] (hp3 : p % 3 = 2) (hp2 : p ≠ 2) (z : ZMod p) :
    z ^ 2 ≠ -3 := by
  intro hz
  have hne : ∀ n : ℕ, n ≤ 3 → 1 ≤ n → ((n : ℕ) : ZMod p) ≠ 0 := by
    intro n hn3 hn1 h
    rw [CharP.cast_eq_zero_iff (ZMod p) p] at h
    have h1 := Nat.le_of_dvd (by omega) h
    have h2 := hp.out.two_le
    interval_cases n <;> omega
  have h2 : (2 : ZMod p) ≠ 0 := by exact_mod_cast hne 2 (by norm_num) (by norm_num)
  have h3 : (3 : ZMod p) ≠ 0 := by exact_mod_cast hne 3 (by norm_num) (by norm_num)
  set ω : ZMod p := (z - 1) / 2 with hωdef
  have h2ω : 2 * ω = z - 1 := mul_div_cancel₀ _ h2
  have h4 : (2 * 2 : ZMod p) * (ω ^ 2 + ω + 1) = 0 := by
    linear_combination (2 * ω + z + 1) * h2ω + hz
  have hω : ω ^ 2 + ω + 1 = 0 := by
    rcases mul_eq_zero.1 h4 with h | h
    · exact absurd h (mul_ne_zero h2 h2)
    · exact h
  have hω3 : ω ^ 3 = 1 := by linear_combination (ω - 1) * hω
  have hω1 : ω ≠ 1 := by
    intro h; rw [h] at hω; apply h3; linear_combination hω
  have hord : orderOf ω = 3 := orderOf_eq_prime hω3 hω1
  have hω0 : ω ≠ 0 := by
    intro h; rw [h] at hω3; simp at hω3
  have hdvd : orderOf ω ∣ p - 1 := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hω0)
  rw [hord] at hdvd
  omega

/-- `w² + 3u² ≡ 0 (mod p)` forces `p ∣ u`, `p ∣ w` for an odd prime `p ≡ 2 (mod 3)`. -/
theorem dvd_of_sq_add_three_sq (p : ℕ) [Fact p.Prime] (hp3 : p % 3 = 2) (hp2 : p ≠ 2) (u w : ℤ)
    (h : (p : ℤ) ∣ w ^ 2 + 3 * u ^ 2) : (p : ℤ) ∣ u ∧ (p : ℤ) ∣ w := by
  have hz : ((w : ZMod p)) ^ 2 + 3 * ((u : ZMod p)) ^ 2 = 0 := by
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr h
    push_cast at this; exact this
  have hu : (u : ZMod p) = 0 := by
    by_contra hu
    apply sq_ne_neg_three p hp3 hp2 ((w : ZMod p) / u)
    field_simp
    linear_combination hz
  have hw : (w : ZMod p) = 0 := by
    have : (w : ZMod p) ^ 2 = 0 := by rw [hu] at hz; simpa using hz
    exact pow_eq_zero_iff two_ne_zero |>.mp this
  exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hu, (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hw⟩

theorem parity4 : ∀ t0 s c d P : ZMod 4, (P = 1 ∨ P = 3) → (c + d = 0 ∨ c + d = 2) →
    3 * t0 ^ 2 + s ^ 2 + 3 * P * c ^ 2 + P * d ^ 2 = 0 → (t0 - s = 0 ∨ t0 - s = 2) := by decide

theorem two_mul_zmod4 : ∀ e : ZMod 4, 2 * e = 0 ∨ 2 * e = 2 := by decide

/-- **The arithmetic of maximality, for an odd prime `p ≡ 2 (mod 3)`.** Rationals `q₀, q₁, q₂, q₃` with integral
`2q₀`, `q₀ − 3q₁`, `p(q₂ + 3q₃)`, `2(q₁ + p q₃)` and `q₀² + 3q₁² + p q₂² + 3p q₃²` are the coordinates of a point of
`Lam0`: `q₀ = a + b/2`, `q₁ = b/2 + d/3`, `q₂ = c/2`, `q₃ = c/2 + d/3` for integers `a, b, c, d`.
Proof path: the integrality conditions that pin an element of an order above `Lam0` inside `Lam0`. -/
theorem coords_of_integral (p : ℕ) [hp : Fact p.Prime] (hp3 : p % 3 = 2) (hp2 : p ≠ 2) (q0 q1 q2 q3 : ℚ)
    (h0 : ∃ t : ℤ, 2 * q0 = t) (h1 : ∃ t : ℤ, q0 - 3 * q1 = t)
    (h2 : ∃ t : ℤ, p * (q2 + 3 * q3) = t) (h3 : ∃ t : ℤ, 2 * (q1 + p * q3) = t)
    (hn : ∃ n : ℤ, q0 ^ 2 + 3 * q1 ^ 2 + p * q2 ^ 2 + 3 * p * q3 ^ 2 = n) :
    ∃ a b c d : ℤ, q0 = a + b / 2 ∧ q1 = b / 2 + d / 3 ∧ q2 = c / 2 ∧ q3 = c / 2 + d / 3 := by
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have hp0' : (p : ℤ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  obtain ⟨t0, ht0⟩ := h0; obtain ⟨t1, ht1⟩ := h1; obtain ⟨T2, hT2⟩ := h2; obtain ⟨T3, hT3⟩ := h3
  obtain ⟨N, hN⟩ := hn
  obtain ⟨s, hs⟩ : ∃ s : ℤ, s = t0 - 2 * t1 := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w : ℤ, w = 3 * T3 - s := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u : ℤ, u = 2 * T2 - w := ⟨_, rfl⟩
  have hq1 : 6 * q1 = s := by rw [hs]; push_cast; linarith
  have hq3 : 6 * p * q3 = w := by rw [hw, hs]; push_cast; linarith
  have hq2 : 2 * p * q2 = u := by rw [hu, hw, hs]; push_cast; linarith
  have hE : 3 * p * t0 ^ 2 + p * s ^ 2 + 3 * u ^ 2 + w ^ 2 = 12 * p * N := by
    have : ((3 * p * t0 ^ 2 + p * s ^ 2 + 3 * u ^ 2 + w ^ 2 : ℤ) : ℚ) = ((12 * p * N : ℤ) : ℚ) := by
      push_cast
      rw [← ht0, ← hq1, ← hq2, ← hq3, ← hN]
      ring
    exact_mod_cast this
  obtain ⟨⟨c, hc⟩, ⟨d, hd⟩⟩ := dvd_of_sq_add_three_sq p hp3 hp2 u w
    ⟨12 * N - 3 * t0 ^ 2 - s ^ 2, by linear_combination hE⟩
  have hq2' : q2 = c / 2 := by
    have : (p : ℚ) * (2 * q2) = p * c := by
      have := hq2; rw [hc] at this; push_cast at this; linear_combination this
    have := mul_left_cancel₀ hp0 this; linarith
  have hq3' : q3 = d / 6 := by
    have : (p : ℚ) * (6 * q3) = p * d := by
      have := hq3; rw [hd] at this; push_cast at this; linear_combination this
    have := mul_left_cancel₀ hp0 this; linarith
  have E1 : 3 * t0 ^ 2 + s ^ 2 + 3 * p * c ^ 2 + p * d ^ 2 = 12 * N := by
    have h' : (p : ℤ) * (3 * t0 ^ 2 + s ^ 2 + 3 * p * c ^ 2 + p * d ^ 2) = p * (12 * N) := by
      rw [hc, hd] at hE; linear_combination hE
    exact mul_left_cancel₀ hp0' h'
  have R1 : (p : ℤ) * (c + d) = 2 * T2 := by linear_combination (-1 : ℤ) * hc + (-1 : ℤ) * hd + hu
  have hodd : Odd (p : ℤ) := by
    have := hp.out.odd_of_ne_two hp2
    exact_mod_cast this
  have heven : Even (c + d) := by
    have h' : Even ((p : ℤ) * (c + d)) := ⟨T2, by rw [R1]; ring⟩
    rcases Int.even_mul.mp h' with h'' | h''
    · exact absurd h'' (Int.not_even_iff_odd.mpr hodd)
    · exact h''
  obtain ⟨e, he⟩ := heven
  obtain ⟨r, hr⟩ : ∃ r : ℤ, (p : ℤ) = 3 * r + 2 := ⟨(p / 3 : ℕ), by have := Nat.div_add_mod p 3; omega⟩
  obtain ⟨f, hf⟩ : ∃ f : ℤ, s + 2 * d = 3 * f := ⟨T3 - r * d, by
    have h' : (p : ℤ) * d = 3 * T3 - s := by rw [← hd, hw]
    rw [hr] at h'; linear_combination h'⟩
  have hp4 : ((p : ℤ) : ZMod 4) = 1 ∨ ((p : ℤ) : ZMod 4) = 3 := by
    obtain ⟨k, hk⟩ := hodd
    rw [hk]; push_cast
    rcases (by omega : k % 2 = 0 ∨ k % 2 = 1) with h | h
    · left
      obtain ⟨j, rfl⟩ : ∃ j, k = 2 * j := ⟨k / 2, by omega⟩
      push_cast; ring_nf; rw [show (4 : ZMod 4) = 0 by decide]; ring
    · right
      obtain ⟨j, rfl⟩ : ∃ j, k = 2 * j + 1 := ⟨k / 2, by omega⟩
      push_cast; ring_nf; rw [show (4 : ZMod 4) = 0 by decide]; ring
  have Z1 : 3 * (t0 : ZMod 4) ^ 2 + (s : ZMod 4) ^ 2 + 3 * ((p : ℤ) : ZMod 4) * (c : ZMod 4) ^ 2
      + ((p : ℤ) : ZMod 4) * (d : ZMod 4) ^ 2 = 0 := by
    have := congrArg (Int.cast : ℤ → ZMod 4) E1; push_cast at this
    rw [show (12 : ZMod 4) = 0 by decide, zero_mul] at this
    push_cast; exact this
  have Zcd : (c : ZMod 4) + d = 0 ∨ (c : ZMod 4) + d = 2 := by
    have : ((c + d : ℤ) : ZMod 4) = 2 * (e : ZMod 4) := by rw [he]; push_cast; ring
    push_cast at this; rw [this]; exact two_mul_zmod4 _
  obtain ⟨g, hg⟩ := RH.MaximalLam1.two_dvd_of_zmod4_vendored (x := t0 - s)
    (by push_cast; exact parity4 _ _ _ _ _ hp4 Zcd Z1)
  refine ⟨f + g - e, f - d + c, c, e - 2 * c, ?_, ?_, ?_, ?_⟩
  · have e1 : (t0 : ℚ) = s + 2 * g := by exact_mod_cast (by linarith : t0 = s + 2 * g)
    have e2 : (s : ℚ) = 3 * f - 2 * d := by exact_mod_cast (by linarith : s = 3 * f - 2 * d)
    have e3 : (c : ℚ) + d = 2 * e := by exact_mod_cast (by linarith : c + d = 2 * e)
    push_cast; linarith
  · have e2 : (s : ℚ) = 3 * f - 2 * d := by exact_mod_cast (by linarith : s = 3 * f - 2 * d)
    have e3 : (c : ℚ) + d = 2 * e := by exact_mod_cast (by linarith : c + d = 2 * e)
    push_cast; linarith
  · exact hq2'
  · have e3 : (c : ℚ) + d = 2 * e := by exact_mod_cast (by linarith : c + d = 2 * e)
    push_cast; linarith

/-! ## Integrality in `BA m` -/

variable (m : ℤ)

/-- The reduced norm of `BA m = ℍ[ℚ, −3, −(3m + 2)]`. -/
def nrd0 (x : BA m) : ℚ :=
  x.re ^ 2 + 3 * x.imI ^ 2 + (3 * (m : ℚ) + 2) * x.imJ ^ 2 + 3 * (3 * (m : ℚ) + 2) * x.imK ^ 2

theorem algebraMap_eq_mk0 (r : ℚ) : algebraMap ℚ (BA m) r = (⟨r, 0, 0, 0⟩ : BA m) := by ext <;> simp

theorem sq_sub0 (x : BA m) : x * x - (2 * x.re : ℚ) • x + algebraMap ℚ (BA m) (nrd0 m x) = 0 := by
  rw [algebraMap_eq_mk0]
  ext <;> simp [nrd0, Algebra.smul_def, algebraMap_eq_mk0] <;> ring

/-- **Integral elements of `BA m` have integral trace and norm.** -/
theorem trd_nrd_int0 (x : BA m) (hx : IsIntegral ℤ x) :
    (∃ n : ℤ, 2 * x.re = n) ∧ ∃ n : ℤ, nrd0 m x = n := by
  by_cases hr : x ∈ (algebraMap ℚ (BA m)).range
  · obtain ⟨r, rfl⟩ := hr
    have hri : IsIntegral ℤ r :=
      (isIntegral_algHom_iff ((Algebra.ofId ℚ (BA m)).restrictScalars ℤ) (algebraMap ℚ (BA m)).injective).mp hx
    obtain ⟨n, hn⟩ := RH.MaximalLam1.int_of_isIntegral_vendored hri
    rw [algebraMap_eq_mk0]
    exact ⟨⟨2 * n, by simp [hn]⟩, ⟨n ^ 2, by simp [nrd0, hn]⟩⟩
  · set q : ℚ[X] := X ^ 2 + C (-(2 * x.re)) * X + C (nrd0 m x) with hq
    have hqm : q.Monic := by rw [hq]; monicity!
    have hqd : q.natDegree = 2 := by rw [hq]; compute_degree!
    have hq0 : aeval x q = 0 := by
      have := sq_sub0 m x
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
    have e0 : q.coeff 0 = nrd0 m x := by rw [hq]; simp
    rw [e1] at c1; rw [e0] at c0
    obtain ⟨n1, hn1⟩ := RH.MaximalLam1.int_of_isIntegral_vendored c1
    obtain ⟨n0, hn0⟩ := RH.MaximalLam1.int_of_isIntegral_vendored c0
    exact ⟨⟨-n1, by push_cast; linarith⟩, ⟨n0, hn0⟩⟩

/-! ## Maximality -/

/-- **`Lam0 m` is a maximal order of `ℍ[ℚ, −3, −p]` for every odd prime `p = 3m + 2`.**
Proof path: the endomorphism ring of the `j = 0` vertex of the Brandt module at `p ≡ 2 (mod 3)`, the order whose Gross
lattice is the per-vertex lattice there. -/
theorem isMaximalOrder_Lam0 (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (hpm : (p : ℤ) = 3 * m + 2) :
    IsMaximalOrder (Lam0 m) := by
  have hp3 : p % 3 = 2 := by omega
  have hP : (3 * (m : ℚ) + 2) = p := by exact_mod_cast hpm.symm
  refine ⟨isOrder_Lam0 m, fun Λ hΛ hle => le_antisymm (fun x hx => ?_) hle⟩
  have hf : ∀ z ∈ ({e0 m, e1 m, e2 m, e3 m} : Set (BA m)), z ∈ Λ := fun z hz => hle (Submodule.subset_span hz)
  have hint : ∀ y ∈ Λ, (∃ n : ℤ, 2 * y.re = n) ∧ ∃ n : ℤ, nrd0 m y = n := fun y hy =>
    trd_nrd_int0 m y (RH.MaximalLam1.isIntegral_of_isOrder_vendored hΛ hy)
  obtain ⟨⟨t0, ht0⟩, ⟨n, hn⟩⟩ := hint x hx
  obtain ⟨⟨t1, ht1⟩, -⟩ := hint _ (hΛ.mul_mem hx (hf (e1 m) (by simp)))
  obtain ⟨⟨t2, ht2⟩, -⟩ := hint _ (hΛ.mul_mem hx (hf (e2 m) (by simp)))
  obtain ⟨⟨t3, ht3⟩, -⟩ := hint _ (hΛ.mul_mem hx (hf (e3 m) (by simp)))
  simp [e1, e2, e3] at ht1 ht2 ht3
  simp [nrd0] at hn
  obtain ⟨a, b, c, d, h0, h1, h2, h3⟩ := coords_of_integral p hp3 hp2 x.re x.imI x.imJ x.imK ⟨t0, ht0⟩
    ⟨t1, by linear_combination ht1⟩ ⟨-t2, by rw [← hP]; push_cast; linear_combination -ht2⟩
    ⟨-t3, by rw [← hP]; push_cast; linear_combination -ht3⟩ ⟨n, by rw [← hP]; linear_combination hn⟩
  rw [mem_Lam0]
  exact ⟨a, b, c, d, by ext <;> simp [e0, e1, e2, e3, h0, h1, h2, h3] <;> ring⟩

/-! ## The Gross lattice of the `j = 0` vertex -/

/-- The Gross map `x ↦ 2x − Tr x` on `BA m`, in coordinates. -/
def gross0 (x : BA m) : BA m := ⟨0, 2 * x.imI, 2 * x.imJ, 2 * x.imK⟩

/-- The Gross vector `(b + 2d/3) i + c j + (c + 2d/3) k`. -/
def grossVec0 (b c d : ℤ) : BA m := ⟨0, b + 2 * d / 3, c, c + 2 * d / 3⟩

/-- **The Gross lattice of `Lam0 m` is `{(b + 2d/3) i + c j + (c + 2d/3) k : b, c, d ∈ ℤ}`.**
Proof path: the per-vertex lattice of the Brandt module at the `j = 0` vertex. -/
theorem mem_grossLattice0_iff (y : BA m) :
    (∃ x ∈ Lam0 m, gross0 m x = y) ↔ ∃ b c d : ℤ, y = grossVec0 m b c d := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨a, b, c, d, rfl⟩ := mem_Lam0.1 hx
    refine ⟨b, c, d, ?_⟩
    ext <;> simp [gross0, grossVec0, e0, e1, e2, e3] <;> ring
  · rintro ⟨b, c, d, rfl⟩
    refine ⟨b • e1 m + c • e2 m + d • e3 m, mem_Lam0.2 ⟨0, b, c, d, by simp⟩, ?_⟩
    ext <;> simp [gross0, grossVec0, e1, e2, e3] <;> ring

/-- The integer norm form of the `j = 0` Gross lattice, `p = 3m + 2`. -/
def grossQ0 (b c d : ℤ) : ℤ :=
  3 * b ^ 2 + 4 * b * d + 4 * (3 * m + 2) * c ^ 2 + 4 * (3 * m + 2) * c * d + 4 * (m + 1) * d ^ 2

/-- **The norm on the `j = 0` Gross lattice is `Q(b, c, d) = 3b² + 4bd + 4p c² + 4p cd + 4(m + 1) d²`.**
Proof path: the ternary form whose theta series is the weight-`3/2` form at the `j = 0` vertex. -/
theorem nrd0_grossVec0 (b c d : ℤ) : nrd0 m (grossVec0 m b c d) = (grossQ0 m b c d : ℚ) := by
  simp [nrd0, grossVec0, grossQ0]
  ring

/-- The Gram matrix of the `j = 0` Gross lattice in the coordinates `(b, c, d)`. -/
def grossGram0 : Matrix (Fin 3) (Fin 3) ℤ :=
  !![3, 0, 2; 0, 4 * (3 * m + 2), 2 * (3 * m + 2); 2, 2 * (3 * m + 2), 4 * (m + 1)]

theorem grossQ0_eq_gram (b c d : ℤ) : grossQ0 m b c d = ![b, c, d] ⬝ᵥ (grossGram0 m *ᵥ ![b, c, d]) := by
  simp [grossQ0, grossGram0, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  ring

/-- **The Gram determinant is `4p²`.**
Proof path: the discriminant of the Gross lattice at the `j = 0` vertex. -/
theorem det_grossGram0 : (grossGram0 m).det = 4 * (3 * m + 2) ^ 2 := by
  simp [grossGram0, Matrix.det_fin_three]
  ring

/-- **The plane `c = 0` has determinant `4p`.**
Proof path: the rank-2 sublattice of determinant `4p` that marks an `𝔽ₚ`-rational vertex. -/
theorem det_grossPlane0 :
    (!![3, 2; 2, 4 * (m + 1)] : Matrix (Fin 2) (Fin 2) ℤ).det = 4 * (3 * m + 2) := by
  simp [Matrix.det_fin_two]; ring

/-- `3Q = (3b + 2d)² + 3p c² + p (3c + 2d)²`. -/
theorem three_mul_grossQ0 (b c d : ℤ) :
    3 * grossQ0 m b c d = (3 * b + 2 * d) ^ 2 + 3 * (3 * m + 2) * c ^ 2 + (3 * m + 2) * (3 * c + 2 * d) ^ 2 := by
  unfold grossQ0; ring

theorem one_le_sq {x : ℤ} (hx : x ≠ 0) : 1 ≤ x ^ 2 := by
  have := sq_pos_of_ne_zero hx; omega

/-- **Second minimum `4m + 3`.** Every vector off the line `ℤ · i` (that is, `(c, d) ≠ 0`) has norm at least `4m + 3`.
Proof path: at the `j = 0` vertex, `D₂ = (4p + 1)/3`. -/
theorem fourm3_le_grossQ0 (hm : 0 ≤ m) {b c d : ℤ} (h : (c, d) ≠ (0, 0)) : 4 * m + 3 ≤ grossQ0 m b c d := by
  have key := three_mul_grossQ0 m b c d
  have hP : 0 ≤ 3 * m + 2 := by linarith
  suffices 12 * m + 9 ≤ 3 * grossQ0 m b c d by linarith
  rw [key]
  by_cases hc : c = 0
  · subst hc
    have hd : d ≠ 0 := by rintro rfl; exact h rfl
    by_cases hu : 3 * b + 2 * d = 0
    · obtain ⟨k, rfl⟩ : ∃ k, d = 3 * k := ⟨d / 3, by omega⟩
      have hk : k ≠ 0 := by rintro rfl; exact hd (by ring)
      nlinarith [one_le_sq hk, sq_nonneg (3 * b + 2 * (3 * k)),
        mul_le_mul_of_nonneg_left (one_le_sq hk) hP]
    · nlinarith [one_le_sq hu, one_le_sq hd, mul_le_mul_of_nonneg_left (one_le_sq hd) hP]
  · by_cases hv : 3 * c + 2 * d = 0
    · obtain ⟨k, hk⟩ : ∃ k, c = 2 * k := ⟨c / 2, by omega⟩
      have hk0 : k ≠ 0 := by rintro rfl; exact hc (by simpa using hk)
      rw [hv]; subst hk
      nlinarith [one_le_sq hk0, sq_nonneg (3 * b + 2 * d), mul_le_mul_of_nonneg_left (one_le_sq hk0) hP]
    · by_cases hu : 3 * b + 2 * d = 0
      · obtain ⟨k, hk⟩ : ∃ k, d = 3 * k := ⟨d / 3, by omega⟩
        have hv' : c + 2 * k ≠ 0 := by intro h'; apply hv; rw [hk]; linarith
        have h9 : (3 * c + 2 * d) ^ 2 = 9 * (c + 2 * k) ^ 2 := by rw [hk]; ring
        rw [hu, h9]
        nlinarith [one_le_sq hv', one_le_sq hc, mul_le_mul_of_nonneg_left (one_le_sq hv') hP,
          mul_le_mul_of_nonneg_left (one_le_sq hc) hP]
      · nlinarith [one_le_sq hu, mul_le_mul_of_nonneg_left (one_le_sq hc) hP,
          mul_le_mul_of_nonneg_left (one_le_sq hv) hP]

/-- **First minimum `3`.** Every nonzero vector of the `j = 0` Gross lattice has norm at least `3`.
Proof path: the shortest vector at the `j = 0` vertex is `i`, of norm `3`. -/
theorem three_le_grossQ0 (hm : 0 ≤ m) {b c d : ℤ} (h : (b, c, d) ≠ (0, 0, 0)) : 3 ≤ grossQ0 m b c d := by
  by_cases hcd : (c, d) = (0, 0)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hcd
    have hb : b ≠ 0 := by rintro rfl; exact h rfl
    unfold grossQ0; nlinarith [one_le_sq hb]
  · have := fourm3_le_grossQ0 m hm (b := b) hcd; linarith

/-- **The minimal vectors:** `Q(−1, 0, 0) = 3`, `Q(−1, −1, 1) = Q(−1, −1, 2) = 4m + 3`, and these three vectors form a
basis of `ℤ³` (determinant `1`). So the successive minima are `3, 4m + 3, 4m + 3`.
Proof path: at the `j = 0` vertex, `D₁ = 3` and `D₂ = D₃ = (4p + 1)/3`. -/
theorem grossQ0_minimal_vectors :
    grossQ0 m (-1) 0 0 = 3 ∧ grossQ0 m (-1) (-1) 1 = 4 * m + 3 ∧ grossQ0 m (-1) (-1) 2 = 4 * m + 3 ∧
      (!![-1, 0, 0; -1, -1, 1; -1, -1, 2] : Matrix (Fin 3) (Fin 3) ℤ).det = 1 := by
  refine ⟨by unfold grossQ0; ring, by unfold grossQ0; ring, by unfold grossQ0; ring, ?_⟩
  simp [Matrix.det_fin_three]

instance fact23 : Fact (Nat.Prime 23) := ⟨by norm_num⟩
instance fact167 : Fact (Nat.Prime 167) := ⟨by norm_num⟩

/-- **The Leech prime.** `Lam0 7` is a maximal order of `ℍ[ℚ, −3, −23]`, and its Gross lattice has successive minima
`3, 31, 31` and Gram determinant `4 · 23²`.
Proof path: the Gross lattice of the `j = 0` vertex at `p = 23`. -/
theorem gross0_twentyThree :
    IsMaximalOrder (Lam0 7) ∧ grossQ0 7 (-1) 0 0 = 3 ∧ grossQ0 7 (-1) (-1) 1 = 31 ∧
      grossQ0 7 (-1) (-1) 2 = 31 ∧ (grossGram0 7).det = 4 * 23 ^ 2 := by
  refine ⟨isMaximalOrder_Lam0 7 23 (by norm_num) (by norm_num), by decide, by decide, by decide, ?_⟩
  rw [det_grossGram0]; norm_num

/-- **The golden prime.** `Lam0 55` is a maximal order of `ℍ[ℚ, −3, −167]`, and its Gross lattice has successive minima
`3, 223, 223` and Gram determinant `4 · 167²`.
Proof path: the Gross lattice of the `j = 0` vertex at `p = 167`. -/
theorem gross0_oneSixtySeven :
    IsMaximalOrder (Lam0 55) ∧ grossQ0 55 (-1) 0 0 = 3 ∧ grossQ0 55 (-1) (-1) 1 = 223 ∧
      grossQ0 55 (-1) (-1) 2 = 223 ∧ (grossGram0 55).det = 4 * 167 ^ 2 := by
  refine ⟨isMaximalOrder_Lam0 55 167 (by norm_num) (by norm_num), by decide, by decide, by decide, ?_⟩
  rw [det_grossGram0]; norm_num

end RH.MaximalLam0
