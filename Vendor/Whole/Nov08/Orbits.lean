-- VENDORED from intake/raw/plans_2026-11-08/jacobian_specZ/Orbits.lean@c1e6da4b (whole file, sealed as it is; source sha256 70e4a467a7e27af2c6edcd97e185aa0e2991c40c159ce18c00238003a9341b1b): only the import lines are mapped to the
-- build's modules.
-- Generator: scripts/seal_whole.py. Do not edit; regenerate.
import Mathlib

/-!
# Orbits: the periodic orbits of the Riemann sector (Connes–Consani, "On the Jacobian of Spec Z", §6.3–6.5)

Tom: "read the paper, save it to the ref, then extrac thte math into lean and compare it to what we are working on".
Source: `literature/papers/connes2026jacobianspecz.pdf` (J. Noncommut. Geom., submitted; PDF dated 2026-07-12).

The fiber of `Pic(Spec Z̄) → Jac(Spec Z̄)` over the prime `p` is the set `C_p` of subgroups `I ⊂ ℝ` isomorphic to `ℤ[1/p]`,
parametrized by `λ ↦ λ ℤ[1/p]`. Its kernel is the stabilizer of `ℤ[1/p]` in `ℝ×`, which the paper computes as `{±p^k}` (§6.3.2),
so `C_p ≅ ℝ₊×/p^ℤ ≅ ℝ/(log p)ℤ`: a periodic orbit of the scaling flow with period `log p`. Over the generic point the stabilizer
of `ℤ` is `{±1}` (§6.5): the generic orbit is a free flow line. Here:

* `zInv p`: `ℤ[1/p] ⊂ ℝ`; `Stab I c`: `c I = I`.
* `stab_zInv_iff`: for `c ≠ 0`, `c ℤ[1/p] = ℤ[1/p] ↔ c = ±p^n` (`n : ℤ`), the paper's §6.3.2.
* `stab_zInv_exp_iff`: `e^t ℤ[1/p] = ℤ[1/p] ↔ t ∈ (log p)ℤ`: the orbit `C_p` has period `log p`.
* `stab_zLat_iff`, `stab_zLat_exp_iff`: `c ℤ = ℤ ↔ c = ±1`; `e^t ℤ = ℤ ↔ t = 0` (the generic orbit is not periodic).
* `stab_zInv_nat_iff`: a natural `n ≥ 2` stabilizes `ℤ[1/p]` iff `n = p^k`, `k ≥ 1`.

Why it is on the proof path: the prime comb of the Weil form, `Σ_{n ≤ x} Λ(n) n^{−½} A_g(log n)`, has a nonzero coefficient
`Λ(n) n^{−½}` exactly at the `n` for which `log n` is a period of one of these orbits, and then `Λ(n)` is that orbit's primitive period `log p`:
* `vonMangoldt_ne_zero_iff_stab`: for `n ≥ 2`, `Λ(n) ≠ 0 ↔ ∃ p prime, n ℤ[1/p] = ℤ[1/p]`.
* `vonMangoldt_eq_period`: then `Λ(n) = log p` and `log n = k log p` with `k ≥ 1`.
The orbit weights themselves (`Λ(n)/√n` as the local trace on `C_p`, and `primeComb` as their sum) are tested in
`intake/raw/plans_2026-11-08/knots_primes/KnotsPrimes.lean` (`orbit_weight`, `primeComb_eq_orbits`), which takes the length
`log p` of `C_p` as given; here it is derived from the fiber.

Intake (not built). Compile: `lake env lean intake/raw/plans_2026-11-08/jacobian_specZ/Orbits.lean`.
-/

namespace RH.JacobianSpecZ

open scoped ArithmeticFunction

/-- `ℤ[1/p]` inside `ℝ`: the reals `x` with `p^k x ∈ ℤ` for some `k`. -/
def zInv (p : ℕ) : AddSubgroup ℝ where
  carrier := {x | ∃ k : ℕ, ∃ a : ℤ, (p : ℝ) ^ k * x = a}
  zero_mem' := ⟨0, 0, by simp⟩
  add_mem' := by
    rintro x y ⟨k, a, hx⟩ ⟨j, b, hy⟩
    refine ⟨k + j, a * p ^ j + b * p ^ k, ?_⟩
    push_cast
    rw [← hx, ← hy]
    ring
  neg_mem' := by
    rintro x ⟨k, a, hx⟩
    exact ⟨k, -a, by push_cast; rw [← hx]; ring⟩

/-- `ℤ` inside `ℝ`. -/
def zLat : AddSubgroup ℝ where
  carrier := {x | ∃ a : ℤ, x = a}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro x y ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨a + b, by push_cast; ring⟩
  neg_mem' := by
    rintro x ⟨a, rfl⟩
    exact ⟨-a, by push_cast; ring⟩

/-- `c` stabilizes the subgroup `I` of `ℝ`: `c x ∈ I ↔ x ∈ I` (for `c ≠ 0`, `c I = I`). -/
def Stab (I : AddSubgroup ℝ) (c : ℝ) : Prop := ∀ x : ℝ, c * x ∈ I ↔ x ∈ I

theorem one_mem_zInv (p : ℕ) : (1 : ℝ) ∈ zInv p := ⟨0, 1, by simp⟩

/-- `ℤ[1/p]` is stable under multiplication by `p^n`, `n ∈ ℤ`. -/
theorem zpow_mul_mem_zInv {p : ℕ} (hp : p ≠ 0) (n : ℤ) {x : ℝ} (hx : x ∈ zInv p) :
    (p : ℝ) ^ n * x ∈ zInv p := by
  obtain ⟨k, a, hka⟩ := hx
  have hp' : (p : ℝ) ≠ 0 := by exact_mod_cast hp
  rcases n with m | m
  · refine ⟨k, a * p ^ m, ?_⟩
    push_cast
    rw [← hka]
    simp only [Int.ofNat_eq_natCast, zpow_natCast]
    ring
  · refine ⟨k + (m + 1), a, ?_⟩
    rw [← hka, zpow_negSucc, pow_add]
    field_simp

/-- **§6.3.2.** For `c ≠ 0`: `c ℤ[1/p] = ℤ[1/p]` iff `c = ±p^n` for some `n ∈ ℤ`. -/
theorem stab_zInv_iff {p : ℕ} (hp : p.Prime) {c : ℝ} (hc : c ≠ 0) :
    Stab (zInv p) c ↔ ∃ n : ℤ, c = (p : ℝ) ^ n ∨ c = -(p : ℝ) ^ n := by
  have hp0 : p ≠ 0 := hp.ne_zero
  have hp' : (p : ℝ) ≠ 0 := by exact_mod_cast hp0
  constructor
  · intro h
    have h1 : c ∈ zInv p := by simpa using (h 1).2 (one_mem_zInv p)
    have h2 : c⁻¹ ∈ zInv p := (h c⁻¹).1 (by rw [mul_inv_cancel₀ hc]; exact one_mem_zInv p)
    obtain ⟨k, a, hk⟩ := h1
    obtain ⟨j, b, hj⟩ := h2
    have hab : ((a * b : ℤ) : ℝ) = ((p ^ (k + j) : ℕ) : ℝ) := by
      push_cast
      rw [← hk, ← hj, pow_add]
      field_simp
    have hab' : a * b = ((p ^ (k + j) : ℕ) : ℤ) := by exact_mod_cast hab
    have hdvd : a.natAbs ∣ p ^ (k + j) := by
      refine ⟨b.natAbs, ?_⟩
      have := congrArg Int.natAbs hab'
      rw [Int.natAbs_mul] at this
      simpa using this.symm
    obtain ⟨i, -, hi⟩ := (Nat.dvd_prime_pow hp).1 hdvd
    have hc' : c = (a : ℝ) / (p : ℝ) ^ k := by
      rw [← hk]; field_simp
    refine ⟨(i : ℤ) - k, ?_⟩
    rw [zpow_sub₀ hp', zpow_natCast, zpow_natCast]
    rcases Int.natAbs_eq a with ha | ha
    · left; rw [hc', ha, hi]; push_cast; ring
    · right; rw [hc', ha, hi]; push_cast; ring
  · rintro ⟨n, hn⟩ x
    have key : ∀ y : ℝ, y ∈ zInv p → (p : ℝ) ^ n * y ∈ zInv p ∧ (p : ℝ) ^ (-n) * y ∈ zInv p :=
      fun y hy => ⟨zpow_mul_mem_zInv hp0 n hy, zpow_mul_mem_zInv hp0 (-n) hy⟩
    have inv : (p : ℝ) ^ (-n) * ((p : ℝ) ^ n * x) = x := by
      rw [← mul_assoc, ← zpow_add₀ hp']; simp
    rcases hn with rfl | rfl
    · constructor
      · intro h; have := (key _ h).2; rwa [inv] at this
      · intro h; exact (key x h).1
    · constructor
      · intro h
        have h' : (p : ℝ) ^ n * x ∈ zInv p := by
          have := (zInv p).neg_mem h; simpa [neg_mul] using this
        have := (key _ h').2; rwa [inv] at this
      · intro h
        have := (zInv p).neg_mem (key x h).1
        simpa [neg_mul] using this

/-- **The orbit `C_p ≅ ℝ/(log p)ℤ`.** `e^t ℤ[1/p] = ℤ[1/p]` iff `t` is an integer multiple of `log p`. -/
theorem stab_zInv_exp_iff {p : ℕ} (hp : p.Prime) (t : ℝ) :
    Stab (zInv p) (Real.exp t) ↔ ∃ n : ℤ, t = n * Real.log p := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp.pos
  rw [stab_zInv_iff hp (Real.exp_pos t).ne']
  constructor
  · rintro ⟨n, hn | hn⟩
    · refine ⟨n, ?_⟩
      rw [← Real.log_zpow, ← hn, Real.log_exp]
    · exfalso
      have h1 := Real.exp_pos t
      have h2 : (0 : ℝ) < (p : ℝ) ^ n := zpow_pos hp' n
      linarith
  · rintro ⟨n, rfl⟩
    refine ⟨n, Or.inl ?_⟩
    rw [← Real.log_zpow, Real.exp_log (zpow_pos hp' n)]

/-- **§6.5.** `c ℤ = ℤ` iff `c = ±1`. -/
theorem stab_zLat_iff (c : ℝ) : Stab zLat c ↔ c = 1 ∨ c = -1 := by
  constructor
  · intro h
    have half : (1 / 2 : ℝ) ∉ zLat := by
      rintro ⟨a, ha⟩
      have h2 : (2 * a : ℤ) = 1 := by
        have : (2 : ℝ) * a = 1 := by rw [← ha]; norm_num
        exact_mod_cast this
      omega
    have hc : c ≠ 0 := by
      rintro rfl
      exact half ((h (1 / 2)).1 (by simp [zLat.zero_mem]))
    obtain ⟨a, ha⟩ : c ∈ zLat := by simpa using (h 1).2 ⟨1, by simp⟩
    obtain ⟨b, hb⟩ : c⁻¹ ∈ zLat := (h c⁻¹).1 (by rw [mul_inv_cancel₀ hc]; exact ⟨1, by simp⟩)
    have hab : a * b = 1 := by
      have : (a : ℝ) * b = 1 := by rw [← ha, ← hb, mul_inv_cancel₀ hc]
      exact_mod_cast this
    rcases Int.eq_one_or_neg_one_of_mul_eq_one hab with h1 | h1
    · left; rw [ha, h1]; simp
    · right; rw [ha, h1]; simp
  · rintro (rfl | rfl) x
    · simp
    · constructor
      · intro h; simpa using zLat.neg_mem h
      · intro h; simpa using zLat.neg_mem h

/-- **The generic orbit is a free flow line.** `e^t ℤ = ℤ` iff `t = 0`. -/
theorem stab_zLat_exp_iff (t : ℝ) : Stab zLat (Real.exp t) ↔ t = 0 := by
  rw [stab_zLat_iff]
  constructor
  · rintro (h | h)
    · exact Real.exp_eq_one_iff t |>.1 h
    · exfalso; have := Real.exp_pos t; linarith
  · rintro rfl; left; simp

/-- A natural number `n ≥ 2` stabilizes `ℤ[1/p]` iff it is a positive power of `p`. -/
theorem stab_zInv_nat_iff {p : ℕ} (hp : p.Prime) {n : ℕ} (hn : 2 ≤ n) :
    Stab (zInv p) (n : ℝ) ↔ ∃ k : ℕ, 0 < k ∧ p ^ k = n := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  rw [stab_zInv_iff hp hn0]
  constructor
  · rintro ⟨z, hz | hz⟩
    · have hz0 : 0 < z := by
        by_contra hle
        push Not at hle
        have : (p : ℝ) ^ z ≤ 1 := zpow_le_one_of_nonpos₀ hp1.le hle
        have h2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
        linarith
      obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hz0.le
      refine ⟨k, by exact_mod_cast hz0, ?_⟩
      have : (n : ℝ) = ((p ^ k : ℕ) : ℝ) := by rw [hz, zpow_natCast]; push_cast; rfl
      exact_mod_cast this.symm
    · exfalso
      have h1 : (0 : ℝ) < (p : ℝ) ^ z := zpow_pos (by linarith) z
      have h2 : (0 : ℝ) ≤ n := by positivity
      linarith
  · rintro ⟨k, -, rfl⟩
    exact ⟨k, Or.inl (by push_cast; rw [zpow_natCast])⟩

/-- **The prime comb sees the periodic orbits.** For `n ≥ 2`, `Λ(n) ≠ 0` iff `log n` is a period of the orbit `C_p`
of some prime `p`, i.e. `n ℤ[1/p] = ℤ[1/p]`. -/
theorem vonMangoldt_ne_zero_iff_stab {n : ℕ} (hn : 2 ≤ n) :
    Λ n ≠ 0 ↔ ∃ p : ℕ, p.Prime ∧ Stab (zInv p) (n : ℝ) := by
  rw [ArithmeticFunction.vonMangoldt_ne_zero_iff, isPrimePow_nat_iff]
  constructor
  · rintro ⟨p, k, hp, hk, hpk⟩
    exact ⟨p, hp, (stab_zInv_nat_iff hp hn).2 ⟨k, hk, hpk⟩⟩
  · rintro ⟨p, hp, hs⟩
    obtain ⟨k, hk, hpk⟩ := (stab_zInv_nat_iff hp hn).1 hs
    exact ⟨p, k, hp, hk, hpk⟩

/-- **`Λ(n)` is the primitive period.** If `n ≥ 2` stabilizes `ℤ[1/p]`, then `Λ(n) = log p` (the period of `C_p`) and
`log n = k log p` with `k ≥ 1`. -/
theorem vonMangoldt_eq_period {p n : ℕ} (hp : p.Prime) (hn : 2 ≤ n) (hs : Stab (zInv p) (n : ℝ)) :
    Λ n = Real.log p ∧ ∃ k : ℕ, 0 < k ∧ Real.log n = k * Real.log p := by
  obtain ⟨k, hk, rfl⟩ := (stab_zInv_nat_iff hp hn).1 hs
  refine ⟨?_, k, hk, ?_⟩
  · rw [ArithmeticFunction.vonMangoldt_apply_pow hk.ne', ArithmeticFunction.vonMangoldt_apply_prime hp]
  · push_cast; rw [Real.log_pow]

end RH.JacobianSpecZ
