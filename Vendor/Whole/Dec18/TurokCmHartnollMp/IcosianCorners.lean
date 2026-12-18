import Vendor.Oct31.IcosianGroup

/-!
# The icosian rung: the orders of the 120 unit icosians modulo `±1` are `1, 2, 3, 5`

On the tree's 120 unit icosians (`GoldenIcosian.units`, quaternions with coordinates in `½ℤ[φ]`), the least `k` with
`uᵏ = ±1` takes the values `1, 2, 3, 5` on `2, 30, 40, 48` units, and the powers agree with the powers of the real
quaternions `R φ u`. So the finite rotations of the seven-dimensional billiard's modular group over the icosians have
orders `2, 3, 5` — the corners of order 2 and 3 of `PSL₂(ℤ)` and a new corner of order 5. In these coordinates the
Galois conjugation `√5 ↦ −√5` fixes exactly the 24 units of the binary tetrahedral group, and `z* = z̄` holds only at
`±1`.
-/

namespace RH.IcosianCorners

open GoldenIcosian

/-- The product of two icosians, `(pq)` from the raw product `4pq` in half-units. -/
def imul (p q : Q8) : Q8 := (p.mulRaw q).half

/-- Powers `uᵏ`. -/
def ipow (u : Q8) : ℕ → Q8
  | 0 => one0
  | k + 1 => imul (ipow u k) u

/-- `−1`. -/
def negOne0 : Q8 := ⟨(-2, 0), zero, zero, zero⟩

/-- `p = ±1`. -/
def isPM (p : Q8) : Bool := p == one0 || p == negOne0

/-- The order modulo `±1`: the least `k ∈ [1, 10]` with `uᵏ = ±1` (`0` if none). -/
def ordPM (u : Q8) : ℕ := (((List.range 10).map (· + 1)).find? (fun k => isPM (ipow u k))).getD 0

/-- **The census**: orders `1, 2, 3, 5` modulo `±1` on `2, 30, 40, 48` of the 120 unit icosians. -/
theorem census :
    (units.filter (fun u => ordPM u == 1)).length = 2 ∧ (units.filter (fun u => ordPM u == 2)).length = 30 ∧
      (units.filter (fun u => ordPM u == 3)).length = 40 ∧ (units.filter (fun u => ordPM u == 5)).length = 48 := by
  decide +kernel

/-- **Every unit icosian has order `1, 2, 3` or `5` modulo `±1`**, and that power is `±1`. -/
theorem orders_235 :
    units.all (fun u => (ordPM u == 1 || ordPM u == 2 || ordPM u == 3 || ordPM u == 5) && isPM (ipow u (ordPM u)))
      = true := by
  decide +kernel

/-- Each step of every power chain up to the tenth is an exact product (the raw product is even). -/
theorem pow_exact :
    units.all (fun u => (List.range 10).all (fun k => ((ipow u k).mulRaw u).half.twice == (ipow u k).mulRaw u))
      = true := by
  decide +kernel

theorem R_imul (t : ℝ) (ht : t ^ 2 = t + 1) (p q : Q8) (h : (p.mulRaw q).half.twice = p.mulRaw q) :
    R t (imul p q) = R t p * R t q := by
  have h1 := R_mulRaw_vendored t ht p q
  rw [← h, R_twice_vendored] at h1
  have h2 : (2 : ℝ) • (R t (imul p q) - R t p * R t q) = 0 := by
    rw [smul_sub, sub_eq_zero]
    exact h1
  rcases smul_eq_zero.1 h2 with h3 | h3
  · norm_num at h3
  · exact sub_eq_zero.1 h3

/-- **The powers are the powers of the real quaternions**: `R φ (uᵏ) = (R φ u)ᵏ` for every unit and `k ≤ 10`. -/
theorem R_ipow (t : ℝ) (ht : t ^ 2 = t + 1) {u : Q8} (hu : u ∈ units) {k : ℕ} (hk : k ≤ 10) :
    R t (ipow u k) = R t u ^ k := by
  have hall := List.all_eq_true.1 pow_exact u hu
  induction k with
  | zero => simp [ipow, R_one0_vendored]
  | succ k ih =>
    have hex : ((ipow u k).mulRaw u).half.twice = (ipow u k).mulRaw u := by
      have := List.all_eq_true.1 hall k (List.mem_range.2 (by omega))
      simpa using this
    rw [ipow, R_imul t ht _ _ hex, ih (by omega), pow_succ]

theorem R_negOne0 (t : ℝ) : R t negOne0 = -1 := by
  ext <;> simp [R, negOne0, cv, zero, Quaternion.re_one, Quaternion.imI_one, Quaternion.imJ_one,
    Quaternion.imK_one]

/-- **In Mathlib's quaternions**: every unit icosian `u` has `(R φ u)^k = ±1` with `k = ordPM u ∈ {1, 2, 3, 5}`. -/
theorem real_orders {u : Q8} (hu : u ∈ units) :
    (ordPM u = 1 ∨ ordPM u = 2 ∨ ordPM u = 3 ∨ ordPM u = 5) ∧
      (R Real.goldenRatio u ^ ordPM u = 1 ∨ R Real.goldenRatio u ^ ordPM u = -1) := by
  have ht : Real.goldenRatio ^ 2 = Real.goldenRatio + 1 := Real.goldenRatio_sq
  have h := List.all_eq_true.1 orders_235 u hu
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
  obtain ⟨hord, hpm⟩ := h
  have hk : ordPM u ≤ 10 := by omega
  refine ⟨by tauto, ?_⟩
  rw [← R_ipow _ ht hu hk]
  simp only [isPM, Bool.or_eq_true, beq_iff_eq] at hpm
  rcases hpm with h1 | h1
  · left; rw [h1, R_one0_vendored]
  · right; rw [h1, R_negOne0]

/-- The Galois conjugation `√5 ↦ −√5` on `½ℤ[φ]`: `(a + bφ)/2 ↦ (a + b − bφ)/2`. -/
def galZ (z : Z2) : Z2 := (z.1 + z.2, -z.2)

/-- `z ↦ z*` on icosians. -/
def galQ (p : Q8) : Q8 := ⟨galZ p.x0, galZ p.x1, galZ p.x2, galZ p.x3⟩

/-- **The Galois conjugation on the units**: it fixes exactly 24 of them (the binary tetrahedral group, rational
coordinates), and `z* = z̄` holds for exactly 2 (`±1`). -/
theorem galois_counts :
    (units.filter (fun u => galQ u == u)).length = 24 ∧ (units.filter (fun u => galQ u == u.conj)).length = 2 := by
  decide +kernel

end RH.IcosianCorners
