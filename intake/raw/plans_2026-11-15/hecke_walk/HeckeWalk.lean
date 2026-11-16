-- rh-lean's own (2026-11-15; Tom: "Yes, prove them"). The three statements the Hecke-doubling drawings of the viewer use
-- about the walk B₂(167) on the 15 curves, proved from the frozen statements: the two counts of home against swap
-- (`home_count167`, `swap_count167`), coming home at least as likely as a swap at an even number of steps
-- (`home_ge_swap167`), and the walker's cloud closing on the even state by the factor 8/9 a step in the squared weighted
-- distance (`cloud_forgets167`). The general lemmas are stated for a matrix `B` reversible for weights `m`
-- (`m i * B i j = m j * B j i`). Imports the frozen statements `Theorems.Thm_…` of this repository as they are.
-- Intake only: not built, not in the DAG.
import Theorems.Thm_RH_Thesis_Ramanujan167_brandt167_row_sum
import Theorems.Thm_RH_Thesis_Ramanujan167_brandt167_selfAdjoint
import Theorems.Thm_RH_Thesis_Ramanujan167_mass167_sum
import Theorems.Thm_RH_Paths_SpecZ_Examples_ramanujan167_form_nonneg
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Matrix.Diagonal
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

set_option autoImplicit false

namespace RH.YMDictionary.Walk

open Matrix Finset

section General

variable {n : Type*} [Fintype n] [DecidableEq n]

section Counts

variable {R : Type*} [CommRing R]

/-- The square of the trace of `A ^ k` is the sum over pairs `(a, b)` of `(A ^ k) a a * (A ^ k) b b`.
Proof path: the count of two walkers of `k` steps that each come home, one side of the doubling ratio of the
Hecke step read as a transfer operator. -/
theorem trace_pow_sq (A : Matrix n n R) (k : ℕ) :
    (A ^ k).trace ^ 2 = ∑ a, ∑ b, (A ^ k) a a * (A ^ k) b b := by
  simp only [sq, Matrix.trace, Matrix.diag_apply, Finset.sum_mul_sum]

/-- The trace of `A ^ (2 * k)` is the sum over pairs `(a, b)` of `(A ^ k) a b * (A ^ k) b a`.
Proof path: the count of two walkers of `k` steps that swap homes, which is one loop of `2 * k` steps; the other
side of the doubling ratio. -/
theorem trace_pow_two_mul (A : Matrix n n R) (k : ℕ) :
    (A ^ (2 * k)).trace = ∑ a, ∑ b, (A ^ k) a b * (A ^ k) b a := by
  simp only [two_mul, pow_add, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]

/-- `B` is reversible for the weights `m`: `m i * B i j = m j * B j i`. -/
def Rev (m : n → R) (B : Matrix n n R) : Prop := ∀ i j, m i * B i j = m j * B j i

/-- Every power of a reversible matrix is reversible for the same weights.
Proof path: carries the self-adjointness of the Hecke step in the mass pairing to walks of any length. -/
theorem Rev.pow {m : n → R} {B : Matrix n n R} (h : Rev m B) (k : ℕ) : Rev m (B ^ k) := by
  induction k with
  | zero =>
    intro i j
    rcases eq_or_ne i j with rfl | hij
    · rfl
    · simp [hij, hij.symm]
  | succ k ih =>
    intro i j
    have e1 : (B ^ (k + 1)) i j = ∑ l, (B ^ k) i l * B l j := by rw [pow_succ, Matrix.mul_apply]
    have e2 : (B ^ (k + 1)) j i = ∑ l, B j l * (B ^ k) l i := by rw [pow_succ', Matrix.mul_apply]
    rw [e1, e2, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    have h1 := ih i l
    have h2 := h l j
    linear_combination B l j * h1 + (B ^ k) l i * h2

end Counts

section Ordered

variable {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

/-- For `B` reversible for positive weights, at an even power the product of the two crossed entries is at most
the product of the two diagonal entries: `(B ^ (2k)) a b * (B ^ (2k)) b a ≤ (B ^ (2k)) a a * (B ^ (2k)) b b`.
Proof path: positivity of the even powers of the Hecke step in the mass pairing, read on two walkers: coming home
is at least as likely as a swap. -/
theorem home_ge_swap {m : n → R} {B : Matrix n n R} (hm : ∀ i, 0 < m i) (h : Rev m B) (k : ℕ) (a b : n) :
    (B ^ (2 * k)) a b * (B ^ (2 * k)) b a ≤ (B ^ (2 * k)) a a * (B ^ (2 * k)) b b := by
  have hrev := h.pow k
  have gram : ∀ x y, m x * (B ^ (2 * k)) x y = ∑ c, m c * ((B ^ k) c x * (B ^ k) c y) := by
    intro x y
    rw [two_mul, pow_add, Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    have hxc := hrev x c
    linear_combination (B ^ k) c y * hxc
  have cs : (∑ c, m c * ((B ^ k) c a * (B ^ k) c b)) ^ 2
      ≤ (∑ c, m c * ((B ^ k) c a * (B ^ k) c a)) * ∑ c, m c * ((B ^ k) c b * (B ^ k) c b) := by
    apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
    · intro c _; exact mul_nonneg (hm c).le (mul_self_nonneg _)
    · intro c _; exact mul_nonneg (hm c).le (mul_self_nonneg _)
    · intro c _; exact le_of_eq (by ring)
  have hsym : ∑ c, m c * ((B ^ k) c b * (B ^ k) c a) = ∑ c, m c * ((B ^ k) c a * (B ^ k) c b) :=
    Finset.sum_congr rfl fun c _ => by ring
  have key : (m a * m b) * ((B ^ (2 * k)) a b * (B ^ (2 * k)) b a)
      ≤ (m a * m b) * ((B ^ (2 * k)) a a * (B ^ (2 * k)) b b) := by
    calc (m a * m b) * ((B ^ (2 * k)) a b * (B ^ (2 * k)) b a)
        = (m a * (B ^ (2 * k)) a b) * (m b * (B ^ (2 * k)) b a) := by ring
      _ = (∑ c, m c * ((B ^ k) c a * (B ^ k) c b)) ^ 2 := by rw [gram a b, gram b a, hsym, sq]
      _ ≤ (∑ c, m c * ((B ^ k) c a * (B ^ k) c a)) * ∑ c, m c * ((B ^ k) c b * (B ^ k) c b) := cs
      _ = (m a * (B ^ (2 * k)) a a) * (m b * (B ^ (2 * k)) b b) := by rw [gram a a, gram b b]
      _ = (m a * m b) * ((B ^ (2 * k)) a a * (B ^ (2 * k)) b b) := by ring
  exact le_of_mul_le_mul_left key (mul_pos (hm a) (hm b))

end Ordered

section Real

variable {m : n → ℝ} {B : Matrix n n ℝ}

/-- The weighted square of a vector: `∑ i, m i * v i ^ 2`. -/
def wsq (m v : n → ℝ) : ℝ := ∑ i, m i * v i ^ 2

/-- If every row of `B` sums to `c`, every row of `B ^ t` sums to `c ^ t`.
Proof path: the photon (the constant vector) through `t` steps of the walk. -/
theorem rowSum_pow {c : ℝ} (hrow : ∀ i, ∑ j, B i j = c) (t : ℕ) (i : n) : ∑ j, (B ^ t) i j = c ^ t := by
  induction t generalizing i with
  | zero => simp [Matrix.one_apply]
  | succ t ih =>
    simp only [pow_succ, Matrix.mul_apply]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, hrow]
    rw [← Finset.sum_mul, ih]

omit [DecidableEq n] in
/-- A reversible `B` is self-adjoint for the weighted pairing: `∑ m i * v i * (B w) i = ∑ m i * (B v) i * w i`.
Proof path: turns the sealed form `M (8 − B²)` into a bound on `B` itself. -/
theorem pairing_symm (h : Rev m B) (v w : n → ℝ) :
    ∑ i, m i * v i * (B *ᵥ w) i = ∑ i, m i * (B *ᵥ v) i * w i := by
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  have hij := h i j
  linear_combination (v i * w j) * hij

omit [DecidableEq n] in
/-- For reversible `B` with row sums `c`, the weighted sum of `B v` is `c` times the weighted sum of `v`.
Proof path: a step of the walk keeps a vector mass-orthogonal to the photon. -/
theorem cusp_mulVec {c : ℝ} (h : Rev m B) (hrow : ∀ i, ∑ j, B i j = c) (v : n → ℝ) :
    ∑ i, m i * (B *ᵥ v) i = c * ∑ i, m i * v i := by
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  have e : ∀ i, m i * (B i j * v j) = (m j * v j) * B j i := fun i => by
    have hij := h i j; linear_combination v j * hij
  simp only [e, ← Finset.mul_sum, hrow]
  ring

/-- If one step of `B` multiplies the weighted square of every mass-orthogonal vector by at most `K`, then `t`
steps multiply it by at most `K ^ t`, and the vector stays mass-orthogonal.
Proof path: the gap of the Hecke step, iterated: what is left of a start after `t` steps. -/
theorem contract_pow {c K : ℝ} (h : Rev m B) (hrow : ∀ i, ∑ j, B i j = c) (hK : 0 ≤ K)
    (hform : ∀ v : n → ℝ, ∑ i, m i * v i = 0 → wsq m (B *ᵥ v) ≤ K * wsq m v)
    (v : n → ℝ) (hv : ∑ i, m i * v i = 0) (t : ℕ) :
    ∑ i, m i * ((B ^ t) *ᵥ v) i = 0 ∧ wsq m ((B ^ t) *ᵥ v) ≤ K ^ t * wsq m v := by
  induction t with
  | zero => exact ⟨by simpa using hv, by simp⟩
  | succ t ih =>
    obtain ⟨hp, hn⟩ := ih
    have e : (B ^ (t + 1)) *ᵥ v = B *ᵥ ((B ^ t) *ᵥ v) := by rw [pow_succ', Matrix.mulVec_mulVec]
    rw [e]
    refine ⟨by rw [cusp_mulVec h hrow, hp, mul_zero], ?_⟩
    calc wsq m (B *ᵥ ((B ^ t) *ᵥ v)) ≤ K * wsq m ((B ^ t) *ᵥ v) := hform _ hp
      _ ≤ K * (K ^ t * wsq m v) := mul_le_mul_of_nonneg_left hn hK
      _ = K ^ (t + 1) * wsq m v := by ring

/-- The walker's cloud. For `B` reversible for positive weights `m` of total `M`, with row sums `c > 0` and the
one-step bound `K` off the photon: starting on `s`, after `t` steps the chances `(B ^ t) s j / c ^ t` are within
`(K / c²) ^ t * (M / m s − 1)` of the even state `m j / M`, in the squared distance `∑ (q j − π j)² / π j`.
Proof path: the mass gap of the Hecke step read on a walker: its start is forgotten at the rate of the gap. -/
theorem cloud_forgets {c K M : ℝ} (hm : ∀ i, 0 < m i) (hc : 0 < c) (hK : 0 ≤ K) (h : Rev m B)
    (hrow : ∀ i, ∑ j, B i j = c) (hM : ∑ i, m i = M)
    (hform : ∀ v : n → ℝ, ∑ i, m i * v i = 0 → wsq m (B *ᵥ v) ≤ K * wsq m v) (s : n) (t : ℕ) :
    ∑ j, ((B ^ t) s j / c ^ t - m j / M) ^ 2 / (m j / M) ≤ (K / c ^ 2) ^ t * (M / m s - 1) := by
  have hMpos : 0 < M := hM ▸ Finset.sum_pos (fun i _ => hm i) ⟨s, Finset.mem_univ s⟩
  have hms : m s ≠ 0 := (hm s).ne'
  have hM0 : M ≠ 0 := hMpos.ne'
  have hc0 : c ≠ 0 := hc.ne'
  obtain ⟨v, hvdef⟩ : ∃ v : n → ℝ, ∀ j, v j = M / m s * (if j = s then 1 else 0) - 1 := ⟨_, fun _ => rfl⟩
  have hsing : ∀ f : n → ℝ, ∑ j, f j * (if j = s then (1:ℝ) else 0) = f s := by
    intro f
    rw [Finset.sum_eq_single s]
    · simp
    · intro j _ hj; simp [hj]
    · intro hs; exact absurd (Finset.mem_univ s) hs
  have hmM : m s * (M / m s) = M := by rw [mul_div_assoc', mul_div_cancel_left₀ M hms]
  have hv : ∑ i, m i * v i = 0 := by
    simp only [hvdef, mul_sub, mul_one, ← mul_assoc, Finset.sum_sub_distrib, hsing, hM]
    rw [hmM, sub_self]
  have hBv : ∀ j, ((B ^ t) *ᵥ v) j = M * (B ^ t) s j / m j - c ^ t := by
    intro j
    have hr := (h.pow t) j s
    have hrs := rowSum_pow hrow t j
    have hmj : m j ≠ 0 := (hm j).ne'
    have e : ((B ^ t) *ᵥ v) j = (B ^ t) j s * (M / m s) - c ^ t := by
      simp only [Matrix.mulVec, dotProduct, hvdef, mul_sub, mul_one, ← mul_assoc, Finset.sum_sub_distrib,
        hsing, hrs]
    rw [e]
    field_simp
    linear_combination M * hr
  have hterm : ∀ j, m j * ((B ^ t) *ᵥ v) j ^ 2
      = M * c ^ (2 * t) * (((B ^ t) s j / c ^ t - m j / M) ^ 2 / (m j / M)) := by
    intro j
    have hmj : m j ≠ 0 := (hm j).ne'
    rw [hBv j, pow_mul']
    field_simp
  have hw0 : wsq m v = M * (M / m s - 1) := by
    have e : ∀ j, m j * v j ^ 2
        = m j + m j * ((M / m s) ^ 2 - 2 * (M / m s)) * (if j = s then 1 else 0) := by
      intro j; rw [hvdef]; split_ifs <;> ring
    simp only [wsq, e, Finset.sum_add_distrib, hsing, hM]
    field_simp
    ring
  have hcon := (contract_pow h hrow hK hform v hv t).2
  have hsum : wsq m ((B ^ t) *ᵥ v)
      = M * c ^ (2 * t) * ∑ j, ((B ^ t) s j / c ^ t - m j / M) ^ 2 / (m j / M) := by
    simp only [wsq, hterm, ← Finset.mul_sum]
  rw [hsum, hw0] at hcon
  have hc2 : 0 < c ^ (2 * t) := pow_pos hc _
  have hD : (∑ j, ((B ^ t) s j / c ^ t - m j / M) ^ 2 / (m j / M)) * c ^ (2 * t)
      ≤ K ^ t * (M / m s - 1) := by
    refine le_of_mul_le_mul_left ?_ hMpos
    calc M * ((∑ j, ((B ^ t) s j / c ^ t - m j / M) ^ 2 / (m j / M)) * c ^ (2 * t))
        = M * c ^ (2 * t) * ∑ j, ((B ^ t) s j / c ^ t - m j / M) ^ 2 / (m j / M) := by ring
      _ ≤ K ^ t * (M * (M / m s - 1)) := hcon
      _ = M * (K ^ t * (M / m s - 1)) := by ring
  calc ∑ j, ((B ^ t) s j / c ^ t - m j / M) ^ 2 / (m j / M)
      ≤ K ^ t * (M / m s - 1) / c ^ (2 * t) := (le_div_iff₀ hc2).mpr hD
    _ = (K / c ^ 2) ^ t * (M / m s - 1) := by rw [div_pow, ← pow_mul]; ring

end Real

end General

section Level167

open RH.Thesis.Ramanujan167 RH.Paths.SpecZ.Examples

/-- `brandt167` is reversible for the weights `mass167`.
Proof path: the sealed self-adjointness, entry by entry, as the walk uses it. -/
theorem rev_int : Rev mass167 brandt167 := by
  intro i j
  have h := congrFun (congrFun brandt167_selfAdjoint i) j
  simpa only [Matrix.diagonal_mul, Matrix.transpose_apply] using h

/-- Every weight `mass167 i` is positive.
Proof path: the weights define a pairing, so the even state is a distribution. -/
theorem mass167_pos : ∀ i, 0 < mass167 i := by decide

/-- `(Tr B₂(167)ᵏ)²` is the sum over pairs of homes `(a, b)` of `Bᵏ(a, a) · Bᵏ(b, b)`.
Proof path: the ways for two walkers of `k` steps to each come home; the numerator of `e^{p(k)}`. -/
theorem home_count167 (k : ℕ) :
    (brandt167 ^ k).trace ^ 2 = ∑ a, ∑ b, (brandt167 ^ k) a a * (brandt167 ^ k) b b :=
  trace_pow_sq _ k

/-- `Tr B₂(167)²ᵏ` is the sum over pairs of homes `(a, b)` of `Bᵏ(a, b) · Bᵏ(b, a)`.
Proof path: the ways for two walkers of `k` steps to swap homes, one loop of `2k` steps; the denominator of
`e^{p(k)}`. -/
theorem swap_count167 (k : ℕ) :
    (brandt167 ^ (2 * k)).trace = ∑ a, ∑ b, (brandt167 ^ k) a b * (brandt167 ^ k) b a :=
  trace_pow_two_mul _ k

/-- At an even number of steps `2k`, for every pair of homes the ways to swap are at most the ways for both to
come home: `B²ᵏ(a, b) · B²ᵏ(b, a) ≤ B²ᵏ(a, a) · B²ᵏ(b, b)`.
Proof path: positivity at the finite level, read off two walkers. -/
theorem home_ge_swap167 (k : ℕ) (a b : Fin 15) :
    (brandt167 ^ (2 * k)) a b * (brandt167 ^ (2 * k)) b a
      ≤ (brandt167 ^ (2 * k)) a a * (brandt167 ^ (2 * k)) b b :=
  home_ge_swap mass167_pos rev_int k a b

/-- The real matrix `B167` is reversible for the real weights `m167`.
Proof path: the same reversibility, over the reals where the walker's chances live. -/
theorem rev167 : Rev m167 B167 := by
  intro i j
  have h := rev_int i j
  simp only [m167, B167, Matrix.map_apply]
  exact_mod_cast h

/-- Every real weight `m167 i` is positive. -/
theorem m167_pos (i : Fin 15) : 0 < m167 i := by
  simp only [m167]; exact_mod_cast mass167_pos i

/-- The real weights add to 83. -/
theorem m167_sum : ∑ i, m167 i = 83 := by
  simp only [m167]; exact_mod_cast mass167_sum

/-- Every row of `B167` sums to 3.
Proof path: three ways on from every curve; the photon has eigenvalue 3. -/
theorem rowSum167 (i : Fin 15) : ∑ j, B167 i j = 3 := by
  have h := congrFun brandt167_row_sum i
  simp only [Matrix.mulVec, dotProduct, mul_one] at h
  simp only [B167, Matrix.map_apply]
  exact_mod_cast h

/-- One step of `B167` multiplies the weighted square of a mass-orthogonal vector by at most 8.
Proof path: the sealed form `83 · M (8 − B²) ≥ 0` off the photon, with self-adjointness: Ramanujan at 2 as a bound
on the step, not only on eigenvalues. -/
theorem form167 (v : Fin 15 → ℝ) (hv : ∑ i, m167 i * v i = 0) :
    wsq m167 (B167 *ᵥ v) ≤ 8 * wsq m167 v := by
  have h0 := ramanujan167_form_nonneg v (by simpa only [dotProduct] using hv)
  have hQ : Q167 *ᵥ v = (83:ℝ) • (diagonal m167 *ᵥ ((8:ℝ) • v - B167 *ᵥ (B167 *ᵥ v))) := by
    rw [Q167, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec, ← Matrix.mulVec_mulVec]
  have hp := pairing_symm rev167 v (B167 *ᵥ v)
  have e : v ⬝ᵥ (Q167 *ᵥ v) = 83 * (8 * wsq m167 v - wsq m167 (B167 *ᵥ v)) := by
    rw [hQ]
    simp only [dotProduct, Pi.smul_apply, Matrix.mulVec_diagonal, Pi.sub_apply, smul_eq_mul, wsq]
    have e1 : ∀ i, v i * (83 * (m167 i * (8 * v i - (B167 *ᵥ (B167 *ᵥ v)) i)))
        = 83 * (8 * (m167 i * v i ^ 2)) - 83 * (m167 i * v i * (B167 *ᵥ (B167 *ᵥ v)) i) := fun i => by ring
    have e2 : ∀ i, m167 i * (B167 *ᵥ v) i * (B167 *ᵥ v) i = m167 i * (B167 *ᵥ v) i ^ 2 := fun i => by ring
    simp only [e1, Finset.sum_sub_distrib, ← Finset.mul_sum, hp, e2]
    ring
  rw [e] at h0
  linarith

/-- `t` steps of `B167` multiply the weighted square of a mass-orthogonal vector by at most `8 ^ t`.
Proof path: the gap iterated; what the trace off the photon is made of. -/
theorem contract167 (v : Fin 15 → ℝ) (hv : ∑ i, m167 i * v i = 0) (t : ℕ) :
    wsq m167 ((B167 ^ t) *ᵥ v) ≤ 8 ^ t * wsq m167 v :=
  (contract_pow rev167 rowSum167 (by norm_num) form167 v hv t).2

/-- The walker on the 15 curves. Starting on curve `s`, after `t` steps of `B₂(167)` the chances
`Bᵗ(s, j) / 3ᵗ` are within `(8/9)ᵗ · (83 / m167 s − 1)` of the even state `m167 j / 83`, in the squared distance
`∑ (q j − π j)² / π j`.
Proof path: the mass gap of the Hecke step at level 167 as a rate of forgetting: the picture of the photon as the
state a walker settles on. -/
theorem cloud_forgets167 (s : Fin 15) (t : ℕ) :
    ∑ j, ((B167 ^ t) s j / 3 ^ t - m167 j / 83) ^ 2 / (m167 j / 83)
      ≤ (8 / 9) ^ t * (83 / m167 s - 1) := by
  have h := cloud_forgets m167_pos (by norm_num : (0:ℝ) < 3) (by norm_num : (0:ℝ) ≤ 8) rev167 rowSum167
    m167_sum form167 s t
  have h9 : (8:ℝ) / 3 ^ 2 = 8 / 9 := by norm_num
  rwa [h9] at h

end Level167

end RH.YMDictionary.Walk

#print axioms RH.YMDictionary.Walk.home_count167
#print axioms RH.YMDictionary.Walk.swap_count167
#print axioms RH.YMDictionary.Walk.home_ge_swap167
#print axioms RH.YMDictionary.Walk.contract167
#print axioms RH.YMDictionary.Walk.cloud_forgets167
