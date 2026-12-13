import Mathlib
import Vendor.Whole.Nov16.LightCone
import Vendor.Whole.Nov21.PrimeDimensions.PrimeDimensions
import Theorems.Thm_RH_Thesis_GraphCasimir_casimir_im_eq_zero_iff
import Theorems.Thm_RH_Counting_D_rh_iff_strip

/-!
# CrossThread: the photon boosts, matter twists, and two primes' threads pin matter to the line

Tom, 2026-11-21: "the reason photon has that negative is the it just jumping its the cones just moving.. matters can't do it
twists and snakes back and it the twist it related to the spectral gemoetry that it takes on", "think of a nut that is cross
threaded", "that is matter".

A mode with spectral parameter `s = σ + iγ` has at the place `p` the eigenvalue `p^s + p^(1−s)` (`RH.LightCone.lam`) and, in
light-cone coordinates, the motion `p^(s−½)`: a boost by `(σ − ½) log p` (the cone moving) and a twist by `γ log p`.

* The photon (`ℓ^x + 1`, the pole `s = 1`) is a pure boost: its deficit at rung `x` is `−4ℓ^x sinh²(x log ℓ / 2)`
  (`photon_deficit`), negative at every rung and never coming back (`boost_never_returns`).
* Matter twists: its deficit `4ℓ^x sin²(xθ)` (the record's `rung_every_level`) comes back near zero at a rung `≤ n` for every
  `n` (`twist_returns`, Dirichlet).
* The nut on two bolts: the eigenvalue is real at `p` exactly when the mode is on the line or its twist is a multiple of `π`
  there (`lam_real_iff`); real at `2` and at `3` together exactly when it is on the line or does not twist at all
  (`two_threads_iff`, by `RH.PrimeDimensions.line_never_closes`: the threads `log 2`, `log 3` never line up). So a twisting
  mode with real eigenvalues at two primes cannot advance (`twisting_pinned`); one that both twists and advances is
  cross-threaded at `2` or `3` (`screw_cross_threaded`).
* The duty cycle: a twist `πa/b` lines up with the photon's axis exactly once every `b` rungs (`aligned_iff_dvd`); a twist not
  a rational multiple of `π` never does (`never_aligned`). A cycle of order `2m` is back at `1` or at its half-way point exactly when the twist
  `π/m` lines up (`cycle_iff_dvd`, `cycle_iff_aligned`).
* The two threads are the spectral geometry: real at `2` and `3` exactly when the Casimir `s(1 − s)` is real
  (`two_threads_iff_casimir`), and RH is: every nontrivial zero has real eigenvalues at `2` and at `3`
  (`rh_iff_two_threads`), with no bound on their size (the record's `rh_iff_zeros_confined` asks the bound at one prime).
-/

namespace RH.CrossThread

open Real

/-! ## The photon: a pure boost -/

/-- The photon's deficit at rung `x` is minus a boost: `4ℓ^x − (ℓ^x + 1)² = −4ℓ^x sinh²(x log ℓ / 2)`. On the exponent-form
deficit (the photon `ℓ^x + 1` beside the cusp forms' `4ℓ^x sin²(xθ)`): why the photon's term is negative. -/
theorem photon_deficit {ℓ : ℝ} (hℓ : 0 < ℓ) (x : ℝ) :
    4 * ℓ ^ x - (ℓ ^ x + 1) ^ 2 = -(4 * ℓ ^ x * Real.sinh (x * Real.log ℓ / 2) ^ 2) := by
  set y := x * Real.log ℓ / 2
  have hx : ℓ ^ x = Real.exp y * Real.exp y := by
    rw [Real.rpow_def_of_pos hℓ, ← Real.exp_add]; congr 1; ring
  have he : Real.exp (-y) = (Real.exp y)⁻¹ := Real.exp_neg y
  have hpos : Real.exp y ≠ 0 := (Real.exp_pos y).ne'
  rw [hx, Real.sinh_eq, he]
  field_simp
  ring

/-- **The boost never comes back.** For `η ≠ 0` and every rung `k ≥ 1`, `sinh²(kη) ≥ sinh² η > 0`: the photon's deficit
stays below `−4ℓ^k sinh²(log ℓ / 2)` at every rung. -/
theorem boost_never_returns {η : ℝ} (hη : η ≠ 0) {k : ℕ} (hk : 1 ≤ k) :
    0 < Real.sinh η ^ 2 ∧ Real.sinh η ^ 2 ≤ Real.sinh (k * η) ^ 2 := by
  have hs : Real.sinh η ≠ 0 := fun h => hη (Real.sinh_eq_zero.mp h)
  refine ⟨by positivity, ?_⟩
  have hc : Real.cosh η ≤ Real.cosh (k * η) := by
    rw [Real.cosh_le_cosh, abs_mul, Nat.abs_cast]
    exact le_mul_of_one_le_left (abs_nonneg _) (by exact_mod_cast hk)
  have h1 := Real.cosh_sq η
  have h2 := Real.cosh_sq (k * η)
  nlinarith [Real.cosh_pos η]

/-! ## Matter: a twist that snakes back -/

/-- **The twist comes back.** For every angle `θ` and every `n ≥ 1` some rung `1 ≤ k ≤ n` has `sin²(kθ) ≤ (π/(n+1))²`: the
cusp form's deficit `4ℓ^k sin²(kθ)` returns near zero (Dirichlet's approximation). -/
theorem twist_returns (θ : ℝ) {n : ℕ} (hn : 0 < n) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ Real.sin (k * θ) ^ 2 ≤ (π / (n + 1)) ^ 2 := by
  obtain ⟨j, k, hk0, hkn, hjk⟩ := Real.exists_int_int_abs_mul_sub_le (θ / π) hn
  have hk : ((k.toNat : ℕ) : ℝ) = (k : ℝ) := by
    have : ((k.toNat : ℤ)) = k := Int.toNat_of_nonneg hk0.le
    exact_mod_cast this
  refine ⟨k.toNat, by omega, by omega, ?_⟩
  rw [hk]
  have hπ : 0 < π := Real.pi_pos
  have hsin : |Real.sin (k * θ)| ≤ π / (n + 1) := by
    have e : Real.sin (k * θ - j * π) = (-1) ^ j * Real.sin (k * θ) := Real.sin_sub_int_mul_pi _ _
    have habs : |Real.sin (k * θ)| = |Real.sin (k * θ - j * π)| := by
      rw [e, abs_mul]
      simp
    rw [habs]
    refine (Real.abs_sin_le_abs).trans ?_
    have : k * θ - j * π = π * (k * (θ / π) - j) := by field_simp
    rw [this, abs_mul, abs_of_pos hπ]
    calc π * |(k : ℝ) * (θ / π) - j| ≤ π * (1 / (n + 1)) := by gcongr
      _ = π / (n + 1) := by ring
  have h0 : 0 ≤ π / (n + 1) := by positivity
  calc Real.sin (k * θ) ^ 2 = |Real.sin (k * θ)| ^ 2 := (sq_abs _).symm
    _ ≤ (π / (n + 1)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hsin 2

/-! ## The duty cycle: the rungs where the twist lines up with the photon's axis -/

/-- **One rung in `b`.** For a twist `θ = πa/b` with `a, b` coprime and `b > 0`, the cusp form's rung lines up with the photon's
axis (`sin(kθ) = 0`, deficit `0`) exactly at the rungs `k` divisible by `b`. -/
theorem aligned_iff_dvd {a : ℤ} {b : ℕ} (hb : 0 < b) (hab : IsCoprime a (b : ℤ)) (k : ℕ) :
    Real.sin (k * (π * a / b)) = 0 ↔ (b : ℤ) ∣ (k : ℤ) := by
  rw [Real.sin_eq_zero_iff]
  have hπ : π ≠ 0 := Real.pi_ne_zero
  have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast hb.ne'
  constructor
  · rintro ⟨n, hn⟩
    have h : ((n * b : ℤ) : ℝ) = ((k * a : ℤ) : ℝ) := by
      push_cast
      field_simp at hn
      linear_combination hn
    have h' : n * (b : ℤ) = (k : ℤ) * a := by exact_mod_cast h
    exact hab.symm.dvd_of_dvd_mul_right ⟨n, by rw [← h']; ring⟩
  · rintro ⟨c, hc⟩
    refine ⟨c * a, ?_⟩
    have : (k : ℝ) = b * c := by exact_mod_cast hc
    rw [this]
    push_cast
    field_simp

/-- **Never exactly.** A twist whose angle is not a rational multiple of `π` lines up with the photon's axis at no rung
`k ≥ 1`. -/
theorem never_aligned {θ : ℝ} (hθ : Irrational (θ / π)) {k : ℕ} (hk : 1 ≤ k) : Real.sin (k * θ) ≠ 0 := by
  intro h
  obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.mp h
  have hπ : π ≠ 0 := Real.pi_ne_zero
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  apply hθ
  refine ⟨(n : ℚ) / k, ?_⟩
  push_cast
  rw [div_eq_div_iff hk' hπ]
  linear_combination hn

/-- **A cycle of finite order is a duty cycle.** For `g` of order `2m`, `g^k` is back at `1` or at the half-way point `g^m`
exactly when `m ∣ k`. -/
theorem cycle_iff_dvd {G : Type*} [Monoid G] {g : G} {m : ℕ} (hg : orderOf g = 2 * m) (k : ℕ) :
    (g ^ k = 1 ∨ g ^ k = g ^ m) ↔ m ∣ k := by
  have hm2 : m ∣ 2 * m := Dvd.intro_left 2 rfl
  constructor
  · rintro (h | h)
    · have := orderOf_dvd_of_pow_eq_one h
      rw [hg] at this
      exact hm2.trans this
    · have h2 : g ^ (m + k) = 1 := by
        rw [pow_add, h, ← pow_add, ← two_mul, ← hg, pow_orderOf_eq_one]
      have := orderOf_dvd_of_pow_eq_one h2
      rw [hg] at this
      exact (Nat.dvd_add_right (dvd_refl m)).1 (hm2.trans this)
  · rintro ⟨c, rfl⟩
    rcases Nat.even_or_odd c with ⟨d, rfl⟩ | ⟨d, rfl⟩
    · left
      rw [show m * (d + d) = 2 * m * d by ring, pow_mul, ← hg, pow_orderOf_eq_one, one_pow]
    · right
      rw [show m * (2 * d + 1) = 2 * m * d + m by ring, pow_add, pow_mul, ← hg, pow_orderOf_eq_one, one_pow, one_mul]

/-- **The cycle is the alignment.** For `g` of order `2m` (`m > 0`), `g^k` is at `1` or at `g^m` exactly at the rungs where the
twist `π/m` lines up with the photon's axis. -/
theorem cycle_iff_aligned {G : Type*} [Monoid G] {g : G} {m : ℕ} (hm : 0 < m) (hg : orderOf g = 2 * m) (k : ℕ) :
    (g ^ k = 1 ∨ g ^ k = g ^ m) ↔ Real.sin (k * (π / m)) = 0 := by
  have h := aligned_iff_dvd (a := 1) hm isCoprime_one_left k
  simp only [Int.cast_one, mul_one] at h
  rw [cycle_iff_dvd hg, h, Int.natCast_dvd_natCast]

/-! ## The nut on two bolts -/

/-- At a place `p > 1` the eigenvalue is real exactly when the mode is on the line or its twist `γ log p` is a multiple of
`π`. -/
theorem lam_real_iff {p : ℝ} (hp : 1 < p) (s : ℂ) :
    (RH.LightCone.lam p s).im = 0 ↔ s.re = 1 / 2 ∨ Real.sin (Real.log p * s.im) = 0 := by
  obtain ⟨-, him⟩ := RH.LightCone.lam_re_im (by linarith) s
  have hL : 0 < Real.log p := Real.log_pos hp
  have hA : Real.exp (Real.log p * s.re) - Real.exp (Real.log p * (1 - s.re)) = 0 ↔ s.re = 1 / 2 := by
    rw [sub_eq_zero, Real.exp_eq_exp]
    constructor
    · intro h
      have := mul_left_cancel₀ hL.ne' h
      linarith
    · intro h; rw [h]; ring_nf
  rw [him, mul_eq_zero, hA]

/-- **Two threads.** The eigenvalue is real at `2` and at `3` exactly when the mode is on the line or does not twist: the
threads `log 2` and `log 3` never line up (`RH.PrimeDimensions.line_never_closes`). -/
theorem two_threads_iff (s : ℂ) :
    ((RH.LightCone.lam 2 s).im = 0 ∧ (RH.LightCone.lam 3 s).im = 0) ↔ (s.re = 1 / 2 ∨ s.im = 0) := by
  rw [lam_real_iff (by norm_num), lam_real_iff (by norm_num)]
  constructor
  · rintro ⟨h2 | h2, h3⟩
    · exact Or.inl h2
    rcases h3 with h3 | h3
    · exact Or.inl h3
    right
    obtain ⟨m, hm⟩ := Real.sin_eq_zero_iff.mp h2
    obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.mp h3
    have ht := RH.PrimeDimensions.line_never_closes Nat.prime_two Nat.prime_three (by norm_num)
      (t := 2 * s.im) (m := m) (n := n)
      (by push_cast; linear_combination (-2) * hm) (by push_cast; linear_combination (-2) * hn)
    linarith
  · rintro (h | h)
    · exact ⟨Or.inl h, Or.inl h⟩
    · simp [h]

/-- **Matter is pinned.** A twisting mode (`γ ≠ 0`) whose eigenvalues at `2` and `3` are real cannot advance: it is on the
line. -/
theorem twisting_pinned {s : ℂ} (h2 : (RH.LightCone.lam 2 s).im = 0) (h3 : (RH.LightCone.lam 3 s).im = 0)
    (hγ : s.im ≠ 0) : s.re = 1 / 2 :=
  ((two_threads_iff s).1 ⟨h2, h3⟩).resolve_right hγ

/-- **Cross-threaded.** A mode that both twists and advances has a complex eigenvalue at `2` or at `3`. -/
theorem screw_cross_threaded {s : ℂ} (hσ : s.re ≠ 1 / 2) (hγ : s.im ≠ 0) :
    (RH.LightCone.lam 2 s).im ≠ 0 ∨ (RH.LightCone.lam 3 s).im ≠ 0 := by
  by_contra h
  push Not at h
  exact hσ (twisting_pinned h.1 h.2 hγ)

/-! ## The threads are the spectral geometry -/

/-- **Two threads = the Casimir.** The eigenvalues at `2` and `3` are real exactly when the Casimir `s(1 − s)` is real. -/
theorem two_threads_iff_casimir (s : ℂ) :
    ((RH.LightCone.lam 2 s).im = 0 ∧ (RH.LightCone.lam 3 s).im = 0) ↔
      (RH.Thesis.GraphCasimir.casimir s).im = 0 := by
  have hc : (RH.Thesis.GraphCasimir.casimir s).im = s.im * (1 - 2 * s.re) := by
    simp [RH.Thesis.GraphCasimir.casimir, Complex.mul_im]; ring
  rw [two_threads_iff, hc, mul_eq_zero]
  constructor
  · rintro (h | h)
    · right; linarith
    · left; exact h
  · rintro (h | h)
    · right; exact h
    · left; linarith

/-- **Door: RH on two threads.** RH holds iff every nontrivial zero has real eigenvalues at `2` and at `3`. On the Kerr /
scattering route beside `RH.LightCone.rh_iff_zeros_confined` (one prime with the cone bound): two primes, no bound. -/
theorem rh_iff_two_threads :
    _root_.RiemannHypothesis ↔ ∀ ρ : ℂ, RH.Thesis.IsNontrivialZero ρ →
      ((RH.LightCone.lam 2 ρ).im = 0 ∧ (RH.LightCone.lam 3 ρ).im = 0) := by
  rw [RH.Counting.D.rh_iff_strip]
  refine forall_congr' fun ρ => imp_congr_right fun hρ => ?_
  rw [two_threads_iff_casimir, RH.Thesis.GraphCasimir.casimir_im_eq_zero_iff hρ]

end RH.CrossThread
