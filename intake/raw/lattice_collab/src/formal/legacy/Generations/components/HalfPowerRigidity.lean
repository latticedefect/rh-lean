import Mathlib

open Complex Polynomial Finset

namespace Generations

/-!
# Sprint I1: rigidity of half-power maps (2026-10-29)

Merged from `discovery-msm-2026-10-24/sprint-I1-halfpower/` (2026-10-29 (47)); `clockU`, `halfClockU`, `halfClock_sq`,
`halfClock_mul` come from `HalfPower.lean`.

* **A. Pointwise roots are factor-2 objects.** Any square root of a unimodular clock is unimodular
  (`norm_eq_one_of_sq_eq`); any two-point difference of a half-power map is at least half the clock's
  (`halfPower_half_steep`, any index set, any chart). The best sign is at most `1/√2` as steep at the anchor
  (`exists_root_close`). Summed: the half-power sine mass is the gate's sine floor up to a factor in `[1, 2]`
  (`halfPower_sineMass_ge`, `halfPower_sineMass_best_le`). A polynomial chart gains at most a factor 2 in degree
  (`interp_degree_of_sq`). More generally an `r`-th root is at most `r` times flatter (`pow_sub_pow_le`), and the
  height-`s` clock is an exact `r`-th root of the height-`rs` clock (`clock_pow_root`, `root_clock_steep`): Stepanov's
  half-Frobenius `x ↦ x^{√q}` corresponds to `r ≈ √q`, not to the square root.
* **B. Multiplicative roots are sign twists** (`multiplicative_halfPower_classification`): every completely multiplicative
  square root of the clock on `ℕ_{>0}` is `ε · halfClock` with `ε` completely multiplicative and `±1`-valued.
* **C. Linear (operator) roots are block-diagonal on clock level sets.** For `V² = diag(d) + E`,
  `V i j · (d j − d i) = (E V − V E) i j` exactly (`sqrt_commutator_identity`); so exact roots vanish between distinct
  clock values (`sqrt_diag_offdiag_zero`) and approximate roots couple only near-coincident clocks
  (`sqrt_offdiag_bound`). At a coincidence a non-diagonal root exists (`swap_sqrt`): the rigidity is sharp.
* **D. The period-difference calculus.** `Δ_h f(u) = f(u+h) − f(u)` with `h = 2π/t` kills every clock power
  (`pdiff_clock_twist`, `pdiff_clock_pow`): the clock's own inseparable derivation. An auxiliary
  `A = Σ_j a_j(u)·clock^j` (`a_j` polynomials of degree `≤ D`) that vanishes at `D + 1` consecutive period points
  forces the exact polynomial identity `slot a (clock) = 0` (`inseparable_vanishing_collapse`); it then vanishes on the
  whole clock level set (`collapse_propagates`), and such level sets are fewer than `J` (`tfree_zero_estimate`, a
  zero estimate with no `t`). The template is exact, but its output is a statement about clock VALUES, so on primes it
  reduces to the anchor law (`Echo.echo_lattices_meet_only_at_zero`).
* **E. Frobenius ⊗ height in GL₂.** `z • g = z' • g'` with `det g = det g' = 1` forces `(z', g') = ±(z, g)` with one
  common sign (`central_derived_sign`); the scalar part is a half-power of the determinant (`det_central_smul`). In
  `SL₂` the root of `1` is rigid (`sl2_sq_eq_one`: only `±1`) while every trace-zero element is a root of `−1`
  (`sl2_sq_eq_neg_one_of_trace`), including non-commuting ones (`antipode_roots_noncommuting`).
-/

theorem halfClockU_ne_zero (t u : ℝ) : halfClockU t u ≠ 0 := Complex.exp_ne_zero _

theorem norm_clockU (t u : ℝ) : ‖clockU t u‖ = 1 := by
  unfold clockU
  rw [show -(↑t * ↑u) * Complex.I = ((-(t * u) : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

/-- `‖clock − 1‖² = 4 sin²(tu/2)`: the gate's sine floor is the squared distance of the clock to the anchor. -/
theorem norm_clock_sub_one_sq (t u : ℝ) : ‖clockU t u - 1‖ ^ 2 = 4 * Real.sin (t * u / 2) ^ 2 := by
  have e : clockU t u = (Real.cos (t * u) : ℂ) - (Real.sin (t * u) : ℂ) * Complex.I := by
    unfold clockU
    rw [show -(↑t * ↑u) * Complex.I = (-(↑t * ↑u) : ℂ) * Complex.I by ring, Complex.exp_mul_I]
    push_cast
    rw [Complex.cos_neg, Complex.sin_neg]; ring
  rw [e, Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re,
    Complex.mul_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im]
  have h1 := Real.sin_sq_add_cos_sq (t * u)
  have h2 : Real.cos (t * u / 2) ^ 2 = 1 / 2 + Real.cos (t * u) / 2 := by
    rw [Real.cos_sq, show 2 * (t * u / 2) = t * u by ring]
  have h3 := Real.sin_sq_add_cos_sq (t * u / 2)
  linear_combination h1 + 4 * h2 - 4 * h3

/-! ### A. Pointwise roots are factor-2 objects -/

/-- A square root of a unimodular number is unimodular. -/
theorem norm_eq_one_of_sq_eq {w c : ℂ} (h : w ^ 2 = c) (hc : ‖c‖ = 1) : ‖w‖ = 1 := by
  have h2 : ‖w‖ ^ 2 = 1 := by rw [← norm_pow, h, hc]
  have h0 : 0 ≤ ‖w‖ := norm_nonneg _
  have h1 : (‖w‖ - 1) * (‖w‖ + 1) = 0 := by linear_combination h2
  rcases mul_eq_zero.mp h1 with h' | h'
  · linarith
  · linarith

/-- `‖w² − v²‖ ≤ 2‖w − v‖` on the closed unit disc. -/
theorem sq_sub_sq_le {w v : ℂ} (hw : ‖w‖ ≤ 1) (hv : ‖v‖ ≤ 1) : ‖w ^ 2 - v ^ 2‖ ≤ 2 * ‖w - v‖ := by
  have e : w ^ 2 - v ^ 2 = (w - v) * (w + v) := by ring
  have hs : ‖w + v‖ ≤ 2 := (norm_add_le _ _).trans (by linarith)
  rw [e, norm_mul]
  have := mul_le_mul_of_nonneg_left hs (norm_nonneg (w - v))
  linarith

/-- **Half-power steepness, any index set, any chart.** If `φ² = c` pointwise and `c` is unimodular, then every
two-point difference of `φ` is at least half the corresponding difference of `c`. No choice of signs, branches or
coordinates makes a pointwise half-power map flatter than half the clock. -/
theorem halfPower_half_steep {S : Type*} (c φ : S → ℂ) (hc : ∀ x, ‖c x‖ = 1) (hφ : ∀ x, φ x ^ 2 = c x)
    (x y : S) : ‖c x - c y‖ ≤ 2 * ‖φ x - φ y‖ := by
  have hx := norm_eq_one_of_sq_eq (hφ x) (hc x)
  have hy := norm_eq_one_of_sq_eq (hφ y) (hc y)
  rw [← hφ x, ← hφ y]
  exact sq_sub_sq_le hx.le hy.le

/-- The same for the prime clock in an arbitrary chart `ι` (e.g. `ι p = log p`, or any reordering). -/
theorem halfPower_half_steep_clock {S : Type*} (t : ℝ) (ι : S → ℝ) (φ : S → ℂ)
    (hφ : ∀ x, φ x ^ 2 = clockU t (ι x)) (x y : S) :
    ‖clockU t (ι x) - clockU t (ι y)‖ ≤ 2 * ‖φ x - φ y‖ :=
  halfPower_half_steep (fun x => clockU t (ι x)) φ (fun x => norm_clockU t (ι x)) hφ x y

/-- **The best sign is at most `1/√2` as steep at the anchor.** For a unimodular `c` and any root `w`, one of `±w`
satisfies `√2·‖v − 1‖ ≤ ‖c − 1‖`. Together with `halfPower_half_steep` the compression factor of the best
half-power relative to the clock lies in `[√2, 2]`. -/
theorem exists_root_close {c w : ℂ} (hc : ‖c‖ = 1) (hw : w ^ 2 = c) :
    ∃ v : ℂ, v ^ 2 = c ∧ (v = w ∨ v = -w) ∧ Real.sqrt 2 * ‖v - 1‖ ≤ ‖c - 1‖ := by
  have key : ∀ v : ℂ, v ^ 2 = c → 0 ≤ v.re → Real.sqrt 2 * ‖v - 1‖ ≤ ‖c - 1‖ := by
    intro v hv hre
    have hn : ‖v‖ = 1 := norm_eq_one_of_sq_eq hv hc
    have hn2 : v.re * v.re + v.im * v.im = 1 := by
      rw [← Complex.normSq_apply, ← Complex.sq_norm, hn]; norm_num
    have hp : 2 ≤ ‖v + 1‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im, add_zero]
      nlinarith
    have hs : Real.sqrt 2 ≤ ‖v + 1‖ := by
      rw [show ‖v + 1‖ = Real.sqrt (‖v + 1‖ ^ 2) from (Real.sqrt_sq (norm_nonneg _)).symm]
      exact Real.sqrt_le_sqrt hp
    have e : c - 1 = (v - 1) * (v + 1) := by rw [← hv]; ring
    rw [e, norm_mul]
    have := mul_le_mul_of_nonneg_left hs (norm_nonneg (v - 1))
    linarith
  by_cases h : 0 ≤ w.re
  · exact ⟨w, hw, Or.inl rfl, key w hw h⟩
  · refine ⟨-w, by rw [neg_sq, hw], Or.inr rfl, key (-w) (by rw [neg_sq, hw]) ?_⟩
    simp only [Complex.neg_re]; linarith

/-- **Half-power sine mass ≥ sine floor.** For nonnegative weights and ANY square roots `φ p` of the prime clocks,
`Σ w_p sin²(t log p/2) ≤ Σ w_p ‖φ p − 1‖²`. -/
theorem halfPower_sineMass_ge (s : Finset ℕ) (w : ℕ → ℝ) (hw : ∀ p ∈ s, 0 ≤ w p) (t : ℝ) (φ : ℕ → ℂ)
    (hφ : ∀ p ∈ s, φ p ^ 2 = clockU t (Real.log p)) :
    ∑ p ∈ s, w p * Real.sin (t * Real.log p / 2) ^ 2 ≤ ∑ p ∈ s, w p * ‖φ p - 1‖ ^ 2 := by
  apply sum_le_sum; intro p hp
  apply mul_le_mul_of_nonneg_left _ (hw p hp)
  have hn := norm_eq_one_of_sq_eq (hφ p hp) (norm_clockU t (Real.log p))
  have h1 : ‖clockU t (Real.log p) - 1‖ ≤ 2 * ‖φ p - 1‖ := by
    have := sq_sub_sq_le (w := φ p) (v := 1) hn.le (by norm_num)
    rw [one_pow, hφ p hp] at this; exact this
  have h2 := norm_clock_sub_one_sq t (Real.log p)
  have h3 : ‖clockU t (Real.log p) - 1‖ ^ 2 ≤ (2 * ‖φ p - 1‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) h1 2
  nlinarith

/-- **Best signs: half-power sine mass ≤ 2 × sine floor.** Some sign choice `ε p ∈ {±1}` gives
`Σ w_p ‖ε_p φ_p − 1‖² ≤ 2 Σ w_p sin²(t log p/2)`. So the half-power sine mass and the gate's sine floor agree up to a
factor in `[1, 2]`: a half-power sine floor is the gate itself, with no new content. -/
theorem halfPower_sineMass_best_le (s : Finset ℕ) (w : ℕ → ℝ) (hw : ∀ p ∈ s, 0 ≤ w p) (t : ℝ) (φ : ℕ → ℂ)
    (hφ : ∀ p ∈ s, φ p ^ 2 = clockU t (Real.log p)) :
    ∃ ε : ℕ → ℂ, (∀ p ∈ s, ε p = 1 ∨ ε p = -1) ∧
      ∑ p ∈ s, w p * ‖ε p * φ p - 1‖ ^ 2 ≤ 2 * ∑ p ∈ s, w p * Real.sin (t * Real.log p / 2) ^ 2 := by
  classical
  refine ⟨fun p => if 0 ≤ (φ p).re then 1 else -1, ?_, ?_⟩
  · intro p _; by_cases h : 0 ≤ (φ p).re <;> simp [h]
  · rw [mul_sum]
    apply sum_le_sum; intro p hp
    have hroot : ((if 0 ≤ (φ p).re then (1 : ℂ) else -1) * φ p) ^ 2 = clockU t (Real.log p) := by
      by_cases h : 0 ≤ (φ p).re <;> simp [h, hφ p hp]
    have hre : 0 ≤ ((if 0 ≤ (φ p).re then (1 : ℂ) else -1) * φ p).re := by
      by_cases h : 0 ≤ (φ p).re
      · simp [h]
      · simp [h]; linarith
    have hn := norm_eq_one_of_sq_eq hroot (norm_clockU t (Real.log p))
    set v' := (if 0 ≤ (φ p).re then (1 : ℂ) else -1) * φ p
    have hn2 : v'.re * v'.re + v'.im * v'.im = 1 := by
      rw [← Complex.normSq_apply, ← Complex.sq_norm, hn]; norm_num
    have hp2 : 2 ≤ ‖v' + 1‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im, add_zero]
      nlinarith
    have e : clockU t (Real.log p) - 1 = (v' - 1) * (v' + 1) := by rw [← hroot]; ring
    have h4 : ‖clockU t (Real.log p) - 1‖ ^ 2 = ‖v' - 1‖ ^ 2 * ‖v' + 1‖ ^ 2 := by
      rw [e, norm_mul, mul_pow]
    have h2 := norm_clock_sub_one_sq t (Real.log p)
    have h5 : 2 * ‖v' - 1‖ ^ 2 ≤ ‖v' - 1‖ ^ 2 * ‖v' + 1‖ ^ 2 := by
      have := mul_le_mul_of_nonneg_left hp2 (sq_nonneg ‖v' - 1‖); linarith
    have hwp := hw p hp
    nlinarith

/-- A polynomial chart gains at most a factor 2 in degree: if `φ = P` on the points, then `c = φ² = P²`. -/
theorem interp_degree_of_sq {S : Type*} (ι : S → ℂ) (φ c : S → ℂ) (hsq : ∀ x, φ x ^ 2 = c x) (P : ℂ[X])
    (hP : ∀ x, φ x = P.eval (ι x)) :
    (∀ x, c x = (P ^ 2).eval (ι x)) ∧ (P ^ 2).natDegree ≤ 2 * P.natDegree := by
  refine ⟨fun x => by rw [← hsq x, hP x, eval_pow], ?_⟩
  have := natDegree_pow_le (p := P) (n := 2)
  linarith

/-- **Root-order law.** On the closed unit disc `‖w^r − v^r‖ ≤ r‖w − v‖`: an `r`-th root map is at most `r` times
flatter than its `r`-th power. For `r = 2` this is `sq_sub_sq_le` (the half-HEIGHT clock is a square root: factor 2). -/
theorem pow_sub_pow_le {w v : ℂ} (hw : ‖w‖ ≤ 1) (hv : ‖v‖ ≤ 1) (r : ℕ) :
    ‖w ^ r - v ^ r‖ ≤ r * ‖w - v‖ := by
  rw [← Commute.geom_sum₂_mul (Commute.all w v) r, norm_mul]
  have hs : ‖∑ i ∈ range r, w ^ i * v ^ (r - 1 - i)‖ ≤ r := by
    calc ‖∑ i ∈ range r, w ^ i * v ^ (r - 1 - i)‖ ≤ ∑ i ∈ range r, ‖w ^ i * v ^ (r - 1 - i)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _i ∈ range r, (1 : ℝ) := by
          apply sum_le_sum; intro i _
          rw [norm_mul, norm_pow, norm_pow]
          exact mul_le_one₀ (pow_le_one₀ (norm_nonneg _) hw) (by positivity) (pow_le_one₀ (norm_nonneg _) hv)
      _ = r := by simp
  have := mul_le_mul_of_nonneg_right hs (norm_nonneg (w - v))
  linarith

/-- **The height-`s` clock is an exact `r`-th root of the height-`rs` clock.** -/
theorem clock_pow_root (r : ℕ) (s u : ℝ) : clockU s u ^ r = clockU (r * s) u := by
  unfold clockU
  rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring

/-- The compression ratio `r` is attained: the height-`s` clock is exactly `r` times less steep than the height-`rs`
clock (`|d/du| = s` versus `rs`), and no `r`-th root can do better (`pow_sub_pow_le`). The Stepanov-faithful
half-Frobenius is the `r`-th root with `r ≈ √q`, not the square root. -/
theorem root_clock_steep (r : ℕ) (s : ℝ) (x y : ℝ) :
    ‖clockU (r * s) x - clockU (r * s) y‖ ≤ r * ‖clockU s x - clockU s y‖ := by
  rw [← clock_pow_root, ← clock_pow_root]
  exact pow_sub_pow_le (norm_clockU s x).le (norm_clockU s y).le r

/-! ### B. Multiplicative roots are sign twists -/

/-- The sign part of a candidate half-power map. -/
noncomputable def signPart (t : ℝ) (φ : ℕ → ℂ) (n : ℕ) : ℂ := φ n / halfClockU t (Real.log n)

/-- **Classification of multiplicative half-power maps.** Every completely multiplicative `φ` on `ℕ_{>0}` with
`φ(n)² = n^{−it}` is `ε · halfClock`, where `ε` is completely multiplicative and `±1`-valued (a Liouville-type sign
twist `λ_E`, fixed by its values on the primes). -/
theorem multiplicative_halfPower_classification (t : ℝ) (φ : ℕ → ℂ)
    (hmul : ∀ m n : ℕ, 0 < m → 0 < n → φ (m * n) = φ m * φ n)
    (hsq : ∀ n : ℕ, 0 < n → φ n ^ 2 = clockU t (Real.log n)) :
    (∀ n, 0 < n → signPart t φ n = 1 ∨ signPart t φ n = -1) ∧
      (∀ m n : ℕ, 0 < m → 0 < n → signPart t φ (m * n) = signPart t φ m * signPart t φ n) ∧
      (∀ n, 0 < n → φ n = signPart t φ n * halfClockU t (Real.log n)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro n hn
    have h2 : signPart t φ n ^ 2 = 1 := by
      unfold signPart
      rw [div_pow, hsq n hn, halfClock_sq, div_self]
      unfold clockU; exact Complex.exp_ne_zero _
    have : (signPart t φ n - 1) * (signPart t φ n + 1) = 0 := by linear_combination h2
    rcases mul_eq_zero.mp this with h | h
    · left; linear_combination h
    · right; linear_combination h
  · intro m n hm hn
    have hlog : Real.log ((m * n : ℕ) : ℝ) = Real.log m + Real.log n := by
      push_cast
      exact Real.log_mul (by exact_mod_cast hm.ne') (by exact_mod_cast hn.ne')
    unfold signPart
    rw [hmul m n hm hn, hlog, halfClock_mul]
    have h1 := halfClockU_ne_zero t (Real.log m)
    have h2 := halfClockU_ne_zero t (Real.log n)
    field_simp
  · intro n _
    unfold signPart
    rw [div_mul_cancel₀ _ (halfClockU_ne_zero t _)]

/-- Non-vacuity: the half-height clock itself satisfies both hypotheses of the classification. -/
theorem halfClock_is_multiplicative_root (t : ℝ) :
    (∀ m n : ℕ, 0 < m → 0 < n → halfClockU t (Real.log ((m * n : ℕ) : ℝ)) =
      halfClockU t (Real.log m) * halfClockU t (Real.log n)) ∧
    (∀ n : ℕ, 0 < n → halfClockU t (Real.log n) ^ 2 = clockU t (Real.log n)) := by
  refine ⟨fun m n hm hn => ?_, fun n _ => halfClock_sq t _⟩
  rw [show Real.log ((m * n : ℕ) : ℝ) = Real.log m + Real.log n by
    push_cast; exact Real.log_mul (by exact_mod_cast hm.ne') (by exact_mod_cast hn.ne'), halfClock_mul]

/-! ### C. Linear (operator) roots are block-diagonal on clock level sets -/

/-- **Commutator identity.** If `V² = diag(d) + E` then `V i j · (d j − d i) = (E V − V E) i j`. -/
theorem sqrt_commutator_identity {ι : Type*} [Fintype ι] [DecidableEq ι] (V E : Matrix ι ι ℂ) (d : ι → ℂ)
    (hE : V * V = Matrix.diagonal d + E) (i j : ι) : V i j * (d j - d i) = (E * V - V * E) i j := by
  have hd : Matrix.diagonal d = V * V - E := by rw [hE]; abel
  have h1 : V * Matrix.diagonal d - Matrix.diagonal d * V = E * V - V * E := by
    rw [hd, Matrix.mul_sub, Matrix.sub_mul, ← Matrix.mul_assoc]; abel
  have h2 := congrFun (congrFun h1 i) j
  rw [Matrix.sub_apply, Matrix.mul_diagonal, Matrix.diagonal_mul] at h2
  rw [← h2]; ring

/-- **Exact linear roots are block-diagonal.** If `V² = diag(d)` then `V i j = 0` whenever `d i ≠ d j`: a linear
half-power map can couple two points only if their clocks coincide exactly. -/
theorem sqrt_diag_offdiag_zero {ι : Type*} [Fintype ι] [DecidableEq ι] (V : Matrix ι ι ℂ) (d : ι → ℂ)
    (hV : V * V = Matrix.diagonal d) (i j : ι) (hij : d i ≠ d j) : V i j = 0 := by
  have h := sqrt_commutator_identity V 0 d (by rw [hV, add_zero]) i j
  rw [Matrix.zero_mul, Matrix.mul_zero, sub_zero, Matrix.zero_apply] at h
  rcases mul_eq_zero.mp h with h' | h'
  · exact h'
  · exact absurd (sub_eq_zero.mp h').symm hij

/-- **Approximate linear roots couple only near-coincident clocks.** -/
theorem sqrt_offdiag_bound {ι : Type*} [Fintype ι] [DecidableEq ι] (V E : Matrix ι ι ℂ) (d : ι → ℂ)
    (hE : V * V = Matrix.diagonal d + E) (i j : ι) :
    ‖V i j‖ * ‖d j - d i‖ ≤ ∑ k, (‖E i k‖ * ‖V k j‖ + ‖V i k‖ * ‖E k j‖) := by
  rw [← norm_mul, sqrt_commutator_identity V E d hE i j, Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply]
  calc ‖∑ k, E i k * V k j - ∑ k, V i k * E k j‖
      ≤ ‖∑ k, E i k * V k j‖ + ‖∑ k, V i k * E k j‖ := norm_sub_le _ _
    _ ≤ ∑ k, ‖E i k * V k j‖ + ∑ k, ‖V i k * E k j‖ := add_le_add (norm_sum_le _ _) (norm_sum_le _ _)
    _ = ∑ k, (‖E i k‖ * ‖V k j‖ + ‖V i k‖ * ‖E k j‖) := by
        rw [← Finset.sum_add_distrib]; simp only [norm_mul]

/-- Non-vacuity of `sqrt_diag_offdiag_zero`: `diag(1, i)² = diag(1, −1)` with distinct clock values. -/
theorem sqrt_diag_nonvacuous :
    (Matrix.diagonal ![1, Complex.I] : Matrix (Fin 2) (Fin 2) ℂ) * Matrix.diagonal ![1, Complex.I] =
      Matrix.diagonal ![1, -1] ∧ (![1, -1] : Fin 2 → ℂ) 0 ≠ ![1, -1] 1 := by
  refine ⟨?_, by norm_num⟩
  rw [Matrix.diagonal_mul_diagonal]
  congr 1; ext i; fin_cases i <;> simp

/-- **Sharpness: at a clock coincidence a non-diagonal root exists** (the swap). -/
theorem swap_sqrt (w : ℂ) :
    (w • !![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ) * (w • !![0, 1; 1, 0]) = Matrix.diagonal ![w ^ 2, w ^ 2] ∧
      (w • !![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ) 0 1 = w := by
  refine ⟨?_, by simp⟩
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, sq]

/-! ### D. The period-difference calculus -/

/-- The forward difference with step `h`. -/
noncomputable def pdiff (h : ℝ) (f : ℝ → ℂ) (u : ℝ) : ℂ := f (u + h) - f u

/-- The clock is periodic with period `2π/t` in `u = log x`. -/
theorem clockU_add_period (t : ℝ) (ht : t ≠ 0) (u : ℝ) (k : ℤ) :
    clockU t (u + k * (2 * Real.pi / t)) = clockU t u := by
  unfold clockU
  have htc : (t : ℂ) ≠ 0 := by exact_mod_cast ht
  have e : -((t : ℂ) * ((u + k * (2 * Real.pi / t) : ℝ) : ℂ)) * Complex.I
      = -((t : ℂ) * (u : ℂ)) * Complex.I + ((-k : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    push_cast; field_simp; ring
  rw [e, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- **Inseparability of the period difference.** `Δ_{2π/t}(a · clock^j) = (Δ_{2π/t} a) · clock^j`. -/
theorem pdiff_clock_twist (t : ℝ) (ht : t ≠ 0) (a : ℝ → ℂ) (j : ℕ) (u : ℝ) :
    pdiff (2 * Real.pi / t) (fun v => a v * clockU t v ^ j) u =
      pdiff (2 * Real.pi / t) a u * clockU t u ^ j := by
  unfold pdiff
  have := clockU_add_period t ht u 1
  simp only [Int.cast_one, one_mul] at this
  simp only [this]; ring

/-- `Δ_{2π/t}` kills every clock power. -/
theorem pdiff_clock_pow (t : ℝ) (ht : t ≠ 0) (j : ℕ) (u : ℝ) :
    pdiff (2 * Real.pi / t) (fun v => clockU t v ^ j) u = 0 := by
  have := pdiff_clock_twist t ht (fun _ => 1) j u
  simp only [one_mul] at this
  rw [this]; unfold pdiff; ring

/-- The slot polynomial `Σ_j z^j a_j` (coefficients in `u`), the clock value `z` frozen. -/
noncomputable def slot {J : ℕ} (a : Fin J → ℂ[X]) (z : ℂ) : ℂ[X] := ∑ j : Fin J, C (z ^ (j : ℕ)) * a j

/-- The Stepanov-type auxiliary `A(u) = Σ_j a_j(u)·clock(u)^j`. -/
noncomputable def aux {J : ℕ} (a : Fin J → ℂ[X]) (t u : ℝ) : ℂ :=
  ∑ j : Fin J, (a j).eval (u : ℂ) * clockU t u ^ (j : ℕ)

theorem aux_eq_slot {J : ℕ} (a : Fin J → ℂ[X]) (t u : ℝ) : aux a t u = (slot a (clockU t u)).eval (u : ℂ) := by
  unfold aux slot; rw [eval_finset_sum]; refine sum_congr rfl fun j _ => ?_; rw [eval_mul, eval_C]; ring

theorem slot_natDegree_le {J : ℕ} (a : Fin J → ℂ[X]) (D : ℕ) (hD : ∀ j, (a j).natDegree ≤ D) (z : ℂ) :
    (slot a z).natDegree ≤ D := by
  unfold slot
  apply natDegree_sum_le_of_forall_le
  intro j _
  exact (natDegree_C_mul_le _ _).trans (hD j)

/-- **Inseparable vanishing collapses to an identity.** If the auxiliary vanishes at the `D + 1` period points
`u, u + h, …, u + D h` (`h = 2π/t`), the slot polynomial at the clock value of `u` is identically zero. The vanishing
conditions fall on the coefficients only (Stepanov's Step 4), with no factor `t`. -/
theorem inseparable_vanishing_collapse {J : ℕ} (a : Fin J → ℂ[X]) (D : ℕ) (hD : ∀ j, (a j).natDegree ≤ D)
    (t : ℝ) (ht : t ≠ 0) (u : ℝ)
    (hvan : ∀ k : Fin (D + 1), aux a t (u + (k : ℕ) * (2 * Real.pi / t)) = 0) :
    slot a (clockU t u) = 0 := by
  have hne : (2 * Real.pi / t) ≠ 0 := div_ne_zero (by positivity) ht
  apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero (slot a (clockU t u))
    (f := fun k : Fin (D + 1) => (((u + (k : ℕ) * (2 * Real.pi / t)) : ℝ) : ℂ))
  · intro k l hkl
    simp only at hkl
    have h1 : (u + (k : ℕ) * (2 * Real.pi / t) : ℝ) = u + (l : ℕ) * (2 * Real.pi / t) := by
      exact_mod_cast hkl
    have h2 : ((k : ℕ) : ℝ) * (2 * Real.pi / t) = (l : ℕ) * (2 * Real.pi / t) := by linarith
    have h3 : ((k : ℕ) : ℝ) = (l : ℕ) := mul_right_cancel₀ hne h2
    exact Fin.ext (by exact_mod_cast h3)
  · intro k
    have hk := hvan k
    rw [aux_eq_slot] at hk
    have hc := clockU_add_period t ht u ((k : ℕ) : ℤ)
    push_cast at hc
    rw [hc] at hk
    exact hk
  · rw [Fintype.card_fin]; exact Nat.lt_succ_of_le (slot_natDegree_le a D hD _)

/-- After the collapse the auxiliary vanishes on the whole clock level set: the output is a statement about the clock
VALUE, not about the point. -/
theorem collapse_propagates {J : ℕ} (a : Fin J → ℂ[X]) (t u v : ℝ) (hs : slot a (clockU t u) = 0)
    (hv : clockU t v = clockU t u) : aux a t v = 0 := by
  rw [aux_eq_slot, hv, hs, eval_zero]

/-- The `d`-th coefficient polynomial in the clock variable. -/
noncomputable def coeffPoly {J : ℕ} (a : Fin J → ℂ[X]) (d : ℕ) : ℂ[X] :=
  ∑ j : Fin J, C ((a j).coeff d) * X ^ (j : ℕ)

theorem slot_zero_imp_root {J : ℕ} (a : Fin J → ℂ[X]) (d : ℕ) (z : ℂ) (hs : slot a z = 0) :
    (coeffPoly a d).eval z = 0 := by
  have h := congrArg (fun P : ℂ[X] => P.coeff d) hs
  simp only [slot, finset_sum_coeff, coeff_C_mul, coeff_zero] at h
  unfold coeffPoly
  rw [eval_finset_sum]
  simp only [eval_mul, eval_C, eval_pow, eval_X]
  rw [← h]; refine sum_congr rfl fun j _ => ?_; ring

/-- **A zero estimate with no `t`.** If some coefficient polynomial is nonzero, the clock values at which the slot
identity holds form a set of fewer than `J` points. -/
theorem tfree_zero_estimate {J : ℕ} (a : Fin J → ℂ[X]) (d : ℕ) (hd : coeffPoly a d ≠ 0) :
    ∃ s : Finset ℂ, s.card < J ∧ ∀ z, slot a z = 0 → z ∈ s := by
  classical
  have hJ : 0 < J := by
    rcases Nat.eq_zero_or_pos J with h0 | h0
    · subst h0; exact absurd (by simp [coeffPoly]) hd
    · exact h0
  have hdeg : (coeffPoly a d).natDegree ≤ J - 1 := by
    unfold coeffPoly; apply natDegree_sum_le_of_forall_le; intro j _
    have := j.isLt
    exact (natDegree_C_mul_X_pow_le _ _).trans (by omega)
  refine ⟨(coeffPoly a d).roots.toFinset, ?_, ?_⟩
  · calc (coeffPoly a d).roots.toFinset.card ≤ Multiset.card (coeffPoly a d).roots :=
          Multiset.toFinset_card_le _
      _ ≤ (coeffPoly a d).natDegree := card_roots' _
      _ < J := by omega
  · intro z hz
    rw [Multiset.mem_toFinset]
    exact (mem_roots hd).mpr (slot_zero_imp_root a d z hz)

/-- Non-vacuity of the collapse: `a = (1, −1)`, `A(u) = 1 − clock(u)`, vanishes at the anchored point `u = 0`. -/
theorem collapse_nonvacuous :
    (∀ k : Fin (0 + 1), aux ![C 1, C (-1)] 1 (0 + (k : ℕ) * (2 * Real.pi / 1)) = 0) ∧
      coeffPoly ![C (1 : ℂ), C (-1)] 0 ≠ 0 := by
  refine ⟨fun k => ?_, ?_⟩
  · simp [aux, Fin.sum_univ_two, clockU]
  · intro h
    have := congrArg (eval 0) h
    simp [coeffPoly, Fin.sum_univ_two] at this

/-- **Integrality capture (Liouville for integer auxiliaries).** For integer coefficients `b_j` (e.g. `b_j = a_j(p)`,
`a_j ∈ ℤ[x]`, using `+` and `×` of the integer `p`) and a unimodular clock value `c`: if `Σ b_j ≠ 0` then
`‖Σ b_j c^j‖ ≥ 1 − ‖c − 1‖·Σ j|b_j|`. So smallness of the auxiliary at a prime forces the EXACT identity
`Σ b_j = 0` only when `‖c − 1‖ < 1/Σ j|b_j|`: integrality captures near-aligned primes only (the Baker regime),
never weak bias. -/
theorem integrality_capture {J : ℕ} (b : Fin J → ℤ) (c : ℂ) (hc : ‖c‖ = 1) (hB : ∑ j, b j ≠ 0) :
    1 - ‖c - 1‖ * ∑ j : Fin J, ((j : ℕ) : ℝ) * |(b j : ℝ)| ≤ ‖∑ j, (b j : ℂ) * c ^ (j : ℕ)‖ := by
  have h1 : (1 : ℝ) ≤ ‖(((∑ j, b j : ℤ)) : ℂ)‖ := by
    rw [Complex.norm_intCast]
    exact_mod_cast Int.one_le_abs hB
  have hsplit : ∑ j, (b j : ℂ) * c ^ (j : ℕ) =
      (((∑ j, b j : ℤ)) : ℂ) + ∑ j, (b j : ℂ) * (c ^ (j : ℕ) - 1 ^ (j : ℕ)) := by
    push_cast
    rw [← Finset.sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    ring
  have h2 : ‖∑ j, (b j : ℂ) * (c ^ (j : ℕ) - 1 ^ (j : ℕ))‖ ≤ ‖c - 1‖ * ∑ j : Fin J, ((j : ℕ) : ℝ) * |(b j : ℝ)| := by
    rw [mul_sum]
    refine (norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_)
    rw [norm_mul, Complex.norm_intCast]
    have := pow_sub_pow_le hc.le (by norm_num : ‖(1 : ℂ)‖ ≤ 1) (j : ℕ)
    have hb := abs_nonneg (b j : ℝ)
    nlinarith
  rw [hsplit]
  have h3 := norm_sub_norm_le (((∑ j, b j : ℤ)) : ℂ) (-(∑ j, (b j : ℂ) * (c ^ (j : ℕ) - 1 ^ (j : ℕ))))
  rw [sub_neg_eq_add, norm_neg] at h3
  linarith

/-! ### E. Frobenius ⊗ height in GL₂ (addendum: quaternion / modular depth) -/

/-- **The scalar part is a half-power of the determinant.** For `g ∈ SL₂`, `det(z • g) = z²`. -/
theorem det_central_smul (z : ℂ) (g : Matrix (Fin 2) (Fin 2) ℂ) (hg : g.det = 1) : (z • g).det = z ^ 2 := by
  rw [Matrix.det_smul, Fintype.card_fin, hg, mul_one]

/-- **Frobenius and height share only a sign.** If `z • g = z' • g'` with `det g = det g' = 1`, then
`(z', g') = (z, g)` or `(z', g') = (−z, −g)`: the decomposition of a `GL₂` Satake parameter into a central (height)
part and an `SL₂` (Frobenius) part is unique up to ONE common sign. -/
theorem central_derived_sign (z z' : ℂ) (hz' : z' ≠ 0) (g g' : Matrix (Fin 2) (Fin 2) ℂ)
    (hg : g.det = 1) (hg' : g'.det = 1) (h : z • g = z' • g') :
    (z' = z ∧ g' = g) ∨ (z' = -z ∧ g' = -g) := by
  have hg'eq : g' = (z / z') • g := by
    rw [div_eq_inv_mul, ← smul_smul, h, smul_smul, inv_mul_cancel₀ hz', one_smul]
  have hdet : (z / z') ^ 2 = 1 := by
    have := congrArg Matrix.det hg'eq
    rw [Matrix.det_smul, Fintype.card_fin, hg, hg', mul_one] at this
    exact this.symm
  have hz'' : (z / z' - 1) * (z / z' + 1) = 0 := by linear_combination hdet
  rcases mul_eq_zero.mp hz'' with h1 | h1
  · left
    have hq : z / z' = 1 := by linear_combination h1
    refine ⟨((div_eq_one_iff_eq hz').mp hq).symm, ?_⟩
    rw [hg'eq, hq, one_smul]
  · right
    have hq : z / z' = -1 := by linear_combination h1
    refine ⟨?_, ?_⟩
    · rw [div_eq_iff hz'] at hq; linear_combination hq
    · rw [hg'eq, hq, neg_one_smul]

/-- **Rigidity at the anchor.** In `SL₂(ℂ)` the only square roots of `1` are `±1` (no axis freedom). -/
theorem sl2_sq_eq_one (a b c d : ℂ) (hdet : a * d - b * c = 1)
    (h : !![a, b; c, d] * !![a, b; c, d] = (1 : Matrix (Fin 2) (Fin 2) ℂ)) :
    !![a, b; c, d] = (1 : Matrix (Fin 2) (Fin 2) ℂ) ∨ !![a, b; c, d] = -(1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  have e00 : a * a + b * c = 1 := by
    have := congrFun (congrFun h 0) 0; simpa [Matrix.mul_apply, Fin.sum_univ_two] using this
  have e01 : a * b + b * d = 0 := by
    have := congrFun (congrFun h 0) 1; simpa [Matrix.mul_apply, Fin.sum_univ_two] using this
  have e10 : c * a + d * c = 0 := by
    have := congrFun (congrFun h 1) 0; simpa [Matrix.mul_apply, Fin.sum_univ_two] using this
  have e11 : c * b + d * d = 1 := by
    have := congrFun (congrFun h 1) 1; simpa [Matrix.mul_apply, Fin.sum_univ_two] using this
  by_cases hs : a + d = 0
  · exfalso
    have h2 : (2 : ℂ) = 0 := by linear_combination -e00 - hdet + a * hs
    norm_num at h2
  · have hb : b = 0 := by
      have : b * (a + d) = 0 := by linear_combination e01
      exact (mul_eq_zero.mp this).resolve_right hs
    have hc : c = 0 := by
      have : c * (a + d) = 0 := by linear_combination e10
      exact (mul_eq_zero.mp this).resolve_right hs
    subst hb hc
    have had : (a - d) ^ 2 = 0 := by linear_combination e00 + e11 - 2 * hdet
    have hda : d = a := by have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp had; linear_combination -this
    subst hda
    have ha : (d - 1) * (d + 1) = 0 := by linear_combination e00
    rcases mul_eq_zero.mp ha with h1 | h1
    · left
      have : d = 1 := by linear_combination h1
      subst this
      ext i j; fin_cases i <;> fin_cases j <;> simp
    · right
      have : d = -1 := by linear_combination h1
      subst this
      ext i j; fin_cases i <;> fin_cases j <;> simp

/-- **Freedom at the antipode.** Every trace-zero element of `SL₂(ℂ)` squares to `−1`: the roots of `−1` form a
two-dimensional quadric `a² + bc = −1`. -/
theorem sl2_sq_eq_neg_one_of_trace (a b c d : ℂ) (hdet : a * d - b * c = 1) (htr : a + d = 0) :
    !![a, b; c, d] * !![a, b; c, d] = -(1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  have hd : d = -a := by linear_combination htr
  subst hd
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · linear_combination -hdet
  · ring
  · ring
  · linear_combination -hdet

/-- Two non-commuting roots of `−1` in `SL₂(ℂ)` (different "axes" at the antipode). -/
theorem antipode_roots_noncommuting :
    let g₁ : Matrix (Fin 2) (Fin 2) ℂ := !![Complex.I, 0; 0, -Complex.I]
    let g₂ : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; -1, 0]
    g₁ * g₁ = -1 ∧ g₂ * g₂ = -1 ∧ g₁ * g₂ ≠ g₂ * g₁ := by
  intro g₁ g₂
  refine ⟨?_, ?_, ?_⟩
  · exact sl2_sq_eq_neg_one_of_trace _ _ _ _ (by simp) (by ring)
  · exact sl2_sq_eq_neg_one_of_trace _ _ _ _ (by norm_num) (by norm_num)
  · intro h
    have := congrFun (congrFun h 0) 1
    simp [g₁, g₂, Matrix.mul_apply, Fin.sum_univ_two] at this
    have h2 : (2 : ℂ) * Complex.I = 0 := by linear_combination this
    simp at h2

end Generations
