import Vendor.Nov03.FoldOrbits
import Vendor.Whole.Dec18.TurokCmHartnollMp.Weight24

/-!
# The spin axis and its half: every over-extremal hole's local zero is on `Re = planes + ½`

A weight `k` and a dimension `D` share one number, the spin axis `spinAxis k = (k − 1)/2 = k/2 − ½`. It is always the
planes `(k − 2)/2` plus the half `spinAxis 2 = ½` (`spinAxis_half`). At 24 it is `23/2 = 12 − ½ = 11 + ½`
(`spinAxis_24`).

**The local zero.** A Hecke hole of weight `k` at `p` has `q = p^{k−1} = p^{2·spinAxis k}`. If it is over-extremal
(`a² < 4q`), its complex horizons lie on `‖α‖ = √q` (`root_norm_sq`). So any `s` with `p^s = α` has
`Re s = spinAxis k`, which is the planes plus exactly ½ (`zero_on_axis`). This holds at `p = 2`:
* for the weight-24 eigenforms, `Re s = spinAxis 24 = 11 + ½` (`weight24_on_axis`);
* for the five cusp forms of the rank-24 parameters, `Re s = spinAxis 12, 16, 18, 20, 22` (`cusp_on_axis`).

**The rank-24 parameters.** The half is what decides which blocks fit:
* `spinAxis` of an even weight or dimension is an integer plus ½ (`always_half`).
* A block `Δ_w[d]` has top weight `spinAxis (w + 1) + spinAxis d` (`block_top`). For even `d` the `[d]` carries the
  other half, and the exponent of `RH.Rank24Params.blk` is `spinAxis 23` minus that top weight.
* `Δ₂₃` alone sits at `spinAxis 24 = spinAxis 23 + ½`, half a unit past the rung's top weight `spinAxis 23 = 11`
  (`delta23_half`). `Δ₂₃[2]` sits at `spinAxis 24 + spinAxis 2 = 12`, inside rank 32's `spinAxis 31 = 15`.

**The half and time.** The sheet swap of a hole exchanges its two horizons, `α ↦ q/α`. This is Turok's `m ↔ 1/m` and the
Frobenius pair. On `α = p^s` it is `s ↦ (k − 1) − s` (`swap_cpow`). Time reversal is `s ↦ s̄`, which flips `Im s` and
keeps `Re s`. The two agree iff `Re s = spinAxis k` (`reflect_eq_conj_iff`), so on horizons `q/α = ᾱ` iff `α` is on the
spin axis (`swap_eq_conj_iff`):
* on the axis, the swap only reverses time;
* off it (a sub-extremal hole), the swap reflects `Re s` across the axis.

At `k = 2` the axis is `Re = ½`: `1 − s = s̄` iff `Re s = ½`. At `q = 1` (Turok's family), `1/m = m̄` iff `‖m‖ = 1`
(`turok_swap_conj`).
-/

set_option autoImplicit false

namespace RH.SpinHalf

open RH.FoldOrbits (spinAxis)

/-! ## 1. The spin axis is the planes plus ½ -/

/-- **The spin axis of a weight or dimension `k` is `k/2 − ½`**: the planes `(k − 2)/2` plus `spinAxis 2 = ½`. -/
theorem spinAxis_half (k : ℝ) :
    spinAxis k = k / 2 - 1 / 2 ∧ spinAxis k = (k - 2) / 2 + spinAxis 2 ∧ spinAxis 2 = 1 / 2 := by
  unfold spinAxis
  refine ⟨by ring, by ring, by norm_num⟩

/-- **At 24**: `spinAxis 24 = 23/2 = 12 − ½ = 11 + ½`. -/
theorem spinAxis_24 : spinAxis 24 = 23 / 2 ∧ spinAxis 24 = 24 / 2 - 1 / 2 ∧ spinAxis 24 = 11 + 1 / 2 := by
  unfold spinAxis
  norm_num

/-- **There is always a ½**: `spinAxis (2m) = (m − 1) + ½`. -/
theorem always_half (m : ℕ) : spinAxis (2 * m) = ((m : ℝ) - 1) + 1 / 2 := by
  unfold spinAxis
  ring

/-! ## 2. The local zero of an over-extremal hole -/

/-- **An over-extremal hole's complex horizons lie on `‖α‖ = √q`**: a root `α` of `X² − aX + q` with `a² < 4q` has
`‖α‖² = q`. -/
theorem root_norm_sq {a q : ℝ} (h : a ^ 2 < 4 * q) {α : ℂ} (hα : α ^ 2 - (a : ℂ) * α + (q : ℂ) = 0) :
    ‖α‖ ^ 2 = q := by
  have hre := congrArg Complex.re hα
  have him := congrArg Complex.im hα
  simp only [pow_two, Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.zero_re, Complex.zero_im] at hre him
  have hy : α.im ≠ 0 := by
    intro hy
    rw [hy] at hre
    nlinarith [sq_nonneg (2 * α.re - a)]
  have hx : α.re = a / 2 := by
    have h2 : α.im * (2 * α.re - a) = 0 := by linarith
    rcases mul_eq_zero.1 h2 with h3 | h3
    · exact absurd h3 hy
    · linarith
  rw [Complex.sq_norm, Complex.normSq_apply]
  rw [hx] at hre ⊢
  nlinarith

/-- **The local zero of an over-extremal hole is on the spin axis, half a unit past the planes.** If `p > 1`,
`a² < 4p^{k−1}` and `p^s` is a root of `X² − aX + p^{k−1}`, then `Re s = spinAxis k` and `Re s − (k − 2)/2 = ½`. -/
theorem zero_on_axis {p k a : ℝ} (hp : 1 < p) (h : a ^ 2 < 4 * p ^ (k - 1)) {s : ℂ}
    (hs : ((p : ℂ) ^ s) ^ 2 - (a : ℂ) * (p : ℂ) ^ s + ((p ^ (k - 1) : ℝ) : ℂ) = 0) :
    s.re = spinAxis k ∧ s.re - (k - 2) / 2 = 1 / 2 := by
  have hp0 : 0 < p := by linarith
  have hn := root_norm_sq h hs
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hp0, ← Real.rpow_natCast, ← Real.rpow_mul hp0.le] at hn
  have hl := congrArg Real.log hn
  rw [Real.log_rpow hp0, Real.log_rpow hp0] at hl
  have hlog : 0 < Real.log p := Real.log_pos hp
  have he : s.re * ((2 : ℕ) : ℝ) = k - 1 := mul_right_cancel₀ hlog.ne' hl
  have hre : s.re = spinAxis k := by
    unfold spinAxis
    push_cast at he
    linarith
  refine ⟨hre, ?_⟩
  rw [hre]
  unfold spinAxis
  ring

/-- `2^{k−1}` as a real power is the natural power. -/
theorem two_rpow (n : ℕ) : (2 : ℝ) ^ ((n + 1 : ℝ) - 1) = (2 : ℝ) ^ n := by
  rw [show ((n + 1 : ℝ) - 1) = (n : ℝ) by ring, Real.rpow_natCast]

/-- **The weight-24 eigenforms at 2**: every local zero of either hole has `Re s = spinAxis 24 = 11 + ½`. -/
theorem weight24_on_axis {s : ℂ}
    (hs : ((2 : ℂ) ^ s) ^ 2 - (RH.Weight24.aPlus : ℂ) * (2 : ℂ) ^ s + (((2 : ℝ) ^ ((23 + 1 : ℝ) - 1) : ℝ) : ℂ) = 0 ∨
      ((2 : ℂ) ^ s) ^ 2 - (RH.Weight24.aMinus : ℂ) * (2 : ℂ) ^ s + (((2 : ℝ) ^ ((23 + 1 : ℝ) - 1) : ℝ) : ℂ) = 0) :
    s.re = spinAxis 24 ∧ s.re = 11 + 1 / 2 := by
  have hq : (2 : ℝ) ^ ((23 + 1 : ℝ) - 1) = (2 : ℝ) ^ 23 := by exact_mod_cast two_rpow 23
  have h1 := (RH.HeckeHoles.hole_no_horizon_iff (by positivity) _).1 RH.Weight24.holes_two.1
  have h2 := (RH.HeckeHoles.hole_no_horizon_iff (by positivity) _).1 RH.Weight24.holes_two.2
  have key : s.re = spinAxis (23 + 1) := by
    rcases hs with hs | hs
    · exact (zero_on_axis (p := 2) (k := 23 + 1) (by norm_num) (by rw [hq]; exact h1) (by exact_mod_cast hs)).1
    · exact (zero_on_axis (p := 2) (k := 23 + 1) (by norm_num) (by rw [hq]; exact h2) (by exact_mod_cast hs)).1
  rw [show (23 + 1 : ℝ) = 24 by norm_num] at key
  exact ⟨key, key.trans spinAxis_24.2.2⟩

/-- **The five cusp forms of the rank-24 parameters at 2**: a local zero of the hole of `Δ_w`
(`a = τ(2), 216, −528, 456, −288`, `q = 2^w`) has `Re s = spinAxis (w + 1) = w/2`. -/
theorem cusp_on_axis (w : ℕ) (a : ℤ) (hw : (w, a) ∈ [(11, -24), (15, 216), (17, -528), (19, 456), (21, -288)])
    {s : ℂ} (hs : ((2 : ℂ) ^ s) ^ 2 - (a : ℂ) * (2 : ℂ) ^ s + (((2 : ℝ) ^ ((w + 1 : ℝ) - 1) : ℝ) : ℂ) = 0) :
    s.re = spinAxis (w + 1) ∧ s.re = w / 2 := by
  have hR : (a : ℝ) ^ 2 < 4 * (2 : ℝ) ^ ((w + 1 : ℝ) - 1) := by
    rw [two_rpow]
    have : a ^ 2 < 4 * 2 ^ w := by
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hw
      rcases hw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num
    exact_mod_cast this
  have h := (zero_on_axis (p := 2) (k := w + 1) (a := a) (by norm_num) hR (by exact_mod_cast hs)).1
  refine ⟨h, ?_⟩
  rw [h]
  unfold spinAxis
  ring

/-! ## 3. The half in the rank-24 parameters -/

/-- **A block `Δ_w[d]` has top weight `spinAxis (w + 1) + spinAxis d = (w + d − 1)/2`**, and the exponent of
`RH.Rank24Params.blk` is `spinAxis 23` minus it. -/
theorem block_top (w d : ℝ) :
    spinAxis (w + 1) + spinAxis d = (w + d - 1) / 2 ∧
      11 - (w + d - 1) / 2 = spinAxis 23 - (spinAxis (w + 1) + spinAxis d) := by
  unfold spinAxis
  constructor <;> ring

/-- **The `[d]` carries the other half**: for odd `w` and even `d`, `spinAxis (w + 1)` and `spinAxis d` are each an
integer plus ½, and their sum is an integer. -/
theorem half_cancel (i j : ℕ) :
    spinAxis (2 * i + 1 + 1) = (i : ℝ) + 1 / 2 ∧ spinAxis (2 * (j + 1)) = (j : ℝ) + 1 / 2 ∧
      spinAxis (2 * i + 1 + 1) + spinAxis (2 * (j + 1)) = ((i + j + 1 : ℕ) : ℝ) := by
  unfold spinAxis
  push_cast
  refine ⟨by ring, by ring, by ring⟩

/-- **`Δ₂₃` is half a unit past rank 24.** Its weight `spinAxis 24` is the rung's top weight `spinAxis 23 = 11` plus ½,
so it is no block of a rank-24 parameter. `Δ₂₃[2]` has top weight `spinAxis 24 + spinAxis 2 = 12`, inside rank 32's
`spinAxis 31 = 15`. -/
theorem delta23_half :
    spinAxis 24 = spinAxis 23 + 1 / 2 ∧ spinAxis 23 = 11 ∧ spinAxis 24 + spinAxis 2 = 12 ∧ spinAxis 31 = 15 := by
  unfold spinAxis
  norm_num

/-! ## 4. The half and time: the sheet swap reverses time exactly on the spin axis -/

/-- **The sheet swap on `s`**: `p^{(k − 1) − s} = q/p^s` with `q = p^{k−1}`, so exchanging a hole's two horizons is
`s ↦ (k − 1) − s`. -/
theorem swap_cpow {p : ℝ} (hp : 0 < p) (k : ℝ) (s : ℂ) :
    (p : ℂ) ^ (((k - 1 : ℝ) : ℂ) - s) = ((p ^ (k - 1) : ℝ) : ℂ) / (p : ℂ) ^ s := by
  rw [Complex.cpow_sub _ _ (Complex.ofReal_ne_zero.2 hp.ne'), ← Complex.ofReal_cpow hp.le]

/-- **The swap is time reversal exactly on the spin axis**: `(k − 1) − s = s̄` iff `Re s = spinAxis k`. At `k = 2`:
`1 − s = s̄` iff `Re s = ½`. -/
theorem reflect_eq_conj_iff (k : ℝ) (s : ℂ) :
    ((k - 1 : ℝ) : ℂ) - s = (starRingEnd ℂ) s ↔ s.re = spinAxis k := by
  unfold spinAxis
  constructor
  · intro h
    have h1 := congrArg Complex.re h
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.conj_re] at h1
    linarith
  · intro h
    apply Complex.ext
    · simp only [Complex.sub_re, Complex.ofReal_re, Complex.conj_re]
      linarith
    · simp only [Complex.sub_im, Complex.ofReal_im, Complex.conj_im]
      ring

/-- **On horizons**: for `p > 1` and `α = p^s`, the sheet swap `q/α` is the time-reversed horizon `ᾱ` iff
`Re s = spinAxis k`. -/
theorem swap_eq_conj_iff {p k : ℝ} (hp : 1 < p) (s : ℂ) :
    ((p ^ (k - 1) : ℝ) : ℂ) / (p : ℂ) ^ s = (starRingEnd ℂ) ((p : ℂ) ^ s) ↔ s.re = spinAxis k := by
  have hp0 : 0 < p := by linarith
  have hα : (p : ℂ) ^ s ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]
    exact fun h => (Complex.ofReal_ne_zero.2 hp0.ne') h.1
  rw [div_eq_iff hα, mul_comm, Complex.mul_conj, Complex.ofReal_inj, Complex.normSq_eq_norm_sq,
    Complex.norm_cpow_eq_rpow_re_of_pos hp0, ← Real.rpow_natCast, ← Real.rpow_mul hp0.le]
  have hlog : 0 < Real.log p := Real.log_pos hp
  unfold spinAxis
  constructor
  · intro h
    have hl := congrArg Real.log h
    rw [Real.log_rpow hp0, Real.log_rpow hp0] at hl
    have he : k - 1 = s.re * ((2 : ℕ) : ℝ) := mul_right_cancel₀ hlog.ne' hl
    push_cast at he
    linarith
  · intro h
    congr 1
    push_cast
    linarith

/-- **Turok's sheet swap at `q = 1`**: `1/m = m̄` iff `‖m‖ = 1`, his close-to-flat (over-extremal) universes. -/
theorem turok_swap_conj {m : ℂ} (hm : m ≠ 0) : 1 / m = (starRingEnd ℂ) m ↔ ‖m‖ = 1 := by
  rw [div_eq_iff hm, mul_comm, Complex.mul_conj, eq_comm, Complex.ofReal_eq_one, Complex.normSq_eq_norm_sq]
  constructor
  · intro h
    have h0 : 0 ≤ ‖m‖ := norm_nonneg m
    nlinarith [sq_nonneg (‖m‖ - 1)]
  · intro h
    rw [h]
    norm_num

/-- **The half and time.**
- The sheet swap exchanging a hole's horizons is `s ↦ (k − 1) − s`.
- It is time reversal `s ↦ s̄` iff `Re s = spinAxis k`; at `k = 2`, iff `Re s = ½`.
- On horizons, `q/α = ᾱ` iff `α` is on the spin axis.
- At `q = 1`, Turok's `1/m = m̄` iff `‖m‖ = 1`. -/
theorem time_half :
    (∀ {p : ℝ}, 0 < p → ∀ (k : ℝ) (s : ℂ),
      (p : ℂ) ^ (((k - 1 : ℝ) : ℂ) - s) = ((p ^ (k - 1) : ℝ) : ℂ) / (p : ℂ) ^ s) ∧
      (∀ (k : ℝ) (s : ℂ), ((k - 1 : ℝ) : ℂ) - s = (starRingEnd ℂ) s ↔ s.re = spinAxis k) ∧
      (∀ s : ℂ, ((2 - 1 : ℝ) : ℂ) - s = (starRingEnd ℂ) s ↔ s.re = 1 / 2) ∧
      (∀ {p k : ℝ}, 1 < p → ∀ s : ℂ,
        (((p ^ (k - 1) : ℝ) : ℂ) / (p : ℂ) ^ s = (starRingEnd ℂ) ((p : ℂ) ^ s) ↔ s.re = spinAxis k)) ∧
      (∀ {m : ℂ}, m ≠ 0 → (1 / m = (starRingEnd ℂ) m ↔ ‖m‖ = 1)) :=
  ⟨fun hp k s => swap_cpow hp k s, reflect_eq_conj_iff,
    fun s => (reflect_eq_conj_iff 2 s).trans (by rw [(spinAxis_half 2).2.2]),
    fun hp s => swap_eq_conj_iff hp s, fun hm => turok_swap_conj hm⟩

/-! ## 5. The seam -/

/-- **The spin axis and its half on the holes.**
- The spin axis of a weight or dimension is `k/2 − ½`, the planes plus ½; at 24 it is `11 + ½`.
- Every over-extremal hole of weight `k` at `p` has its local zeros on `Re s = spinAxis k`, half a unit past the planes.
- At `p = 2`, the weight-24 eigenforms' zeros are on `Re s = 11 + ½`.
- `Δ₂₃` sits half a unit past rank 24's top weight. -/
theorem spin_half :
    (∀ k : ℝ, spinAxis k = (k - 2) / 2 + spinAxis 2 ∧ spinAxis 2 = 1 / 2) ∧ spinAxis 24 = 11 + 1 / 2 ∧
      (∀ {p k a : ℝ}, 1 < p → a ^ 2 < 4 * p ^ (k - 1) → ∀ {s : ℂ},
        ((p : ℂ) ^ s) ^ 2 - (a : ℂ) * (p : ℂ) ^ s + ((p ^ (k - 1) : ℝ) : ℂ) = 0 →
          s.re = spinAxis k ∧ s.re - (k - 2) / 2 = 1 / 2) ∧
      (∀ {s : ℂ},
        (((2 : ℂ) ^ s) ^ 2 - (RH.Weight24.aPlus : ℂ) * (2 : ℂ) ^ s + (((2 : ℝ) ^ ((23 + 1 : ℝ) - 1) : ℝ) : ℂ) = 0 ∨
          ((2 : ℂ) ^ s) ^ 2 - (RH.Weight24.aMinus : ℂ) * (2 : ℂ) ^ s +
            (((2 : ℝ) ^ ((23 + 1 : ℝ) - 1) : ℝ) : ℂ) = 0) → s.re = 11 + 1 / 2) ∧
      (spinAxis 24 = spinAxis 23 + 1 / 2 ∧ spinAxis 23 = 11) :=
  ⟨fun k => (spinAxis_half k).2, spinAxis_24.2.2, fun hp h _ hs => zero_on_axis hp h hs,
    fun hs => (weight24_on_axis hs).2, ⟨delta23_half.1, delta23_half.2.1⟩⟩

end RH.SpinHalf
