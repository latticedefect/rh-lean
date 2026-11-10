> History (2026-11-10): the current state is `dag/STATE.md`; this plan is kept as the record.

# The walk angle in Lean: the Ramanujan gap as the distance from π/4 (2026-10-29)

Tom: "lean please", on the walk-angle reading brought from his Yang–Mills session (conversation 2026-10-29):
cos²θ = 1/(q+1) is the backward-step probability of the walk on the (q+1)-regular tree (the Brandt/Ramanujan geometry);
its spectral radius is sin 2θ = 2√q/(q+1); the gap is (√q − 1)² = 2(q+1)·sin²(θ − π/4). The RH reading: the spherical
function with parameter σ has eigenvalue q^σ + q^(1−σ) ≥ 2√q with equality exactly at σ = 1/2, the balance point of
σ ↔ 1 − σ; on the line it is 2√q cos(t log q). For the Brandt graphs, Ramanujan (Eichler–Shimura, Deligne) is RH for
their Ihara zeta functions. Kesten: on an amenable graph θ is pinned at π/4 and the gap is 0 (the ζ side, cf.
`compute/receipts/2026-10-29_brandt_sos/`).

## 1. The statements (six, all Theorem tier, all proved in scratch)

| node | statement |
|---|---|
| `RH_WalkAngle_two_sqrt_le_tree` | 2√q ≤ q^σ + q^(1−σ) (q > 0, σ real) |
| `RH_WalkAngle_tree_eq_two_sqrt_iff` | q^σ + q^(1−σ) = 2√q ⟺ σ = 1/2 (q > 1) |
| `RH_WalkAngle_tree_on_line` | q^(1/2+it) + q^(1/2−it) = 2√q cos(t log q) |
| `RH_WalkAngle_gap_eq_angle` | cos²θ = 1/(q+1), θ ∈ [0, π/2] ⟹ (√q − 1)² = 2(q+1) sin²(θ − π/4) |
| `RH_WalkAngle_gap_three` | (√3 − 1)² = 2 tan(π/3 − π/4) |
| `RH_WalkAngle_magic_angle` | tan(arccos(1/√3) − π/4) = (√2 − 1)² |

A separate component: nothing here reaches the root or the golden closure. It is the exact, kernel-checkable form of
"the gap is an angle" and of "σ = 1/2 is the balance point".

## 2. The proofs (scratch, compiled at the pin with `import Mathlib`; proposed source for Gate B)

Compiled 2026-10-29 with `lean_run_code` against this repository's Mathlib (0df444a); `#print axioms` of all six:
`[propext, Classical.choice, Quot.sound]`. Sourceless, as the golden closure and the shell swap: Gate B needs Tom's
decision on whether this block may serve as the source.

```lean
open Real
namespace RH.WalkAngle

theorem two_sqrt_le_tree (q : ℝ) (hq : 0 < q) (σ : ℝ) : 2 * √q ≤ q ^ σ + q ^ (1 - σ) := by
  set a := q ^ σ with ha
  set b := q ^ (1 - σ) with hb
  have h1 : 0 < a := rpow_pos_of_pos hq σ
  have h2 : 0 < b := rpow_pos_of_pos hq _
  have hprod : a * b = q := by rw [ha, hb, ← rpow_add hq]; simp
  have hsq : √a * √b = √q := by rw [← sqrt_mul h1.le, hprod]
  have key : a + b - 2 * √q = (√a - √b) ^ 2 := by
    have := sq_sqrt h1.le; have := sq_sqrt h2.le
    nlinarith [hsq]
  nlinarith [sq_nonneg (√a - √b)]

theorem tree_eq_two_sqrt_iff (q : ℝ) (hq : 1 < q) (σ : ℝ) :
    q ^ σ + q ^ (1 - σ) = 2 * √q ↔ σ = 1 / 2 := by
  have hq0 : 0 < q := by linarith
  set a := q ^ σ with ha
  set b := q ^ (1 - σ) with hb
  have h1 : 0 < a := rpow_pos_of_pos hq0 σ
  have h2 : 0 < b := rpow_pos_of_pos hq0 _
  have hprod : a * b = q := by rw [ha, hb, ← rpow_add hq0]; simp
  have hsq : √a * √b = √q := by rw [← sqrt_mul h1.le, hprod]
  have key : a + b - 2 * √q = (√a - √b) ^ 2 := by
    have := sq_sqrt h1.le; have := sq_sqrt h2.le
    nlinarith [hsq]
  constructor
  · intro h
    have h0 : (√a - √b) ^ 2 = 0 := by linarith
    have hab : √a = √b := by nlinarith [sq_nonneg (√a - √b)]
    have hab' : a = b := by
      have := congrArg (· ^ 2) hab; simpa [sq_sqrt h1.le, sq_sqrt h2.le] using this
    have : σ = 1 - σ := (Real.rpow_right_inj hq0 (ne_of_gt hq)).1 hab'
    linarith
  · intro h
    subst h
    norm_num [ha, hb]
    rw [sqrt_eq_rpow]; ring

theorem tree_on_line (q : ℝ) (hq : 0 < q) (t : ℝ) :
    (q : ℂ) ^ ((1 / 2 : ℂ) + t * Complex.I) + (q : ℂ) ^ (1 - ((1 / 2 : ℂ) + t * Complex.I))
      = ((2 * √q * Real.cos (t * Real.log q) : ℝ) : ℂ) := by
  have hq' : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  have e1 : (1 : ℂ) - ((1 / 2 : ℂ) + t * Complex.I) = (1 / 2 : ℂ) + (-t) * Complex.I := by ring
  rw [e1, Complex.cpow_def_of_ne_zero hq', Complex.cpow_def_of_ne_zero hq']
  rw [← Complex.ofReal_log hq.le]
  push_cast
  rw [show (Real.log q : ℂ) * (1 / 2 + t * Complex.I) = (Real.log q * (1/2) : ℂ) + (t * Real.log q) * Complex.I by ring,
      show (Real.log q : ℂ) * (1 / 2 + -t * Complex.I) = (Real.log q * (1/2) : ℂ) + (-(t * Real.log q)) * Complex.I by ring,
      Complex.exp_add, Complex.exp_add]
  have hs' : (√q : ℂ) = Complex.exp (Real.log q * (1/2)) := by
    rw [sqrt_eq_rpow, rpow_def_of_pos hq]; push_cast; ring_nf
  rw [← hs', Complex.cos.eq_1]
  rw [show (-(↑t * ↑(Real.log q)) * Complex.I) = -((↑t * ↑(Real.log q)) * Complex.I) by ring]
  ring_nf

theorem gap_eq_angle (q : ℝ) (hq : 0 < q) (θ : ℝ) (h0 : 0 ≤ θ) (h1 : θ ≤ π / 2)
    (hθ : Real.cos θ ^ 2 = 1 / (q + 1)) :
    (√q - 1) ^ 2 = 2 * (q + 1) * Real.sin (θ - π / 4) ^ 2 := by
  have hc : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], h1⟩
  have hs : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith [Real.pi_pos])
  have hq1 : 0 < q + 1 := by linarith
  have hs2 : Real.sin θ ^ 2 = q / (q + 1) := by
    have := Real.sin_sq_add_cos_sq θ; field_simp at hθ ⊢; nlinarith
  have hcs : Real.sin θ * Real.cos θ = √q / (q + 1) := by
    have hpos : 0 ≤ Real.sin θ * Real.cos θ := mul_nonneg hs hc
    have hsq : (Real.sin θ * Real.cos θ) ^ 2 = (√q / (q + 1)) ^ 2 := by
      rw [mul_pow, hs2, hθ, div_pow, sq_sqrt hq.le]; field_simp
    have hr : 0 ≤ √q / (q + 1) := div_nonneg (sqrt_nonneg _) hq1.le
    nlinarith [sq_nonneg (Real.sin θ * Real.cos θ - √q / (q + 1)),
      sq_nonneg (Real.sin θ * Real.cos θ + √q / (q + 1))]
  have hsub : Real.sin (θ - π / 4) = (Real.sin θ - Real.cos θ) * (√2 / 2) := by
    rw [Real.sin_sub, Real.cos_pi_div_four, Real.sin_pi_div_four]; ring
  rw [hsub, mul_pow, div_pow, sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  have hexp : (Real.sin θ - Real.cos θ) ^ 2 = 1 - 2 * (√q / (q + 1)) := by
    have := Real.sin_sq_add_cos_sq θ; nlinarith [hcs]
  rw [hexp]
  have hsq : √q ^ 2 = q := sq_sqrt hq.le
  field_simp
  nlinarith [hsq]

theorem gap_three : (√3 - 1) ^ 2 = 2 * Real.tan (π / 3 - π / 4) := by
  have h3 : √3 ^ 2 = 3 := sq_sqrt (by norm_num)
  have hcos : Real.cos (π / 3 - π / 4) ≠ 0 := by
    apply ne_of_gt; apply Real.cos_pos_of_mem_Ioo; constructor <;> linarith [Real.pi_pos]
  rw [Real.tan_eq_sin_div_cos, Real.sin_sub, Real.cos_sub, Real.cos_pi_div_three, Real.sin_pi_div_three,
    Real.cos_pi_div_four, Real.sin_pi_div_four]
  have h2 : √2 ^ 2 = 2 := sq_sqrt (by norm_num)
  have h2p : 0 < √2 := by positivity
  have h3p : 0 < √3 := by positivity
  field_simp
  nlinarith [h3, h2, mul_pos h2p h3p]

theorem magic_angle : Real.tan (Real.arccos (1 / √3) - π / 4) = (√2 - 1) ^ 2 := by
  have h3p : 0 < √3 := by positivity
  have h2p : 0 < √2 := by positivity
  have h3 : √3 ^ 2 = 3 := sq_sqrt (by norm_num)
  have h2 : √2 ^ 2 = 2 := sq_sqrt (by norm_num)
  have hx : (1 / √3) ∈ Set.Icc (-1:ℝ) 1 := by
    constructor
    · have : 0 < 1 / √3 := by positivity
      linarith
    · rw [div_le_one h3p]; nlinarith
  have hcos : Real.cos (Real.arccos (1 / √3)) = 1 / √3 := Real.cos_arccos hx.1 hx.2
  have hsin : Real.sin (Real.arccos (1 / √3)) = √2 / √3 := by
    rw [Real.sin_arccos]
    rw [show (1:ℝ) - (1 / √3) ^ 2 = 2 / 3 by field_simp; nlinarith]
    rw [Real.sqrt_div (by norm_num)]
  rw [Real.tan_eq_sin_div_cos, Real.sin_sub, Real.cos_sub, hcos, hsin, Real.cos_pi_div_four, Real.sin_pi_div_four]
  have hden : 1 / √3 * (√2 / 2) + √2 / √3 * (√2 / 2) ≠ 0 := by positivity
  rw [div_eq_iff hden]
  field_simp
  nlinarith [h2, h3, mul_pos h2p h3p]

end RH.WalkAngle
```

## 3. The mechanism (added 2026-10-29 on Tom's "what does the graph show us here" and "add it")

On a Ramanujan (Brandt) graph RH holds by the Ihara–Bass determinant: the zeros come from the adjacency eigenvalues
λ = q^s + q^(1−s); the adjacency operator is self-adjoint, so λ is real, which puts s on the line or the real axis
(`tree_real_iff`); off the line a real λ has |λ| ≥ 2√q (`two_sqrt_le_tree`, `tree_eq_two_sqrt_iff`), so the only way to
leave the line is a real (Siegel-type) zero outside the band, and the Ramanujan bound excludes it
(`re_eq_half_of_real_of_lt`). For ζ the reading: a self-adjoint structure would reduce RH to excluding real zeros.
Three statements, proved in scratch at the pin, `#print axioms` `[propext, Classical.choice, Quot.sound]`:

| node | statement |
|---|---|
| `RH_WalkAngle_tree_im` | Im(q^s + q^(1−s)) = (q^σ − q^(1−σ)) sin(t log q) (q > 0) |
| `RH_WalkAngle_tree_real_iff` | q^s + q^(1−s) real ⟺ Re s = 1/2 ∨ sin(Im s · log q) = 0 (q > 1) |
| `RH_WalkAngle_re_eq_half_of_real_of_lt` | real and ‖·‖ < 2√q ⟹ Re s = 1/2 (q > 1) |

```lean
open Real
namespace RH.WalkAngle

lemma cpow_re_im (q : ℝ) (hq : 0 < q) (s : ℂ) :
    ((q : ℂ) ^ s).re = q ^ s.re * Real.cos (s.im * Real.log q) ∧
    ((q : ℂ) ^ s).im = q ^ s.re * Real.sin (s.im * Real.log q) := by
  have hq' : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  rw [Complex.cpow_def_of_ne_zero hq', ← Complex.ofReal_log hq.le]
  have hre : ((Real.log q : ℂ) * s).re = Real.log q * s.re := by simp
  have him : ((Real.log q : ℂ) * s).im = Real.log q * s.im := by simp
  rw [Complex.exp_re, Complex.exp_im, hre, him, rpow_def_of_pos hq]
  constructor <;> ring_nf

theorem tree_im (q : ℝ) (hq : 0 < q) (s : ℂ) :
    ((q : ℂ) ^ s + (q : ℂ) ^ (1 - s)).im
      = (q ^ s.re - q ^ (1 - s.re)) * Real.sin (s.im * Real.log q) := by
  rw [Complex.add_im, (cpow_re_im q hq s).2, (cpow_re_im q hq (1 - s)).2]
  simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im]
  rw [show (0 - s.im) * Real.log q = -(s.im * Real.log q) by ring, Real.sin_neg]
  ring

theorem tree_real_iff (q : ℝ) (hq : 1 < q) (s : ℂ) :
    ((q : ℂ) ^ s + (q : ℂ) ^ (1 - s)).im = 0 ↔ s.re = 1 / 2 ∨ Real.sin (s.im * Real.log q) = 0 := by
  have hq0 : 0 < q := by linarith
  rw [tree_im q hq0, mul_eq_zero, sub_eq_zero]
  constructor
  · rintro (h | h)
    · left; have := (Real.rpow_right_inj hq0 (ne_of_gt hq)).1 h; linarith
    · right; exact h
  · rintro (h | h)
    · left; rw [h]; norm_num
    · right; exact h

theorem re_eq_half_of_real_of_lt (q : ℝ) (hq : 1 < q) (s : ℂ)
    (hreal : ((q : ℂ) ^ s + (q : ℂ) ^ (1 - s)).im = 0)
    (hlt : ‖(q : ℂ) ^ s + (q : ℂ) ^ (1 - s)‖ < 2 * √q) : s.re = 1 / 2 := by
  have hq0 : 0 < q := by linarith
  rcases (tree_real_iff q hq s).1 hreal with h | h
  · exact h
  · exfalso
    have hc : Real.cos (s.im * Real.log q) ^ 2 = 1 := by
      have := Real.sin_sq_add_cos_sq (s.im * Real.log q); rw [h] at this; linarith
    have hre : ((q : ℂ) ^ s + (q : ℂ) ^ (1 - s)).re
        = (q ^ s.re + q ^ (1 - s.re)) * Real.cos (s.im * Real.log q) := by
      rw [Complex.add_re, (cpow_re_im q hq0 s).1, (cpow_re_im q hq0 (1 - s)).1]
      simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im]
      rw [show (0 - s.im) * Real.log q = -(s.im * Real.log q) by ring, Real.cos_neg]
      ring
    have hnorm : ‖(q : ℂ) ^ s + (q : ℂ) ^ (1 - s)‖ = |((q : ℂ) ^ s + (q : ℂ) ^ (1 - s)).re| := by
      rw [← Complex.abs_re_eq_norm.mpr hreal]
    have hge : 2 * √q ≤ q ^ s.re + q ^ (1 - s.re) := by
      set a := q ^ s.re
      set b := q ^ (1 - s.re)
      have h1 : 0 < a := rpow_pos_of_pos hq0 _
      have h2 : 0 < b := rpow_pos_of_pos hq0 _
      have hprod : a * b = q := by simp only [a, b]; rw [← rpow_add hq0]; simp
      have hsq : √a * √b = √q := by rw [← sqrt_mul h1.le, hprod]
      have := sq_sqrt h1.le; have := sq_sqrt h2.le
      nlinarith [sq_nonneg (√a - √b), hsq]
    have hpos : 0 < q ^ s.re + q ^ (1 - s.re) := by positivity
    have habs : |((q : ℂ) ^ s + (q : ℂ) ^ (1 - s)).re| = q ^ s.re + q ^ (1 - s.re) := by
      rw [hre, abs_mul, abs_of_pos hpos]
      have : |Real.cos (s.im * Real.log q)| = 1 := by
        have := sq_abs (Real.cos (s.im * Real.log q)); nlinarith [abs_nonneg (Real.cos (s.im * Real.log q))]
      rw [this, mul_one]
    rw [hnorm, habs] at hlt
    linarith

end RH.WalkAngle
```
