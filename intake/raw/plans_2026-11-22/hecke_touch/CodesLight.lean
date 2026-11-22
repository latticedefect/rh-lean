import ErgoTemp
import Theorems.Thm_RH_EsTower_ihara_root_on_circle
import Vendor.Whole.Nov18.TwoSheets

/-!
# Our codes against light, and the speed of light

Each doubly-even self-dual binary code has Duursma's zeta function `Z(T) = P(T) / ((1 − T)(1 − 2T))`. At `T = 2^{−s}` the
denominator vanishes exactly on the strip's edges, at the touch of `q = 2`: it is the photon. The zeros of `P` are the code's
matter. Here the Hamming code `[8, 4, 4]`, `e₈ ⊕ e₈` `[16, 8, 4]`, the Golay code `[24, 12, 8]` and `e₈³` `[24, 12, 4]` are
built from their words, and each Duursma polynomial is checked against the code's weight counts. The first three keep all
their matter on the real angles `Re s = ½`. `e₈³` has a zero strictly inside the band, off the real angles.

Then the speed of light. On every family of lattice classes light moves one half-step per step, whatever `q` and whatever
the page. Every golden boost keeps the light cone, stays below the speed of light, and leaves it equal to `1`. The `tanh` of
a prime's touch is not a speed: it is `p` times the hole's surface gravity.
-/

set_option autoImplicit false

namespace RH.CodesLight

open RH.TouchStep RH.ErgoBand RH.TwoSheets YangMills Polynomial

/-! ## 1. The codes, from their words -/

/-- The extended Hamming code `[8, 4, 4]`: four generators as bit masks, coordinate `i` being bit `i`. -/
def hammingGens : List ℕ := [15, 60, 240, 170]

/-- The words of the Hamming code. -/
def hammingWords : List ℕ := span2 hammingGens

/-- The words of `e₈ ⊕ e₈`: two Hamming codes side by side. -/
def e8e8Words : List ℕ := span2 (hammingGens ++ hammingGens.map (· * 256))

/-- The words of `e₈³`: three Hamming codes side by side. -/
def e8cubeWords : List ℕ := span2 (hammingGens ++ hammingGens.map (· * 256) ++ hammingGens.map (· * 65536))

/-- The number of words of weight `w` among words of length `n`. -/
def wcount (n : ℕ) (words : List ℕ) (w : ℕ) : ℕ := (words.map (wt n)).count w

/-- The formal number of words of weight `w` in an `[n, n − d + 1, d]` MDS code over `𝔽₂`. -/
def mds (n d w : ℕ) : ℤ :=
  if w = 0 then 1 else if w < d then 0 else
    (n.choose w : ℤ) *
      ((List.range (w - d + 1)).map fun j => (-1) ^ j * ((w - 1).choose j : ℤ) * 2 ^ (w - d - j)).sum

/-- **Duursma's decomposition**: `D · A_w = Σᵢ cᵢ · mds n (d + i) w` at every weight `w ≤ n`, where `A_w` counts the
words. Then `P(T) = (Σ cᵢ Tⁱ)/D` is the code's Duursma polynomial. On the touch picture: it carries the code's matter. -/
def DuursmaRep (n d : ℕ) (words : List ℕ) (D : ℤ) (c : List ℤ) : Prop :=
  ∀ w ∈ List.range (n + 1),
    D * (wcount n words w : ℤ) = ((List.range c.length).map fun i => c.getD i 0 * mds n (d + i) w).sum

/-- The Hamming code's Duursma polynomial is `(1 + 2T + 2T²)/5`. -/
theorem hamming_duursma : DuursmaRep 8 4 hammingWords 5 [1, 2, 2] := by unfold DuursmaRep; decide +kernel

/-- `e₈ ⊕ e₈`'s Duursma polynomial is `(1 + 2T + 2T² − 4T⁴ − 8T⁵ − 8T⁶ + 16T⁸ + 32T⁹ + 32T¹⁰)/65`. -/
theorem e8e8_duursma : DuursmaRep 16 4 e8e8Words 65 [1, 2, 2, 0, -4, -8, -8, 0, 16, 32, 32] := by
  unfold DuursmaRep; decide +kernel

/-- The Golay code's Duursma polynomial, over the denominator `12597`. -/
theorem golay_duursma :
    DuursmaRep 24 8 golayWords 12597 [13, 78, 260, 624, 1182, 1836, 2364, 2496, 2080, 1248, 416] := by
  unfold DuursmaRep; decide +kernel

/-- The coefficients of `e₈³`'s Duursma polynomial over the denominator `3187041`. -/
def e8cubeCoeffs : List ℤ :=
  [12597, 25194, 25194, 0, -60424, -160992, -301496, -481728, -710952, -1014288, -1421904, -1926912, -2411968,
    -2575872, -1933568, 0, 3224832, 6449664, 6449664]

/-- `e₈³`'s Duursma polynomial, over the denominator `3187041`. -/
theorem e8cube_duursma : DuursmaRep 24 4 e8cubeWords 3187041 e8cubeCoeffs := by
  unfold DuursmaRep e8cubeCoeffs; decide +kernel

/-! ## 2. The code's photon is at the touch -/

/-- Duursma's polynomial from integer coefficients over a common denominator: `P(u) = (Σ cᵢ uⁱ)/D`. -/
noncomputable def duursmaP (D : ℤ) (c : List ℤ) (u : ℂ) : ℂ :=
  ((List.range c.length).map fun i => (c.getD i 0 : ℂ) * u ^ i).sum / D

theorem touch_three : touch (((2 : ℕ) : ℝ) + 1) = Real.log 2 / 2 := by
  rw [touch_eq_half_log (by norm_num : 1 < 2)]; norm_num

theorem two_rpow_eq_one_iff (x : ℝ) : (2 : ℝ) ^ x = 1 ↔ x = 0 := by
  rw [Real.rpow_def_of_pos (by norm_num), Real.exp_eq_one_iff, mul_eq_zero]
  constructor
  · rintro (h | h)
    · exact absurd h (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'
    · exact h
  · intro h; right; exact h

/-- **The code's photon is at the touch**: `2 + 1 = 2√2 cosh(touch 3)`, and at `T = 2^{−σ}` the photon factor
`(1 − T)(1 − 2T)` of `Z(T)` vanishes exactly when `|(σ − ½) log 2| = touch 3`, on the strip's edges. On the touch picture:
every code's photon sits where every prime's does. -/
theorem code_photon : (2 : ℝ) + 1 = 2 * Real.sqrt 2 * Real.cosh (touch (((2 : ℕ) : ℝ) + 1)) ∧
    ∀ σ : ℝ, (1 - (2 : ℝ) ^ (-σ)) * (1 - 2 * (2 : ℝ) ^ (-σ)) = 0 ↔ |imAngle 2 σ| = touch (((2 : ℕ) : ℝ) + 1) := by
  refine ⟨?_, fun σ => ?_⟩
  · rw [touch_three, Real.cosh_eq]
    have he : Real.exp (Real.log 2 / 2) = Real.sqrt 2 := by
      rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (by norm_num)]; congr 1; ring
    have he' : Real.exp (-(Real.log 2 / 2)) = (Real.sqrt 2)⁻¹ := by rw [Real.exp_neg, he]
    rw [he, he']
    have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hs0 : Real.sqrt 2 ≠ 0 := by positivity
    field_simp
    linear_combination (-1 : ℝ) * hs
  · rw [edge_iff_touch (by norm_num : 1 < 2), mul_eq_zero, sub_eq_zero, sub_eq_zero]
    have h2 : (2 : ℝ) * (2 : ℝ) ^ (-σ) = (2 : ℝ) ^ (1 - σ) := by
      rw [Real.rpow_sub (by norm_num), Real.rpow_one, Real.rpow_neg (by norm_num)]; ring
    rw [h2, eq_comm, two_rpow_eq_one_iff, eq_comm (a := (1 : ℝ)), two_rpow_eq_one_iff]
    constructor
    · rintro (h | h)
      · left; linarith
      · right; linarith
    · rintro (h | h)
      · left; linarith
      · right; linarith

/-! ## 3. The code's matter -/

/-- **The code's Riemann hypothesis**: every zero `T = 2^{−s}` of its Duursma polynomial has `Re s = ½`. On the touch
picture: all the code's matter on the real angles. -/
def CodeRH (P : ℂ → ℂ) : Prop := ∀ s : ℂ, P ((2 : ℂ) ^ (-s)) = 0 → s.re = 1 / 2

theorem norm_sq_two_cpow (s : ℂ) : ‖(2 : ℂ) ^ (-s)‖ ^ 2 = (2 : ℝ) ^ (-2 * s.re) := by
  have h := Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num : (0 : ℝ) < 2) (-s)
  push_cast at h
  rw [h, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  congr 1; simp; ring

/-- **On the circle is on the line**: `|2^{−s}|² = ½` iff `Re s = ½`, iff the Hecke angle at `2` is real. -/
theorem circle_iff_line (s : ℂ) : ‖(2 : ℂ) ^ (-s)‖ ^ 2 = 1 / 2 ↔ imAngle 2 s.re = 0 := by
  rw [line_iff_real_angle (by norm_num : 1 < 2), norm_sq_two_cpow]
  have hl : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'
  constructor
  · intro h
    have := congrArg Real.log h
    rw [Real.log_rpow (by norm_num), one_div, Real.log_inv] at this
    have : (-2 * s.re + 1) * Real.log 2 = 0 := by linarith
    rcases mul_eq_zero.1 this with h1 | h1
    · linarith
    · exact absurd h1 hl
  · intro h; rw [h]; norm_num

theorem two_cpow_ne_zero (s : ℂ) : (2 : ℂ) ^ (-s) ≠ 0 :=
  Complex.cpow_ne_zero_iff.2 (Or.inl (by norm_num))

/-- A root of `2u² − λu + 1` with `λ² ≤ 8` lies on `|u|² = ½` (`RH.EsTower.ihara_root_on_circle` at `ℓ = 2`). -/
theorem on_circle_of_factor {u : ℂ} {lam : ℝ} (hlam : lam ^ 2 ≤ 8) (h : 2 * u ^ 2 - (lam : ℂ) * u + 1 = 0) :
    ‖u‖ ^ 2 = 1 / 2 := by
  have := RH.EsTower.ihara_root_on_circle 2 (by norm_num) lam (by norm_num; linarith) u (by push_cast; exact h)
  simpa using this

theorem duursmaP_eq_zero {D : ℤ} (hD : D ≠ 0) (c : List ℤ) (u : ℂ) :
    duursmaP D c u = 0 ↔ ((List.range c.length).map fun i => (c.getD i 0 : ℂ) * u ^ i).sum = 0 := by
  unfold duursmaP
  rw [div_eq_zero_iff]
  have : (D : ℂ) ≠ 0 := by exact_mod_cast hD
  simp [this]

/-- **The Hamming code keeps its matter on the real angles**: up to `5` its Duursma polynomial is `2T² + 2T + 1`, whose
`λ = −2` has `λ² = 4 ≤ 8`. On the touch picture: the smallest code's matter sits at a real angle. -/
theorem hamming_codeRH : CodeRH (duursmaP 5 [1, 2, 2]) := by
  intro s hs
  refine (line_iff_real_angle (by norm_num : 1 < 2) _).1 ((circle_iff_line s).1 ?_)
  set u := (2 : ℂ) ^ (-s)
  have e : ((List.range ([1, 2, 2] : List ℤ).length).map fun i => (([1, 2, 2] : List ℤ).getD i 0 : ℂ) * u ^ i).sum =
      1 + 2 * u + 2 * u ^ 2 := by simp [List.range_succ]; ring
  have hp := (duursmaP_eq_zero (by norm_num) _ _).1 hs
  rw [e] at hp
  apply on_circle_of_factor (lam := -2) (by norm_num)
  push_cast
  linear_combination hp

theorem sqrt3_sq : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num

/-- **`e₈ ⊕ e₈` keeps its matter on the real angles**: up to `65` its Duursma polynomial is
`(2T² + 2T + 1)(2T² − (1 + √3)T + 1)(2T² − (1 − √3)T + 1)(2T² − (−1 + √3)T + 1)(2T² − (−1 − √3)T + 1)`, and every `λ`
there has `λ² ≤ 8`. On the touch picture: the length-16 codes' matter sits at real angles. -/
theorem e8e8_codeRH : CodeRH (duursmaP 65 [1, 2, 2, 0, -4, -8, -8, 0, 16, 32, 32]) := by
  intro s hs
  refine (line_iff_real_angle (by norm_num : 1 < 2) _).1 ((circle_iff_line s).1 ?_)
  set u := (2 : ℂ) ^ (-s)
  set r : ℝ := Real.sqrt 3
  have hr : ((r : ℝ) : ℂ) ^ 2 = 3 := sqrt3_sq
  have hr0 : 0 ≤ r := Real.sqrt_nonneg 3
  have hr2 : r ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hrle : r ≤ 2 := by nlinarith
  have e : ((List.range ([1, 2, 2, 0, -4, -8, -8, 0, 16, 32, 32] : List ℤ).length).map fun i =>
      (([1, 2, 2, 0, -4, -8, -8, 0, 16, 32, 32] : List ℤ).getD i 0 : ℂ) * u ^ i).sum =
      1 + 2 * u + 2 * u ^ 2 - 4 * u ^ 4 - 8 * u ^ 5 - 8 * u ^ 6 + 16 * u ^ 8 + 32 * u ^ 9 + 32 * u ^ 10 := by
    simp [List.range_succ]; ring
  have hp := (duursmaP_eq_zero (by norm_num) _ _).1 hs
  rw [e] at hp
  have hfac : (2 * u ^ 2 - ((-2 : ℝ) : ℂ) * u + 1) * ((2 * u ^ 2 - ((1 + r : ℝ) : ℂ) * u + 1) *
      (2 * u ^ 2 - ((1 - r : ℝ) : ℂ) * u + 1)) * ((2 * u ^ 2 - ((-1 + r : ℝ) : ℂ) * u + 1) *
      (2 * u ^ 2 - ((-1 - r : ℝ) : ℂ) * u + 1)) = 0 := by
    push_cast
    linear_combination hp + (2 * u ^ 6 * (r : ℂ) ^ 2 + 2 * u ^ 5 * (r : ℂ) ^ 2 + u ^ 4 * (r : ℂ) ^ 2 - 16 * u ^ 8 -
      16 * u ^ 7 - 22 * u ^ 6 - 14 * u ^ 5 - 11 * u ^ 4 - 4 * u ^ 3 - 2 * u ^ 2) * hr
  rcases mul_eq_zero.1 hfac with h | h
  · rcases mul_eq_zero.1 h with h | h
    · exact on_circle_of_factor (by norm_num) h
    · rcases mul_eq_zero.1 h with h | h
      · exact on_circle_of_factor (by nlinarith) h
      · exact on_circle_of_factor (by nlinarith) h
  · rcases mul_eq_zero.1 h with h | h
    · exact on_circle_of_factor (by nlinarith) h
    · exact on_circle_of_factor (by nlinarith) h

/-- **A root between a sign change**: a continuous `f` with `f a · f b < 0` has a zero in `(a, b)`. -/
theorem root_between {f : ℝ → ℝ} (hf : Continuous f) {a b : ℝ} (hab : a ≤ b) (h : f a * f b < 0) :
    ∃ c ∈ Set.Ioo a b, f c = 0 := by
  have ha0 : f a ≠ 0 := by intro h0; rw [h0, zero_mul] at h; exact lt_irrefl _ h
  rcases lt_or_gt_of_ne ha0 with ha | ha
  · have hb : 0 < f b := by nlinarith
    obtain ⟨c, hc, hfc⟩ := intermediate_value_Ioo hab hf.continuousOn ⟨ha, hb⟩
    exact ⟨c, hc, hfc⟩
  · have hb : f b < 0 := by nlinarith
    obtain ⟨c, hc, hfc⟩ := intermediate_value_Ioo' hab hf.continuousOn ⟨hb, ha⟩
    exact ⟨c, hc, hfc⟩

/-- **A complex root of a real polynomial with as many distinct real roots as its degree is one of them.** -/
theorem root_mem_of_card {p : ℝ[X]} (hp : p ≠ 0) (S : Finset ℝ) (hS : ∀ r ∈ S, p.eval r = 0)
    (hcard : p.natDegree ≤ S.card) {z : ℂ} (hz : (p.map (algebraMap ℝ ℂ)).eval z = 0) : ∃ r ∈ S, z = r := by
  set pc := p.map (algebraMap ℝ ℂ)
  have hpc : pc ≠ 0 := (Polynomial.map_ne_zero_iff (algebraMap ℝ ℂ).injective).2 hp
  set T : Finset ℂ := S.map ⟨((↑) : ℝ → ℂ), Complex.ofReal_injective⟩
  have hsub : T.val ≤ pc.roots := by
    rw [Multiset.le_iff_subset T.nodup]
    intro x hx
    rw [Finset.mem_val, Finset.mem_map] at hx
    obtain ⟨r, hr, rfl⟩ := hx
    rw [Polynomial.mem_roots hpc, Polynomial.IsRoot, Polynomial.eval_map]
    have := Polynomial.eval₂_at_apply (p := p) (algebraMap ℝ ℂ) r
    simp only [Complex.coe_algebraMap] at this
    simp only [Function.Embedding.coeFn_mk]
    rw [this, hS r hr, Complex.ofReal_zero]
  have hcardeq : T.val = pc.roots := Multiset.eq_of_le_of_card_le hsub (by
    calc pc.roots.card ≤ pc.natDegree := Polynomial.card_roots' _
      _ = p.natDegree := Polynomial.natDegree_map _
      _ ≤ S.card := hcard
      _ = Multiset.card T.val := by simp [T])
  have hzmem : z ∈ pc.roots := (Polynomial.mem_roots hpc).2 hz
  rw [← hcardeq, Finset.mem_val, Finset.mem_map] at hzmem
  obtain ⟨r, hr, h⟩ := hzmem
  exact ⟨r, hr, h.symm⟩

/-- `R(X) = 13X⁵ + 78X⁴ + 130X³ − 118X − 36`: the Golay code's Duursma polynomial is `u⁵ R(1/u + 2u)/12597`. -/
noncomputable def golayR : ℝ[X] := C 13 * X ^ 5 + C 78 * X ^ 4 + C 130 * X ^ 3 - C 118 * X - C 36

theorem golayR_eval (x : ℝ) : golayR.eval x = 13 * x ^ 5 + 78 * x ^ 4 + 130 * x ^ 3 - 118 * x - 36 := by
  simp [golayR]

theorem golayR_map_eval (z : ℂ) :
    (golayR.map (algebraMap ℝ ℂ)).eval z = 13 * z ^ 5 + 78 * z ^ 4 + 130 * z ^ 3 - 118 * z - 36 := by
  simp [golayR]

theorem golayR_natDegree : golayR.natDegree = 5 := by unfold golayR; compute_degree!

theorem golayR_ne_zero : golayR ≠ 0 := by
  intro h; have := golayR_natDegree; rw [h, Polynomial.natDegree_zero] at this; exact absurd this (by norm_num)

/-- **The Golay code's five Hecke values are real and inside the edges**: `R` has five roots, one in each of
`(−14/5, −5/2)`, `(−5/2, −2)`, `(−2, −1)`, `(−1, 0)`, `(0, 1)`. -/
theorem golay_five_roots : ∃ r1 r2 r3 r4 r5 : ℝ,
    golayR.eval r1 = 0 ∧ golayR.eval r2 = 0 ∧ golayR.eval r3 = 0 ∧ golayR.eval r4 = 0 ∧ golayR.eval r5 = 0 ∧
    -14 / 5 < r1 ∧ r1 < -5 / 2 ∧ -5 / 2 < r2 ∧ r2 < -2 ∧ -2 < r3 ∧ r3 < -1 ∧ -1 < r4 ∧ r4 < 0 ∧ 0 < r5 ∧ r5 < 1 := by
  have hc : Continuous fun x => golayR.eval x := golayR.continuous
  obtain ⟨r1, ⟨a1, b1⟩, h1⟩ := root_between hc (by norm_num : (-14 / 5 : ℝ) ≤ -5 / 2)
    (by simp only [golayR_eval]; norm_num)
  obtain ⟨r2, ⟨a2, b2⟩, h2⟩ := root_between hc (by norm_num : (-5 / 2 : ℝ) ≤ -2) (by simp only [golayR_eval]; norm_num)
  obtain ⟨r3, ⟨a3, b3⟩, h3⟩ := root_between hc (by norm_num : (-2 : ℝ) ≤ -1) (by simp only [golayR_eval]; norm_num)
  obtain ⟨r4, ⟨a4, b4⟩, h4⟩ := root_between hc (by norm_num : (-1 : ℝ) ≤ 0) (by simp only [golayR_eval]; norm_num)
  obtain ⟨r5, ⟨a5, b5⟩, h5⟩ := root_between hc (by norm_num : (0 : ℝ) ≤ 1) (by simp only [golayR_eval]; norm_num)
  exact ⟨r1, r2, r3, r4, r5, h1, h2, h3, h4, h5, a1, b1, a2, b2, a3, b3, a4, b4, a5, b5⟩

/-- **The Golay code keeps its matter on the real angles**: up to `12597` its Duursma polynomial is `u⁵ R(1/u + 2u)`,
and `R`'s five roots are real with `λ² ≤ 8`. On the touch picture: the Golay code's matter sits at real angles. -/
theorem golay_codeRH : CodeRH (duursmaP 12597 [13, 78, 260, 624, 1182, 1836, 2364, 2496, 2080, 1248, 416]) := by
  intro s hs
  refine (line_iff_real_angle (by norm_num : 1 < 2) _).1 ((circle_iff_line s).1 ?_)
  set u := (2 : ℂ) ^ (-s)
  have hu : u ≠ 0 := two_cpow_ne_zero s
  have e : ((List.range ([13, 78, 260, 624, 1182, 1836, 2364, 2496, 2080, 1248, 416] : List ℤ).length).map fun i =>
      (([13, 78, 260, 624, 1182, 1836, 2364, 2496, 2080, 1248, 416] : List ℤ).getD i 0 : ℂ) * u ^ i).sum =
      13 + 78 * u + 260 * u ^ 2 + 624 * u ^ 3 + 1182 * u ^ 4 + 1836 * u ^ 5 + 2364 * u ^ 6 + 2496 * u ^ 7 +
        2080 * u ^ 8 + 1248 * u ^ 9 + 416 * u ^ 10 := by
    simp [List.range_succ]; ring
  have hp := (duursmaP_eq_zero (by norm_num) _ _).1 hs
  rw [e] at hp
  set μ : ℂ := 1 / u + 2 * u with hμdef
  have hR : (golayR.map (algebraMap ℝ ℂ)).eval μ = 0 := by
    rw [golayR_map_eval]
    have hid : u ^ 5 * (13 * μ ^ 5 + 78 * μ ^ 4 + 130 * μ ^ 3 - 118 * μ - 36) =
        13 + 78 * u + 260 * u ^ 2 + 624 * u ^ 3 + 1182 * u ^ 4 + 1836 * u ^ 5 + 2364 * u ^ 6 + 2496 * u ^ 7 +
          2080 * u ^ 8 + 1248 * u ^ 9 + 416 * u ^ 10 := by
      rw [hμdef]; field_simp; ring
    exact (mul_eq_zero.1 (hid.trans hp)).resolve_left (pow_ne_zero 5 hu)
  obtain ⟨r1, r2, r3, r4, r5, h1, h2, h3, h4, h5, a1, b1, a2, b2, a3, b3, a4, b4, a5, b5⟩ := golay_five_roots
  have hcard : ({r1, r2, r3, r4, r5} : Finset ℝ).card = 5 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_singleton]
    all_goals simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    all_goals (repeat' constructor) <;> intro h <;> linarith
  obtain ⟨r, hrS, hμ⟩ := root_mem_of_card golayR_ne_zero {r1, r2, r3, r4, r5}
    (by intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> assumption)
    (by rw [golayR_natDegree, hcard]) hR
  have hb : -14 / 5 < r ∧ r < 1 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hrS
    rcases hrS with rfl | rfl | rfl | rfl | rfl <;> constructor <;> linarith
  apply on_circle_of_factor (lam := r) (by nlinarith)
  rw [← hμ, hμdef]
  field_simp
  ring

/-- `R₉`: up to `3187041`, `e₈³`'s Duursma polynomial is `u⁹ R₉(1/u + 2u)`. -/
noncomputable def e8cubeR (x : ℝ) : ℝ :=
  12597 * x ^ 9 + 25194 * x ^ 8 - 201552 * x ^ 7 - 403104 * x ^ 6 + 947336 * x ^ 5 + 1854528 * x ^ 4 -
    1309672 * x ^ 3 - 2418624 * x ^ 2 + 292648 * x + 430896

theorem two_sqrt_two_lt : 2 * Real.sqrt 2 < 29 / 10 := by
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]

theorem continuous_two_rpow : Continuous fun x : ℝ => (2 : ℝ) ^ x :=
  continuous_iff_continuousAt.2 fun _ => Real.continuousAt_const_rpow (by norm_num)

/-- **`e₈³` has a mode in the band**: some `½ < σ₀ < 1` has `T = 2^{−σ₀}` a zero of its Duursma polynomial. Its Hecke
value `2^{σ₀} + 2^{1−σ₀}` lies strictly between the edge `2√2` and the photon `3`, and `(σ₀ − ½) log 2` is strictly inside
the touch and not zero. On the touch picture: a code whose matter sits in the band, where a counterexample to RH would. -/
theorem e8cube_mode_in_band : ∃ σ₀ : ℝ, 1 / 2 < σ₀ ∧ σ₀ < 1 ∧
    duursmaP 3187041 e8cubeCoeffs ((2 : ℂ) ^ (-(σ₀ : ℂ))) = 0 ∧
    2 * Real.sqrt 2 < (2 : ℝ) ^ σ₀ + (2 : ℝ) ^ (1 - σ₀) ∧ (2 : ℝ) ^ σ₀ + (2 : ℝ) ^ (1 - σ₀) < 2 + 1 ∧
    |imAngle 2 σ₀| < touch (((2 : ℕ) : ℝ) + 1) ∧ imAngle 2 σ₀ ≠ 0 := by
  obtain ⟨μ, ⟨hμ1, hμ2⟩, hμ⟩ := root_between (f := e8cubeR) (by unfold e8cubeR; fun_prop)
    (by norm_num : (29 / 10 : ℝ) ≤ 3) (by unfold e8cubeR; norm_num)
  set g : ℝ → ℝ := fun x => (2 : ℝ) ^ x + (2 : ℝ) ^ (1 - x) with hg
  have hgc : Continuous g := continuous_two_rpow.add (continuous_two_rpow.comp (continuous_const.sub continuous_id))
  have hg0 : g (1 / 2) = 2 * Real.sqrt 2 := by
    simp only [hg]; rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]; ring
  have hg1 : g 1 = 3 := by simp only [hg]; norm_num
  obtain ⟨σ₀, ⟨hσ1, hσ2⟩, hgσ⟩ := intermediate_value_Ioo (by norm_num : (1 / 2 : ℝ) ≤ 1) hgc.continuousOn
    (show μ ∈ Set.Ioo (g (1 / 2)) (g 1) by rw [hg0, hg1]; exact ⟨by linarith [two_sqrt_two_lt], hμ2⟩)
  set t : ℝ := (2 : ℝ) ^ (-σ₀) with ht
  have ht0 : 0 < t := Real.rpow_pos_of_pos (by norm_num) _
  have hinv : 1 / t = (2 : ℝ) ^ σ₀ := by rw [ht, Real.rpow_neg (by norm_num)]; field_simp
  have h2t : 2 * t = (2 : ℝ) ^ (1 - σ₀) := by
    rw [ht, Real.rpow_sub (by norm_num), Real.rpow_one, Real.rpow_neg (by norm_num)]; ring
  have hμt : 1 / t + 2 * t = μ := by rw [hinv, h2t]; exact hgσ
  have hcast : (2 : ℂ) ^ (-(σ₀ : ℂ)) = (t : ℂ) := by
    rw [ht, Complex.ofReal_cpow (by norm_num)]; push_cast; ring_nf
  have hpoly : (12597 + 25194 * t + 25194 * t ^ 2 - 60424 * t ^ 4 - 160992 * t ^ 5 - 301496 * t ^ 6 - 481728 * t ^ 7 -
      710952 * t ^ 8 - 1014288 * t ^ 9 - 1421904 * t ^ 10 - 1926912 * t ^ 11 - 2411968 * t ^ 12 - 2575872 * t ^ 13 -
      1933568 * t ^ 14 + 3224832 * t ^ 16 + 6449664 * t ^ 17 + 6449664 * t ^ 18 : ℝ) = 0 := by
    have hid : t ^ 9 * e8cubeR (1 / t + 2 * t) = 12597 + 25194 * t + 25194 * t ^ 2 - 60424 * t ^ 4 - 160992 * t ^ 5 -
        301496 * t ^ 6 - 481728 * t ^ 7 - 710952 * t ^ 8 - 1014288 * t ^ 9 - 1421904 * t ^ 10 - 1926912 * t ^ 11 -
        2411968 * t ^ 12 - 2575872 * t ^ 13 - 1933568 * t ^ 14 + 3224832 * t ^ 16 + 6449664 * t ^ 17 +
        6449664 * t ^ 18 := by
      unfold e8cubeR; field_simp; ring
    rw [← hid, hμt, hμ, mul_zero]
  refine ⟨σ₀, hσ1, hσ2, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hcast, duursmaP_eq_zero (by norm_num)]
    simp [e8cubeCoeffs, List.range_succ]
    have := congrArg (fun x : ℝ => (x : ℂ)) hpoly
    push_cast at this
    linear_combination this
  · have e : (2 : ℝ) ^ σ₀ + (2 : ℝ) ^ (1 - σ₀) = μ := hgσ
    rw [e]; linarith [two_sqrt_two_lt]
  · have e : (2 : ℝ) ^ σ₀ + (2 : ℝ) ^ (1 - σ₀) = μ := hgσ
    rw [e]; linarith
  · exact (strip_iff_inside_touch (by norm_num : 1 < 2) σ₀).1 ⟨by linarith, hσ2⟩
  · intro h; have := (line_iff_real_angle (by norm_num : 1 < 2) σ₀).1 h; linarith

/-- **`e₈³` breaks the code's Riemann hypothesis.** -/
theorem not_e8cube_codeRH : ¬ CodeRH (duursmaP 3187041 e8cubeCoeffs) := by
  intro h
  obtain ⟨σ₀, h1, _, hP, _⟩ := e8cube_mode_in_band
  have := h (σ₀ : ℂ) hP
  rw [Complex.ofReal_re] at this
  linarith

/-! ## 4. The speed of light is constant -/

/-- **Light moves one half-step per step, for every probe prime and every page**: in a family of lattice classes, light
from `i` is at `j` after `t + 1` steps iff it is at some `k` after `t` steps and `j` is a half-step of `k`. The rule does
not involve `q`. On the touch picture: the light cone on the lattice, one ring per step on every page. -/
theorem light_one_step {ι : Type*} [Fintype ι] [DecidableEq ι] (F : HalfStepFamily ι) (t : ℕ) (i j : ι) :
    ((Matrix.of fun a b => F.count a b) ^ (t + 1)) i j ≠ 0 ↔
      ∃ k, ((Matrix.of fun a b => F.count a b) ^ t) i k ≠ 0 ∧ F.count k j ≠ 0 := by
  rw [pow_succ, Matrix.mul_apply]
  simp only [Matrix.of_apply, ne_eq, Finset.sum_eq_zero_iff, Finset.mem_univ, true_implies, not_forall, mul_eq_zero,
    not_or]

/-- The velocity of `k` golden rungs of rapidity, `tanh (k log φ)`. -/
noncomputable def rungVel (k : ℤ) : ℝ := Real.tanh (k * Real.log Real.goldenRatio)

/-- Relativistic addition of velocities, with the speed of light `1`. -/
noncomputable def addVel (a b : ℝ) : ℝ := (a + b) / (1 + a * b)

/-- **One golden rung is the velocity `1/√5`**: `tanh (log φ) = 1/√5`. -/
theorem rungVel_one : rungVel 1 = 1 / Real.sqrt 5 := by
  unfold rungVel
  rw [Int.cast_one, one_mul, Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, Real.exp_neg,
    Real.exp_log Real.goldenRatio_pos, Real.inv_goldenRatio]
  have h1 : Real.goldenRatio - -Real.goldenConj = 1 := by linarith [Real.goldenRatio_add_goldenConj]
  have h2 : Real.goldenRatio + -Real.goldenConj = Real.sqrt 5 := by linarith [Real.goldenRatio_sub_goldenConj]
  rw [h1, h2]
  have : Real.sqrt 5 ≠ 0 := by positivity
  field_simp

/-- **No golden frame reaches light**: `|tanh (k log φ)| < 1` for every number of rungs `k`. -/
theorem rungVel_lt_one (k : ℤ) : |rungVel k| < 1 :=
  abs_lt.2 ⟨Real.neg_one_lt_tanh _, Real.tanh_lt_one _⟩

/-- **The speed of light is the same in every golden frame**: light seen from a frame boosted by `k` rungs still moves at
`1`, `v ⊕ 1 = 1`. On the touch picture: the rungs are frames, and the speed of light is constant across them. -/
theorem light_constant_in_rungs (k : ℤ) : addVel (rungVel k) 1 = 1 := by
  unfold addVel
  have : 0 < 1 + rungVel k := by linarith [(abs_lt.1 (rungVel_lt_one k)).1]
  rw [mul_one, add_comm (rungVel k) 1, div_self this.ne']

/-- **Golden boosts keep the light cone**: `(φᵏ u)(φ⁻ᵏ v) = u v`, so `u v = 0` is kept. -/
theorem boost_keeps_cone (k : ℤ) (u v : ℝ) :
    (Real.goldenRatio ^ k * u) * (Real.goldenRatio ^ (-k) * v) = u * v := by
  have h : Real.goldenRatio ^ k ≠ 0 := zpow_ne_zero k Real.goldenRatio_pos.ne'
  rw [zpow_neg]; field_simp

/-- **At the golden scale the photon is one rung**: at `x = φ²` the pole `σ = 1` has rapidity `(1 − ½) log φ² = log φ`. -/
theorem photon_one_rung_at_golden_scale : (1 - 1 / 2) * Real.log (Real.goldenRatio ^ 2) = Real.log Real.goldenRatio := by
  rw [Real.log_pow]; push_cast; ring

/-- **The `tanh` of a prime's touch is the hole's surface gravity, not a speed**: `tanh (touch (p + 1)) = p κ₊`. -/
theorem tanh_touch_eq_surface_gravity {p : ℝ} (hp : 1 < p) :
    Real.tanh (touch (p + 1)) = p * RH.KerrComplexTime.kp ((p + 1) / 4) (Real.sqrt p / 2) := by
  rw [(RH.ErgoTemp.surface_gravity_prime hp).2]
  have : p ≠ 0 := by linarith
  field_simp

end RH.CodesLight

#print axioms RH.CodesLight.hamming_duursma
#print axioms RH.CodesLight.e8e8_duursma
#print axioms RH.CodesLight.golay_duursma
#print axioms RH.CodesLight.e8cube_duursma
#print axioms RH.CodesLight.code_photon
#print axioms RH.CodesLight.circle_iff_line
#print axioms RH.CodesLight.hamming_codeRH
#print axioms RH.CodesLight.e8e8_codeRH
#print axioms RH.CodesLight.golay_codeRH
#print axioms RH.CodesLight.e8cube_mode_in_band
#print axioms RH.CodesLight.not_e8cube_codeRH
#print axioms RH.CodesLight.light_one_step
#print axioms RH.CodesLight.rungVel_one
#print axioms RH.CodesLight.light_constant_in_rungs
#print axioms RH.CodesLight.boost_keeps_cone
#print axioms RH.CodesLight.photon_one_rung_at_golden_scale
#print axioms RH.CodesLight.tanh_touch_eq_surface_gravity
