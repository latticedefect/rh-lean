/-
Intake (not built). Source: hexagon:2611.00175v1, "The Hawking–Page transition at weak coupling"
(https://hexagonmath.org/2611.00175v1; N = 4 super Yang–Mills on S³), read against the fold rungs of
`RH.KerrComplexTime` (`Vendor/Whole/Nov07/KerrComplexTime.lean`), the arch kernel and the D4 / E8 spectra.
Notes: `NOTES.md` in this folder.
-/
import Mathlib
import Vendor.Whole.Nov07.KerrComplexTime
import Definitions.Def_RH_Triangle_HornWick
import Theorems.Thm_RH_DLadder_Four_mellin_P4reg_eq_zero_iff_zeta
import Theorems.Thm_RH_DLadder_mellin_P8reg_eq_zero_iff_zeta
import Theorems.Thm_RH_FoldOrbits_rungDefinite_four
import Theorems.Thm_RH_Counting_B_rh_iff_floor_ge_flips
import Theorems.Thm_RH_Counting_B_archKernel_eq_two_thetaDeriv
import Theorems.Thm_RH_DLadder_Four_ZZ4_eq_zeta
import Theorems.Thm_RH_DLadder_ZE8_eq_zeta
import Theorems.Thm_RH_DLadder_rE8_eq
import Theorems.Thm_RH_DLadder_Four_card_S_eq
import Definitions.Def_RH_LineCount_DLadderMap

namespace RH.HawkingPage

open Real

/-! ## The free theory on S³ (paper §2) -/

/-- The single-letter partition function of `N = 4` super Yang–Mills on `S³` in `y = √x = e^{−β/2}` (paper eq. 9). -/
noncomputable def z (y : ℝ) : ℝ := 2 * y ^ 2 * (3 - y) / (1 - y) ^ 3

/-- The free Hagedorn value `y_H = 2 − √3` (paper eqs. 14, 15). -/
noncomputable def yH : ℝ := 2 - Real.sqrt 3

lemma sqrt3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)

lemma sqrt3_gt : (1.7 : ℝ) < Real.sqrt 3 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)

lemma sqrt3_lt : Real.sqrt 3 < 1.8 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)

lemma yH_pos : 0 < yH := by unfold yH; linarith [sqrt3_lt]

lemma yH_lt_one : yH < 1 := by unfold yH; linarith [sqrt3_gt]

/-- `y_H` is the root in `(0, 1)` of `y² − 4y + 1` (paper eq. 14). -/
lemma yH_quad : yH ^ 2 - 4 * yH + 1 = 0 := by unfold yH; nlinarith [sqrt3_sq]

/-- `z(y_H) = 1`: the Hagedorn point of the free theory (paper eq. 14). -/
theorem z_yH : z yH = 1 := by
  have h1 : (1 - yH) ≠ 0 := by linarith [yH_lt_one]
  unfold z; rw [div_eq_one_iff_eq (pow_ne_zero 3 h1)]
  have h2 : yH ^ 2 = 4 * yH - 1 := by linarith [yH_quad]
  have h3 : yH ^ 3 = 15 * yH - 4 := by rw [pow_succ, h2]; nlinarith
  nlinarith

/-- `dz/dy = 12y/(1 − y)⁴`. -/
theorem z_hasDerivAt (y : ℝ) (hy : y ≠ 1) : HasDerivAt z (12 * y / (1 - y) ^ 4) y := by
  have h1 : (1 - y) ≠ 0 := sub_ne_zero.mpr (Ne.symm hy)
  have a : HasDerivAt (fun y : ℝ => y ^ 2) (2 * y) y := by simpa using hasDerivAt_pow 2 y
  have b : HasDerivAt (fun y : ℝ => 3 - y) (-1) y := by simpa using (hasDerivAt_id y).const_sub 3
  have c : HasDerivAt (fun y : ℝ => 1 - y) (-1) y := by simpa using (hasDerivAt_id y).const_sub 1
  have hn : HasDerivAt (fun y : ℝ => 2 * y ^ 2 * (3 - y)) (2 * (2 * y) * (3 - y) + 2 * y ^ 2 * (-1)) y :=
    (a.const_mul 2).mul b
  have hd : HasDerivAt (fun y : ℝ => (1 - y) ^ 3) (3 * (1 - y) ^ 2 * (-1)) y :=
    (c.pow 3).congr_deriv (by norm_num)
  have key : HasDerivAt (fun y : ℝ => 2 * y ^ 2 * (3 - y) / (1 - y) ^ 3) _ y := hn.div hd (pow_ne_zero 3 h1)
  unfold z
  exact key.congr_deriv (by field_simp; ring)

/-- `x z′(x) = (y/2) dz/dy = 3/2` at the Hagedorn point (paper, below eq. 24). -/
theorem slope_yH : yH / 2 * (12 * yH / (1 - yH) ^ 4) = 3 / 2 := by
  have h1 : (1 - yH) ≠ 0 := by linarith [yH_lt_one]
  have hq : (1 - yH) ^ 2 = 2 * yH := by nlinarith [yH_quad]
  rw [show (1 - yH) ^ 4 = ((1 - yH) ^ 2) ^ 2 by ring, hq]
  have : yH ≠ 0 := yH_pos.ne'
  field_simp; ring

/-- `d₁(x_H) = 3/2` (paper eqs. 36, 37): the logarithm's coefficient is the square of the Hagedorn polynomial. -/
theorem d1_yH :
    2 * (1 + yH) ^ 2 / (1 - yH) ^ 6 *
      (-(1 - 4 * yH + yH ^ 2) ^ 2 * Real.log (1 - yH ^ 2) - yH ^ 2 * (1 - 8 * yH + 2 * yH ^ 2)) = 3 / 2 := by
  have h0 : 1 - 4 * yH + yH ^ 2 = 0 := by linarith [yH_quad]
  have hq : (1 - yH) ^ 2 = 2 * yH := by nlinarith [yH_quad]
  have hp : (1 + yH) ^ 2 = 6 * yH := by nlinarith [yH_quad]
  have h8 : 1 - 8 * yH + 2 * yH ^ 2 = -1 := by nlinarith [yH_quad]
  rw [h0, h8, hp, show (1 - yH) ^ 6 = ((1 - yH) ^ 2) ^ 3 by ring, hq]
  have : yH ≠ 0 := yH_pos.ne'
  field_simp; ring

/-! ## The gap and the three saddles (paper §3) -/

/-- The one-mode density `1 + 2u cos θ` is non-negative iff `|u| ≤ ½` (paper eq. 16). -/
theorem density_nonneg_iff (u : ℝ) : (∀ θ : ℝ, 0 ≤ 1 + 2 * u * Real.cos θ) ↔ |u| ≤ 1 / 2 := by
  constructor
  · intro h
    have h0 := h 0
    have hpi := h Real.pi
    simp at h0 hpi
    rw [abs_le]; constructor <;> linarith
  · intro h θ
    rw [abs_le] at h
    have hc := Real.neg_one_le_cos θ
    have hc' := Real.cos_le_one θ
    nlinarith [h.1, h.2]

/-- The two branches of the Gross–Witten–Wadia potential (paper eq. 19) agree at `u = ½` in value, first and second
derivative; the gapped branch's third derivative there is `8`, so `V − u² = (4/3)ε³` to leading order (paper eq. 20). -/
theorem gww_join :
    ((1 : ℝ) / 2) ^ 2 = 1 / 4 - 1 / 2 * Real.log (2 * (1 - 1 / 2)) ∧
    HasDerivAt (fun u : ℝ => 1 / 4 - 1 / 2 * Real.log (2 * (1 - u))) (2 * (1 / 2 : ℝ)) (1 / 2) ∧
    HasDerivAt (fun u : ℝ => 1 / (2 * (1 - u))) (2 : ℝ) (1 / 2) ∧
    HasDerivAt (fun u : ℝ => 1 / (2 * (1 - u) ^ 2)) (8 : ℝ) (1 / 2) := by
  have c : HasDerivAt (fun u : ℝ => 1 - u) (-1) (1 / 2) := by simpa using (hasDerivAt_id (1 / 2 : ℝ)).const_sub 1
  have h : HasDerivAt (fun u : ℝ => 2 * (1 - u)) (2 * (-1)) (1 / 2) := c.const_mul 2
  have h2 : HasDerivAt (fun u : ℝ => 2 * (1 - u) ^ 2) (2 * (2 * (1 - 1 / 2) * (-1))) (1 / 2) :=
    ((c.pow 2).congr_deriv (by norm_num)).const_mul 2
  refine ⟨by norm_num, ?_, ?_, ?_⟩
  · have k : HasDerivAt (fun u : ℝ => 1 / 4 - 1 / 2 * Real.log (2 * (1 - u))) _ (1 / 2) :=
      ((h.log (by norm_num)).const_mul (1 / 2)).const_sub (1 / 4)
    exact k.congr_deriv (by norm_num)
  · have k : HasDerivAt (fun u : ℝ => 1 / (2 * (1 - u))) _ (1 / 2) :=
      (hasDerivAt_const (1 / 2 : ℝ) (1 : ℝ)).div h (by norm_num)
    exact k.congr_deriv (by norm_num)
  · have k : HasDerivAt (fun u : ℝ => 1 / (2 * (1 - u) ^ 2)) _ (1 / 2) :=
      (hasDerivAt_const (1 / 2 : ℝ) (1 : ℝ)).div h2 (by norm_num)
    exact k.congr_deriv (by norm_num)

/-- With `b < 0` (`B = |b|`): the barrier top `u_s² = m/(2B)` (the small black hole, paper eq. 22) lies below the gap
`u = ½` iff `m < B/2`, and the value `¼m − B/16` of the action at the new minimum (the large black hole) changes sign
at `m = B/4` (paper table 2). -/
theorem landau_thresholds (m B : ℝ) (hB : 0 < B) :
    (m / (2 * B) < (1 / 2 : ℝ) ^ 2 ↔ m < B / 2) ∧ (m / 4 - B / 16 < 0 ↔ m < B / 4) := by
  refine ⟨?_, ?_⟩
  · rw [div_lt_iff₀ (by positivity)]; constructor <;> intro h <;> nlinarith
  · constructor <;> intro h <;> linarith

/-! ## The rung dictionary: temperature is the touching angle -/

/-- The Boltzmann variable of fold rung `D`: `y_D = (√(D−1) − 1)/(√(D−1) + 1)`. -/
noncomputable def yRung (D : ℝ) : ℝ := (Real.sqrt (D - 1) - 1) / (Real.sqrt (D - 1) + 1)

lemma one_lt_sqrt {D : ℝ} (hD : 2 < D) : 1 < Real.sqrt (D - 1) :=
  (Real.lt_sqrt (by norm_num)).mpr (by norm_num; linarith)

/-- `y_D = tanh(touch_D / 2)`, where `touch_D = ½ log(D − 1) = ½ log(r₊/r₋)` is the imaginary angle at which the rung's
two ergospheres touch (`RH.KerrComplexTime.foldKerr_touch`). -/
theorem yRung_eq_tanh_touch {D : ℝ} (hD : 2 < D) :
    yRung D = Real.tanh (Real.log (RH.KerrComplexTime.rp (D / 4) (Real.sqrt (D - 1) / 2) /
      RH.KerrComplexTime.rm (D / 4) (Real.sqrt (D - 1) / 2)) / 2 / 2) := by
  rw [RH.KerrComplexTime.foldKerr_touch hD]
  set e := Real.exp (Real.log (D - 1) / 2 / 2) with he
  have hepos : 0 < e := Real.exp_pos _
  have h4 : e ^ 4 = D - 1 := by
    rw [he, ← Real.exp_nat_mul]; push_cast
    rw [show (4 : ℝ) * (Real.log (D - 1) / 2 / 2) = Real.log (D - 1) by ring, Real.exp_log (by linarith)]
  have hs : Real.sqrt (D - 1) = e ^ 2 := by
    rw [← h4, show e ^ 4 = (e ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg e)]
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, Real.exp_neg, ← he]
  unfold yRung; rw [hs]
  have : e ≠ 0 := hepos.ne'
  field_simp

/-- `y_D + 1/y_D = 2/κ₋(D) = 2D/(D − 2)`, i.e. `sech(β_D/2) = κ₋(D)`: the inner horizon's surface gravity is the
hyperbolic secant of half the inverse temperature. -/
theorem yRung_add_inv {D : ℝ} (hD : 2 < D) :
    yRung D + (yRung D)⁻¹ = 2 / RH.KerrComplexTime.km (D / 4) (Real.sqrt (D - 1) / 2) := by
  have hs : Real.sqrt (D - 1) ^ 2 = D - 1 := Real.sq_sqrt (by linarith)
  have ht := one_lt_sqrt hD
  rw [(RH.KerrComplexTime.foldKerr_kappa hD).1]
  unfold yRung
  have a1 : Real.sqrt (D - 1) - 1 ≠ 0 := by linarith
  have a2 : Real.sqrt (D - 1) + 1 ≠ 0 := by linarith
  have a3 : D - 2 ≠ 0 := by linarith
  have a4 : D ≠ 0 := by linarith
  rw [inv_div]; field_simp; nlinarith [hs]

/-- The photon rung `D = 4` sits at the free Hagedorn point of the theory on `S³`. -/
theorem yRung_four : yRung 4 = yH := by
  unfold yRung yH
  rw [show (4 : ℝ) - 1 = 3 by norm_num, div_eq_iff (by linarith [sqrt3_gt])]
  nlinarith [sqrt3_sq]

/-- `((1 + y_H)/(1 − y_H))² = κ₋/κ₊` of the photon rung (`= D − 1 = 3`). -/
theorem hagedorn_eq_rung_ratio :
    ((1 + yH) / (1 - yH)) ^ 2 = RH.KerrComplexTime.km (4 / 4) (Real.sqrt (4 - 1) / 2) /
      RH.KerrComplexTime.kp (4 / 4) (Real.sqrt (4 - 1) / 2) := by
  rw [RH.KerrComplexTime.foldKerr_ratio (D := 4) (by norm_num)]
  have hq : (1 - yH) ^ 2 = 2 * yH := by nlinarith [yH_quad]
  have hp : (1 + yH) ^ 2 = 6 * yH := by nlinarith [yH_quad]
  rw [div_pow, hp, hq]
  have : yH ≠ 0 := yH_pos.ne'
  field_simp; norm_num

/-- **The mass of the Polyakov loop on rung `D`**: `m₁² = 1 − z(y_D) = √(D − 1)·(4 − D)/2`. With the corner line
`Re w = σ = D/4` this is `2√(4σ − 1)(1 − σ)`: it is `1` at the critical line `σ = ½` (zero temperature, the extremal
rung) and vanishes exactly at `σ = 1`, the line of the pole. -/
theorem polyakovMass_rung {D : ℝ} (hD : 2 < D) :
    1 - z (yRung D) = Real.sqrt (D - 1) * (4 - D) / 2 := by
  obtain ⟨t, ht, hs, hdef⟩ : ∃ t : ℝ, 1 < t ∧ t ^ 2 = D - 1 ∧ Real.sqrt (D - 1) = t :=
    ⟨_, one_lt_sqrt hD, Real.sq_sqrt (by linarith), rfl⟩
  unfold z yRung; rw [hdef]
  have hD' : D = t ^ 2 + 1 := by linarith
  rw [hD']
  have a2 : t + 1 ≠ 0 := by linarith
  have e : 1 - (t - 1) / (t + 1) = 2 / (t + 1) := by field_simp; ring
  have e3 : 3 - (t - 1) / (t + 1) = (2 * t + 4) / (t + 1) := by field_simp; ring
  rw [e, e3]; field_simp; ring

/-- **Confined iff no hotter than the photon rung**: `z(y_D) ≤ 1` iff `D ≤ 4`. -/
theorem confined_iff {D : ℝ} (hD : 2 < D) : z (yRung D) ≤ 1 ↔ D ≤ 4 := by
  have h := polyakovMass_rung hD
  have ht : 0 < Real.sqrt (D - 1) := lt_trans one_pos (one_lt_sqrt hD)
  constructor
  · intro hz
    by_contra h4
    have : Real.sqrt (D - 1) * (4 - D) < 0 := mul_neg_of_pos_of_neg ht (by linarith)
    linarith
  · intro h4
    have : 0 ≤ Real.sqrt (D - 1) * (4 - D) := mul_nonneg ht.le (by linarith)
    linarith

/-- The Hagedorn point is the photon rung and no other: `z(y_D) = 1` iff `D = 4`. -/
theorem hagedorn_iff_photon_rung {D : ℝ} (hD : 2 < D) : z (yRung D) = 1 ↔ D = 4 := by
  have h := polyakovMass_rung hD
  have ht : 0 < Real.sqrt (D - 1) := lt_trans one_pos (one_lt_sqrt hD)
  constructor
  · intro hz
    have h0 : Real.sqrt (D - 1) * (4 - D) = 0 := by linarith
    rcases mul_eq_zero.mp h0 with h1 | h1
    · exact absurd h1 ht.ne'
    · linarith
  · intro h4
    subst h4
    rw [show (4 : ℝ) - 4 = 0 by norm_num, mul_zero, zero_div] at h
    linarith

/-- The confined phase in the rung's own temperature: `z(y_D) ≤ 1` iff the inner-horizon temperature `κ₋/(2π)` is at
most the photon rung's. -/
theorem confined_iff_temp {D : ℝ} (hD : 2 < D) :
    z (yRung D) ≤ 1 ↔
      RH.KerrComplexTime.km (D / 4) (Real.sqrt (D - 1) / 2) / (2 * Real.pi) ≤
        RH.KerrComplexTime.km (4 / 4) (Real.sqrt (4 - 1) / 2) / (2 * Real.pi) :=
  (confined_iff hD).trans (RH.KerrComplexTime.foldKerr_temp_le_photon_iff hD).symm

/-! ## The door -/

/-- **RH from the confined phase**: if every fold rung in the confined phase of the theory on `S³` (`z(y_D) ≤ 1`:
the Polyakov loop's mass is non-negative) has no zero of `rungM D` on its corner line, then RH. -/
theorem riemannHypothesis_of_confined_rungs
    (h : ∀ D : ℝ, 2 < D → z (yRung D) ≤ 1 → RH.FoldOrbits.RungDefinite D) : RiemannHypothesis :=
  RH.KerrComplexTime.rh_iff_corner.mpr fun D h2 h4 => h D h2 ((confined_iff h2).mpr h4)

/-- **RH is the confined phase**: RH iff every confined rung is definite. The deconfined rungs (`D > 4`) are not in
the statement; among them the lattice rungs `8k` are definite and `8n + 12` are not (`RH.KerrComplexTime.lattice_rungs`). -/
theorem rh_iff_confined_rungs :
    RiemannHypothesis ↔ ∀ D : ℝ, 2 < D → z (yRung D) ≤ 1 → RH.FoldOrbits.RungDefinite D :=
  ⟨fun hRH D h2 hz => RH.KerrComplexTime.rh_iff_corner.mp hRH D h2 ((confined_iff h2).mp hz),
    riemannHypothesis_of_confined_rungs⟩

/-- Strictly confined (the Polyakov loop's mass is positive) iff strictly cooler than the photon rung. -/
theorem confined_strict_iff {D : ℝ} (hD : 2 < D) : z (yRung D) < 1 ↔ D < 4 := by
  rw [lt_iff_le_and_ne, confined_iff hD, Ne, hagedorn_iff_photon_rung hD, lt_iff_le_and_ne]

/-- **The Hagedorn rung is definite**: at the Hagedorn point itself (`z(y_D) = 1`, the photon rung) there is no zero on
the corner line; this is the sealed `RH.FoldOrbits.rungDefinite_four` (the corner line is `Re w = 1`). -/
theorem hagedorn_rung_definite {D : ℝ} (hD : 2 < D) (h : z (yRung D) = 1) : RH.FoldOrbits.RungDefinite D := by
  rw [(hagedorn_iff_photon_rung hD).mp h]
  exact RH.FoldOrbits.rungDefinite_four

/-- **RH is the interior of the confined phase**: RH iff every rung on which the Polyakov loop's mass is strictly
positive is definite. The boundary (the Hagedorn point) is `hagedorn_rung_definite`; the deconfined side is not in the
statement. -/
theorem rh_iff_strictly_confined_rungs :
    RiemannHypothesis ↔ ∀ D : ℝ, 2 < D → z (yRung D) < 1 → RH.FoldOrbits.RungDefinite D := by
  constructor
  · intro hRH D h2 hz
    exact rh_iff_confined_rungs.mp hRH D h2 hz.le
  · intro h
    refine riemannHypothesis_of_confined_rungs fun D h2 hz => ?_
    rcases lt_or_eq_of_le hz with hlt | heq
    · exact h D h2 hlt
    · exact hagedorn_rung_definite h2 heq

/-! ## The operator -/

/-- The free dilatation operator `D₀` has `2(k² − 1)` letters at energy `k/2`; termwise form of its spectral zeta. -/
lemma letter_term (s : ℂ) (hs0 : s ≠ 0) (hs2 : s - 2 ≠ 0) (k : ℕ) :
    (2 * ((k : ℂ) ^ 2 - 1)) * (1 / ((k : ℂ) / 2) ^ s) = 2 ^ (s + 1) * (1 / (k : ℂ) ^ (s - 2) - 1 / (k : ℂ) ^ s) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [Complex.zero_cpow hs0, Complex.zero_cpow hs2]
  · have hk0 : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
    have e1 : ((k : ℂ) / 2) ^ s = (k : ℂ) ^ s / 2 ^ s := by
      have := Complex.div_cpow_ofReal_nonneg (a := (k : ℝ)) (b := 2) (by positivity) (by norm_num) s
      simpa using this
    have e2 : (k : ℂ) ^ (s - 2) = (k : ℂ) ^ s / (k : ℂ) ^ 2 := by
      rw [Complex.cpow_sub _ _ hk0]; norm_num
    have e3 : (2 : ℂ) ^ (s + 1) = 2 ^ s * 2 := by rw [Complex.cpow_add _ _ (by norm_num)]; simp
    have hks : (k : ℂ) ^ s ≠ 0 := by simp [Complex.cpow_eq_zero_iff, hk0]
    have h2s : (2 : ℂ) ^ s ≠ 0 := by simp [Complex.cpow_eq_zero_iff]
    rw [e1, e2, e3]; field_simp

/-- **The spectral zeta of the free operator on the letters of `S³`**: `Tr D₀^{−s} = 2^{s+1}(ζ(s − 2) − ζ(s))`. -/
theorem letters_dirichlet (s : ℂ) (hs : 3 < s.re) :
    ∑' k : ℕ, (2 * ((k : ℂ) ^ 2 - 1)) * (1 / ((k : ℂ) / 2) ^ s)
      = 2 ^ (s + 1) * (riemannZeta (s - 2) - riemannZeta s) := by
  have h1 : 1 < (s - 2).re := by simp; linarith
  have h0 : 1 < s.re := by linarith
  have hs0 : s ≠ 0 := by intro h; rw [h] at hs; simp at hs; linarith
  have hs2 : s - 2 ≠ 0 := by intro h; rw [h] at h1; simp at h1; linarith
  rw [zeta_eq_tsum_one_div_nat_cpow h1, zeta_eq_tsum_one_div_nat_cpow h0,
    ← (Complex.summable_one_div_nat_cpow.mpr h1).tsum_sub (Complex.summable_one_div_nat_cpow.mpr h0), ← tsum_mul_left]
  exact tsum_congr fun k => letter_term s hs0 hs2 k

/-- An alternating sum is twice its even part less the whole. -/
lemma tsum_alternating_general (f : ℕ → ℂ) (hf : Summable f) :
    ∑' k : ℕ, (-1 : ℂ) ^ k * f k = 2 * ∑' k : ℕ, f (2 * k) - ∑' k : ℕ, f k := by
  have hg : Summable (fun k : ℕ => (-1 : ℂ) ^ k * f k) := by
    refine Summable.of_norm ?_
    simpa using hf.norm
  have i2 : Function.Injective (fun k : ℕ => 2 * k) := fun a b h => by simp only at h; omega
  have i3 : Function.Injective (fun k : ℕ => 2 * k + 1) := fun a b h => by simp only at h; omega
  have s1 := tsum_even_add_odd (f := f) (hf.comp_injective i2) (hf.comp_injective i3)
  have s2 := tsum_even_add_odd (f := fun k : ℕ => (-1 : ℂ) ^ k * f k) (hg.comp_injective i2) (hg.comp_injective i3)
  have ee : ∀ k : ℕ, (-1 : ℂ) ^ (2 * k) * f (2 * k) = f (2 * k) := fun k => by
    rw [Even.neg_one_pow (even_two_mul k), one_mul]
  have eo : ∀ k : ℕ, (-1 : ℂ) ^ (2 * k + 1) * f (2 * k + 1) = -f (2 * k + 1) := fun k => by
    rw [Odd.neg_one_pow (odd_two_mul_add_one k), neg_one_mul]
  simp only [ee, eo, tsum_neg] at s2
  linear_combination -s2 - s1

/-- The alternating zeta: `Σ (−1)^k k^{−p} = (2^{1−p} − 1) ζ(p)` for `Re p > 1`. -/
lemma tsum_alternating (p : ℂ) (hp : 1 < p.re) :
    ∑' k : ℕ, (-1 : ℂ) ^ k * (1 / (k : ℂ) ^ p) = (2 ^ (1 - p) - 1) * riemannZeta p := by
  have hf : Summable (fun k : ℕ => 1 / (k : ℂ) ^ p) := Complex.summable_one_div_nat_cpow.mpr hp
  have key := tsum_alternating_general _ hf
  have he : ∑' k : ℕ, 1 / ((2 * k : ℕ) : ℂ) ^ p = 2 ^ (-p) * ∑' k : ℕ, 1 / (k : ℂ) ^ p := by
    rw [← tsum_mul_left]
    refine tsum_congr fun k => ?_
    have := Complex.mul_cpow_ofReal_nonneg (a := 2) (b := (k : ℝ)) (by norm_num) (by positivity) p
    push_cast at this
    rw [Nat.cast_mul, Nat.cast_ofNat, this, Complex.cpow_neg, one_div, mul_inv, one_div]
  have e2 : (2 : ℂ) ^ (1 - p) = 2 * 2 ^ (-p) := by
    rw [sub_eq_add_neg, Complex.cpow_add _ _ (by norm_num)]; simp
  rw [key, he, zeta_eq_tsum_one_div_nat_cpow hp, e2]; ring

/-- **The twisted spectral zeta**: with the fermion sign `(−1)^k` (integer energies `+`, half-integer `−`; what the
second winding `u₂` sees), each zeta picks up its factor at the prime 2:
`Str D₀^{−s} = 2^{s+1}((1 − 2^{1−s}) ζ(s) − (1 − 2^{3−s}) ζ(s − 2))`. The untwisted sum (`letters_dirichlet`) has none. -/
theorem letters_dirichlet_twisted (s : ℂ) (hs : 3 < s.re) :
    ∑' k : ℕ, (-1 : ℂ) ^ k * ((2 * ((k : ℂ) ^ 2 - 1)) * (1 / ((k : ℂ) / 2) ^ s))
      = 2 ^ (s + 1) * ((1 - 2 ^ (1 - s)) * riemannZeta s - (1 - 2 ^ (3 - s)) * riemannZeta (s - 2)) := by
  have h1 : 1 < (s - 2).re := by simp; linarith
  have h0 : 1 < s.re := by linarith
  have hs0 : s ≠ 0 := by intro h; rw [h] at hs; simp at hs; linarith
  have hs2 : s - 2 ≠ 0 := by intro h; rw [h] at h1; simp at h1; linarith
  have t1 := tsum_alternating (s - 2) h1
  have t0 := tsum_alternating s h0
  have hg1 : Summable (fun k : ℕ => (-1 : ℂ) ^ k * (1 / (k : ℂ) ^ (s - 2))) :=
    Summable.of_norm_bounded (Complex.summable_one_div_nat_cpow.mpr h1).norm (fun k => by simp)
  have hg0 : Summable (fun k : ℕ => (-1 : ℂ) ^ k * (1 / (k : ℂ) ^ s)) :=
    Summable.of_norm_bounded (Complex.summable_one_div_nat_cpow.mpr h0).norm (fun k => by simp)
  have key : ∑' k : ℕ, (-1 : ℂ) ^ k * ((2 * ((k : ℂ) ^ 2 - 1)) * (1 / ((k : ℂ) / 2) ^ s))
      = 2 ^ (s + 1) * (∑' k : ℕ, (-1 : ℂ) ^ k * (1 / (k : ℂ) ^ (s - 2)) - ∑' k : ℕ, (-1 : ℂ) ^ k * (1 / (k : ℂ) ^ s)) := by
    rw [← hg1.tsum_sub hg0, ← tsum_mul_left]
    refine tsum_congr fun k => ?_
    rw [letter_term s hs0 hs2 k]; ring
  rw [key, t1, t0, show (1 : ℂ) - (s - 2) = 3 - s by ring]; ring

/-- The harmonic numbers are the digamma function: `ψ(j + 1) = h(j) − γ`. -/
theorem digamma_nat_add_one (j : ℕ) :
    Complex.digamma ((j : ℂ) + 1) = ((harmonic j : ℚ) : ℂ) - Real.eulerMascheroniConstant := by
  induction j with
  | zero => simp [Complex.digamma_one]
  | succ j ih =>
    have hs : ∀ m : ℕ, (j : ℂ) + 1 ≠ -(m : ℂ) := by
      intro m h
      have h' : ((j + 1 + m : ℕ) : ℂ) = 0 := by push_cast; linear_combination h
      exact absurd (Nat.cast_eq_zero.mp h') (by omega)
    rw [show ((j + 1 : ℕ) : ℂ) + 1 = ((j : ℂ) + 1) + 1 by push_cast; ring,
      Complex.digamma_apply_add_one _ hs, ih, harmonic_succ]
    push_cast; ring

/-- The eigenvalue `2h(j)` of the complete one-loop dilatation operator on the two-letter module `V_j`
(paper eq. 32), continued in the spin `j`: `2(ψ(j + 1) + γ)`. -/
noncomputable def oneLoop (j : ℂ) : ℂ := 2 * (Complex.digamma (j + 1) + Real.eulerMascheroniConstant)

/-- At integer spin it is the paper's `2h(j)`. -/
theorem oneLoop_nat (j : ℕ) : oneLoop j = 2 * ((harmonic j : ℚ) : ℂ) := by
  unfold oneLoop; rw [digamma_nat_add_one]; ring

/-- **The archimedean kernel is the one-loop operator at complex spin**: `k(τ) = Re ψ(¼ + iτ/2) − log π` is half the
one-loop eigenvalue at `j = −¾ + iτ/2`, less `γ + log π`. -/
theorem archKernel_eq_oneLoop (τ : ℝ) :
    RH.HornWick.Arch.archKernel τ =
      (oneLoop (-3 / 4 + (τ : ℂ) / 2 * Complex.I)).re / 2 - Real.eulerMascheroniConstant - Real.log Real.pi := by
  unfold RH.HornWick.Arch.archKernel oneLoop
  rw [show (-3 / 4 + (τ : ℂ) / 2 * Complex.I + 1) = 1 / 4 + (τ : ℂ) / 2 * Complex.I by ring]
  simp [Complex.mul_re]

/-! ## The twist: D4 carries the factor at 2, E8 does not -/

/-- Off the zeros of the two zetas, the zeros of the `ℤ⁴` spectrum are exactly the twist family `4^{1−s/2} = 1`. -/
theorem d4_twist_zeros {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 4) (h2 : s ≠ 2)
    (ha : riemannZeta (s / 2) ≠ 0) (hb : riemannZeta (s / 2 - 1) ≠ 0) :
    mellin (fun u => ((RH.DLadder.Four.P4reg u : ℝ) : ℂ)) s = 0 ↔ (4 : ℂ) ^ (1 - s / 2) = 1 := by
  rw [RH.DLadder.Four.mellin_P4reg_eq_zero_iff_zeta h0 h1 h2]
  simp [ha, hb]

/-- Off the zeros of its two zetas the `E₈` spectrum has no zero: the twist family is gone. -/
theorem e8_no_twist {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 8) (h2 : s ≠ 2)
    (ha : riemannZeta (s / 2) ≠ 0) (hb : riemannZeta (s / 2 - 3) ≠ 0) :
    mellin (fun u => ((RH.E8Absorption.P8reg u : ℝ) : ℂ)) s ≠ 0 := by
  rw [Ne, RH.DLadder.mellin_P8reg_eq_zero_iff_zeta h0 h1 h2]
  simp [ha, hb]

/-! ## The letter count -/

/-- **The letters of `S³`**: `z(y) = Σ_{k ≥ 2} 2(k² − 1) y^k` (`k = n + 2`; the `k = 1` term is zero): `2(k² − 1)` letters at
energy `k/2`. -/
theorem letters_hasSum (y : ℝ) (hy : |y| < 1) :
    HasSum (fun n : ℕ => 2 * (((n : ℝ) + 2) ^ 2 - 1) * y ^ (n + 2)) (z y) := by
  have hy' : ‖y‖ < 1 := by simpa using hy
  have h2 := hasSum_choose_mul_geometric_of_norm_lt_one 2 hy'
  have h1 := hasSum_choose_mul_geometric_of_norm_lt_one 1 hy'
  have h := ((h2.mul_left 4).add (h1.mul_left 2)).mul_left (y ^ 2)
  have hne : (1 - y) ≠ 0 := by have := abs_lt.mp hy; linarith
  have hf : (fun n : ℕ => 2 * (((n : ℝ) + 2) ^ 2 - 1) * y ^ (n + 2)) =
      fun i : ℕ => y ^ 2 * (4 * (((i + 2).choose 2 : ℕ) * y ^ i) + 2 * (((i + 1).choose 1 : ℕ) * y ^ i)) := by
    funext n
    rw [Nat.cast_choose_two, Nat.choose_one_right]
    push_cast; ring
  have hv : z y = y ^ 2 * (4 * (1 / (1 - y) ^ (2 + 1)) + 2 * (1 / (1 - y) ^ (1 + 1))) := by
    unfold z; field_simp; ring
  rw [hf, hv]; exact h

/-- **The second winding sees the letters with the fermion sign**: `z(−y²) = Σ_k (−1)^k 2(k² − 1) (y²)^k`, the paper's
`z₂(x) = z_B(x²) − z_F(x²)` (bosons at even `k`, fermions at odd `k`). -/
theorem letters_twisted_hasSum (y : ℝ) (hy : |y| < 1) :
    HasSum (fun n : ℕ => (-1 : ℝ) ^ n * (2 * (((n : ℝ) + 2) ^ 2 - 1) * (y ^ 2) ^ (n + 2))) (z (-(y ^ 2))) := by
  have h : |-(y ^ 2)| < 1 := by
    rw [abs_neg, abs_pow]; exact pow_lt_one₀ (abs_nonneg y) hy two_ne_zero
  convert letters_hasSum (-(y ^ 2)) h using 1
  funext n
  have e : (-(y ^ 2)) ^ (n + 2) = (-1) ^ n * (y ^ 2) ^ (n + 2) := by
    rw [neg_pow (y ^ 2) (n + 2), pow_add (-1 : ℝ) n 2]; norm_num
  rw [e]; ring

/-! ## The rung's phase: `κ₋ + iΩ₋ = sech(β/2) + i tanh(β/2)` -/

lemma yRung_pos {D : ℝ} (hD : 2 < D) : 0 < yRung D :=
  div_pos (by linarith [one_lt_sqrt hD]) (by linarith [one_lt_sqrt hD])

/-- The inverse temperature of rung `D`: `y_D = e^{−β_D/2}`. -/
noncomputable def betaRung (D : ℝ) : ℝ := -2 * Real.log (yRung D)

/-- **`κ₋ = sech(β_D/2)`**: the inner horizon's surface gravity is the hyperbolic secant of half the inverse temperature. -/
theorem sech_betaRung {D : ℝ} (hD : 2 < D) :
    (Real.cosh (betaRung D / 2))⁻¹ = RH.KerrComplexTime.km (D / 4) (Real.sqrt (D - 1) / 2) := by
  have hy := yRung_pos hD
  have h := yRung_add_inv hD
  rw [(RH.KerrComplexTime.foldKerr_kappa hD).1] at h ⊢
  rw [show betaRung D / 2 = -Real.log (yRung D) by unfold betaRung; ring, Real.cosh_neg, Real.cosh_log hy, h]
  have a3 : D - 2 ≠ 0 := by linarith
  have a4 : D ≠ 0 := by linarith
  field_simp

/-- **`Ω₋ = tanh(β_D/2)`**: the inner horizon's angular velocity is the hyperbolic tangent of half the inverse temperature.
With `sech_betaRung` and `foldKerr_phase` (`κ₋² + Ω₋² = 1`): the rung's phase angle is the Gudermannian of `β_D/2`. -/
theorem tanh_betaRung {D : ℝ} (hD : 2 < D) :
    Real.tanh (betaRung D / 2) = RH.KerrComplexTime.omm (D / 4) (Real.sqrt (D - 1) / 2) := by
  have hy := yRung_pos hD
  rw [show betaRung D / 2 = -Real.log (yRung D) by unfold betaRung; ring, Real.tanh_neg,
    Real.tanh_eq_sinh_div_cosh, Real.sinh_log hy, Real.cosh_log hy]
  unfold RH.KerrComplexTime.omm
  rw [(RH.KerrComplexTime.foldKerr_horizons hD).2]
  unfold yRung
  obtain ⟨t, ht, hdef⟩ : ∃ t : ℝ, 1 < t ∧ Real.sqrt (D - 1) = t := ⟨_, one_lt_sqrt hD, rfl⟩
  rw [hdef, inv_div]
  have a1 : t - 1 ≠ 0 := by linarith
  have a2 : t + 1 ≠ 0 := by linarith
  have a3 : (t - 1) / (t + 1) + (t + 1) / (t - 1) ≠ 0 := by
    have : 0 < (t - 1) / (t + 1) + (t + 1) / (t - 1) :=
      add_pos (div_pos (by linarith) (by linarith)) (div_pos (by linarith) (by linarith))
    exact this.ne'
  have a4 : (1 / 2 : ℝ) ^ 2 + (t / 2) ^ 2 ≠ 0 := by positivity
  have hA : (t - 1) / (t + 1) - (t + 1) / (t - 1) = -(4 * t) / ((t + 1) * (t - 1)) := by field_simp; ring
  have hB : (t - 1) / (t + 1) + (t + 1) / (t - 1) = (2 * t ^ 2 + 2) / ((t + 1) * (t - 1)) := by field_simp; ring
  have a5 : 2 * t ^ 2 + 2 ≠ 0 := by positivity
  have a6 : (1 : ℝ) + t ^ 2 ≠ 0 := by positivity
  rw [hA, hB]
  field_simp
  ring

/-! ## The mass of the Polyakov loop as a cap integral -/

lemma integral_one_sub_sq (t : ℝ) : ∫ s in (0 : ℝ)..t, (1 - s ^ 2) = t - t ^ 3 / 3 := by
  have hd : ∀ s ∈ Set.uIcc (0 : ℝ) t, HasDerivAt (fun s : ℝ => s - 1 / 3 * s ^ 3) (1 - s ^ 2) s := by
    intro s _
    have k : HasDerivAt (fun s : ℝ => s - 1 / 3 * s ^ 3) _ s :=
      (hasDerivAt_id' s).sub ((hasDerivAt_pow 3 s).const_mul (1 / 3))
    exact k.congr_deriv (by norm_num; ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous fun s : ℝ => 1 - s ^ 2).intervalIntegrable _ _)]
  ring

/-- **The mass of the Polyakov loop on rung `D` is a normalised cap integral**:
`1 − z(y_D) = ∫₀^{√(D−1)} (1 − s²) ds / ∫₀¹ (1 − s²) ds`. It is `1` at `√(D−1) = 1` (zero temperature); beyond `s = 1` the
integrand is negative and the mass falls to `0` at `√(D−1) = √3`. -/
theorem polyakovMass_cap {D : ℝ} (hD : 2 < D) :
    1 - z (yRung D) = (∫ s in (0 : ℝ)..Real.sqrt (D - 1), (1 - s ^ 2)) / ∫ s in (0 : ℝ)..1, (1 - s ^ 2) := by
  rw [polyakovMass_rung hD, integral_one_sub_sq, integral_one_sub_sq]
  have hs : Real.sqrt (D - 1) ^ 2 = D - 1 := Real.sq_sqrt (by linarith)
  have h3 : Real.sqrt (D - 1) ^ 3 = Real.sqrt (D - 1) * (D - 1) := by rw [pow_succ, hs]; ring
  rw [h3]; norm_num; ring

/-- **The mass of the Polyakov loop is a triple-angle cosine**: with `√(D − 1) = 2 cos φ`, `1 − z(y_D) = −cos 3φ`
(`z − 1` is the Chebyshev polynomial `T₃` of `√(D − 1)/2`). Zero temperature is `φ = π/3`, the Hagedorn point is `φ = π/6`. -/
theorem polyakovMass_cos {D : ℝ} (hD : 2 < D) (φ : ℝ) (h : Real.sqrt (D - 1) = 2 * Real.cos φ) :
    1 - z (yRung D) = -Real.cos (3 * φ) := by
  have hs : Real.sqrt (D - 1) ^ 2 = D - 1 := Real.sq_sqrt (by linarith)
  rw [polyakovMass_rung hD, Real.cos_three_mul, h]
  rw [h] at hs
  have hD' : D = (2 * Real.cos φ) ^ 2 + 1 := by linarith
  rw [hD']; ring

/-- Deconfined iff hotter than the photon rung. -/
theorem deconfined_iff {D : ℝ} (hD : 2 < D) : 1 < z (yRung D) ↔ 4 < D := by
  rw [← not_le, confined_iff hD, not_le]

/-- **The lattice rungs are all deconfined**, and there definiteness is decided: `D = 8k` definite, `D = 8n + 12` not
(the sealed `RH.KerrComplexTime.lattice_rungs`). -/
theorem lattice_rungs_deconfined :
    (∀ k : ℕ, 1 ≤ k → 1 < z (yRung (8 * k)) ∧ RH.FoldOrbits.RungDefinite (8 * k)) ∧
      (∀ n : ℕ, 1 < z (yRung (8 * n + 12)) ∧ ¬ RH.FoldOrbits.RungDefinite (8 * n + 12)) := by
  obtain ⟨h1, h2⟩ := RH.KerrComplexTime.lattice_rungs
  refine ⟨fun k hk => ⟨?_, h1 k hk⟩, fun n => ⟨?_, h2 n⟩⟩
  · have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
    exact (deconfined_iff (by linarith)).mpr (by linarith)
  · have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    exact (deconfined_iff (by linarith)).mpr (by linarith)

/-- The barrier (the small black hole, paper eq. 22): `u_s = √(m/2B)` is a critical point of `m u² − B u⁴`, and the
barrier's height is `m²/(4B)`. -/
theorem landau_barrier (m B : ℝ) (hm : 0 < m) (hB : 0 < B) :
    2 * m * Real.sqrt (m / (2 * B)) - 4 * B * Real.sqrt (m / (2 * B)) ^ 3 = 0 ∧
      m * Real.sqrt (m / (2 * B)) ^ 2 - B * Real.sqrt (m / (2 * B)) ^ 4 = m ^ 2 / (4 * B) := by
  have hs : Real.sqrt (m / (2 * B)) ^ 2 = m / (2 * B) := Real.sq_sqrt (by positivity)
  have h3 : Real.sqrt (m / (2 * B)) ^ 3 = Real.sqrt (m / (2 * B)) * (m / (2 * B)) := by rw [pow_succ, hs]; ring
  have h4 : Real.sqrt (m / (2 * B)) ^ 4 = (m / (2 * B)) ^ 2 := by
    rw [show Real.sqrt (m / (2 * B)) ^ 4 = (Real.sqrt (m / (2 * B)) ^ 2) ^ 2 by ring, hs]
  refine ⟨?_, ?_⟩
  · rw [h3]; field_simp; ring
  · rw [hs, h4]; field_simp; ring

/-- The three temperatures (paper eqs. 24–26): with `m₁² = (3/2) β₀ δ`, `δ = (T_H − T)/T_H`, the transition (`m₁² = B/4`)
is at `δ = B/(6β₀)` and the black holes are born (`m₁² = B/2`) at `δ = B/(3β₀)`; the latent heat is `(3/2)·(½)² = 3/8`. -/
theorem transition_windows (β₀ B δ : ℝ) (hβ : 0 < β₀) :
    (3 / 2 * β₀ * δ = B / 4 ↔ δ = B / (6 * β₀)) ∧ (3 / 2 * β₀ * δ = B / 2 ↔ δ = B / (3 * β₀)) ∧
      ((3 : ℝ) / 2 * (1 / 2) ^ 2 = 3 / 8) := by
  refine ⟨?_, ?_, by norm_num⟩
  · constructor
    · intro h; rw [eq_div_iff (by positivity)]; linarith
    · intro h; rw [eq_div_iff (by positivity)] at h; linarith
  · constructor
    · intro h; rw [eq_div_iff (by positivity)]; linarith
    · intro h; rw [eq_div_iff (by positivity)] at h; linarith

/-! ## The three-form on `S⁷` -/

/-- The single-letter partition function of the conformal three-form gauge field (four-form field strength) on `S⁷`,
from the character `x⁴(70 − 112x + 56x² − 16x³ + 2x⁴)/(1 − x)⁸`; the counterpart of the gluon function
`2x²(3 − x)/(1 − x)³` on `S³`. -/
noncomputable def z8 (x : ℝ) : ℝ := 2 * x ^ 4 * (35 - 21 * x + 7 * x ^ 2 - x ^ 3) / (1 - x) ^ 7

/-- In `t = (1 + x)/(1 − x)` the constant cancels and an odd polynomial is left, as on `S³`. -/
theorem z8_t (t : ℝ) (ht : 0 < t) :
    1 - z8 ((t - 1) / (t + 1)) = -t * (5 * t ^ 6 - 21 * t ^ 4 + 35 * t ^ 2 - 35) / 16 := by
  have a2 : t + 1 ≠ 0 := by linarith
  have e : 1 - (t - 1) / (t + 1) = 2 / (t + 1) := by field_simp; ring
  unfold z8; rw [e]; field_simp; ring

lemma integral_one_sub_sq_cube (t : ℝ) :
    ∫ s in (0 : ℝ)..t, (1 - s ^ 2) ^ 3 = t - t ^ 3 + 3 / 5 * t ^ 5 - 1 / 7 * t ^ 7 := by
  have hd : ∀ s ∈ Set.uIcc (0 : ℝ) t,
      HasDerivAt (fun s : ℝ => s - s ^ 3 + 3 / 5 * s ^ 5 - 1 / 7 * s ^ 7) ((1 - s ^ 2) ^ 3) s := by
    intro s _
    have k : HasDerivAt (fun s : ℝ => s - s ^ 3 + 3 / 5 * s ^ 5 - 1 / 7 * s ^ 7) _ s :=
      (((hasDerivAt_id' s).sub (hasDerivAt_pow 3 s)).add ((hasDerivAt_pow 5 s).const_mul (3 / 5))).sub
        ((hasDerivAt_pow 7 s).const_mul (1 / 7))
    exact k.congr_deriv (by norm_num; ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous fun s : ℝ => (1 - s ^ 2) ^ 3).intervalIntegrable _ _)]
  ring

/-- **The same cap integral with the exponent `3`**: `1 − z₈ = ∫₀ᵗ (1 − s²)³ ds / ∫₀¹ (1 − s²)³ ds`. The exponent is
`D/2 − 1` (`1` on `S³`, `3` on `S⁷`), the shift of the rung function `ζ(w)ζ(w − D/2 + 1)`. -/
theorem z8_cap (t : ℝ) (ht : 0 < t) :
    1 - z8 ((t - 1) / (t + 1)) = (∫ s in (0 : ℝ)..t, (1 - s ^ 2) ^ 3) / ∫ s in (0 : ℝ)..1, (1 - s ^ 2) ^ 3 := by
  rw [z8_t t ht, integral_one_sub_sq_cube, integral_one_sub_sq_cube]; norm_num; ring

/-- The three-form's mass on rung `D`. -/
theorem z8_rung {D : ℝ} (hD : 2 < D) :
    1 - z8 (yRung D) =
      -Real.sqrt (D - 1) * (5 * (D - 1) ^ 3 - 21 * (D - 1) ^ 2 + 35 * (D - 1) - 35) / 16 := by
  have ht : 0 < Real.sqrt (D - 1) := lt_trans one_pos (one_lt_sqrt hD)
  have hs : Real.sqrt (D - 1) ^ 2 = D - 1 := Real.sq_sqrt (by linarith)
  unfold yRung
  rw [z8_t _ ht, show Real.sqrt (D - 1) ^ 6 = (Real.sqrt (D - 1) ^ 2) ^ 3 by ring,
    show Real.sqrt (D - 1) ^ 4 = (Real.sqrt (D - 1) ^ 2) ^ 2 by ring, hs]

/-- **The three-form on `S⁷` does not have its Hagedorn point at rung 8**: there `1 − z₈ = −56√7`; it is deconfined at
rung 4 too (`−√3`), still confined at rung `7/2` and deconfined at rung `71/20`: its Hagedorn rung lies in
`(3.5, 3.55)`. -/
theorem z8_rung_values :
    1 - z8 (yRung 8) = -56 * Real.sqrt 7 ∧ 1 - z8 (yRung 4) = -Real.sqrt 3 ∧
      0 < 1 - z8 (yRung (7 / 2)) ∧ 1 - z8 (yRung (71 / 20)) < 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [z8_rung (by norm_num)]; norm_num; ring
  · rw [z8_rung (by norm_num)]; norm_num; ring
  · rw [z8_rung (by norm_num)]
    have h : 0 < Real.sqrt (7 / 2 - 1) := Real.sqrt_pos.mpr (by norm_num)
    have c : (5 * ((7 : ℝ) / 2 - 1) ^ 3 - 21 * ((7 : ℝ) / 2 - 1) ^ 2 + 35 * ((7 : ℝ) / 2 - 1) - 35) = -(5 / 8) := by
      norm_num
    rw [c]; nlinarith
  · rw [z8_rung (by norm_num)]
    have h : 0 < Real.sqrt (71 / 20 - 1) := Real.sqrt_pos.mpr (by norm_num)
    have c : (5 * ((71 : ℝ) / 20 - 1) ^ 3 - 21 * ((71 : ℝ) / 20 - 1) ^ 2 + 35 * ((71 : ℝ) / 20 - 1) - 35) = 967 / 1600 := by
      norm_num
    rw [c]; nlinarith

/-! ## The operator in the floor-versus-flips door -/

section
open Complex
open MeasureTheory RH.Thesis RH.Counting.Door2Verbatim RH.Counting.B

/-- The archimedean kernel of the Weil form is the one-loop eigenvalue at complex spin. -/
theorem thesis_archKernel_eq_oneLoop (τ : ℝ) :
    archKernel τ =
      (oneLoop (-3 / 4 + (τ : ℂ) / 2 * Complex.I)).re / 2 - Real.eulerMascheroniConstant - Real.log Real.pi := by
  unfold archKernel oneLoop
  rw [show (-3 / 4 + (τ : ℂ) / 2 * Complex.I + 1) = 1 / 4 + (τ : ℂ) / 2 * Complex.I by ring]
  simp [Complex.mul_re]

/-- The floor written with the one-loop dilatation eigenvalue: `(1/π) ∫₀^∞ ĝ(τ)² (½ Re oneLoop(−¾ + iτ/2) − γ − log π) dτ`. -/
noncomputable def oneLoopFloor (g : ℝ → ℝ) : ℝ :=
  (1 / Real.pi) * ∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ ^ 2 *
    ((oneLoop (-3 / 4 + (τ : ℂ) / 2 * Complex.I)).re / 2 - Real.eulerMascheroniConstant - Real.log Real.pi)

/-- The thermal floor of a window is its pairing with the one-loop operator's eigenvalue at spin `j = −¾ + iτ/2`. -/
theorem floorTerm_eq_oneLoopFloor (g : ℝ → ℝ) : floorTerm g = oneLoopFloor g := by
  have hθ : ∀ τ : ℝ, deriv theta τ =
      ((oneLoop (-3 / 4 + (τ : ℂ) / 2 * Complex.I)).re / 2 - Real.eulerMascheroniConstant - Real.log Real.pi) / 2 := by
    intro τ
    have h1 := archKernel_eq_two_thetaDeriv τ
    have h2 := thesis_archKernel_eq_oneLoop τ
    linarith
  have e : ∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ ^ 2 * deriv theta τ =
      (1 / 2) * ∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ ^ 2 *
        ((oneLoop (-3 / 4 + (τ : ℂ) / 2 * Complex.I)).re / 2 - Real.eulerMascheroniConstant - Real.log Real.pi) := by
    rw [← MeasureTheory.integral_const_mul]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun τ => ?_)
    beta_reduce
    rw [hθ τ]; ring
  unfold floorTerm oneLoopFloor
  rw [e]; ring

/-- **RH with the operator in it**: RH iff on every window with zero pole moment the prime flips are at most the
window's pairing with the one-loop dilatation eigenvalue at complex spin. -/
theorem rh_iff_flips_le_oneLoopFloor :
    _root_.RiemannHypothesis ↔
      ∀ x : ℝ, 1 < x → ∀ g : ℝ → ℝ, IsWindow x g → poleMoment g = 0 → flipTerm x g ≤ oneLoopFloor g := by
  rw [rh_iff_floor_ge_flips]
  simp only [floorTerm_eq_oneLoopFloor]

end

/-! ## The primes as a trace -/

section
open Complex
open MeasureTheory RH.Thesis RH.Counting.Door2Verbatim RH.Counting.B

/-- The truncated energy trace of the prime letters at inverse temperature `½ + iτ`:
`Σ_{n ≤ x} Λ(n) n^{−(½ + iτ)}` (letters = primes with energy `log p`; `n = p^m` is the letter `p` wound `m` times). -/
noncomputable def primeTrace (x τ : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (ArithmeticFunction.vonMangoldt n : ℂ) * (n : ℂ) ^ (-((1 / 2 : ℂ) + τ * Complex.I))

/-- The Boltzmann weight of the state `n` at inverse temperature `½ + iτ`: real part `cos(τ log n)/√n`. -/
lemma prime_weight (n : ℕ) (hn : 1 ≤ n) (τ : ℝ) :
    ((n : ℂ) ^ (-((1 / 2 : ℂ) + τ * Complex.I))).re = Real.cos (τ * Real.log n) / Real.sqrt n := by
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (Nat.one_le_iff_ne_zero.mp hn)
  have hpos : (0 : ℝ) < n := by exact_mod_cast hn
  rw [Complex.cpow_def_of_ne_zero hn0, ← Complex.natCast_log, Complex.exp_re]
  have hre : ∀ L : ℝ, ((L : ℂ) * (-((1 / 2 : ℂ) + τ * Complex.I))).re = -(L / 2) := by
    intro L; simp [Complex.mul_re]; try ring
  have him : ∀ L : ℝ, ((L : ℂ) * (-((1 / 2 : ℂ) + τ * Complex.I))).im = -(τ * L) := by
    intro L; simp [Complex.mul_im]; try ring
  rw [hre, him, Real.cos_neg, Real.exp_neg]
  have h2 : Real.exp (Real.log n / 2) = Real.sqrt n := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hpos]; ring_nf
  rw [h2]; ring

/-- **The prime flip kernel is the real part of the prime trace**: `P_x(τ) = Re Σ_{n ≤ x} Λ(n) n^{−(½ + iτ)}`. -/
theorem primeSym_eq_re (x τ : ℝ) : primeSym x τ = (primeTrace x τ).re := by
  unfold primeSym primeTrace
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun n hn => ?_
  have h1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
  rw [Complex.re_ofReal_mul, prime_weight n h1 τ]; ring

open Classical in
/-- Only wound prime letters contribute: the trace runs over the prime powers `n = p^m ≤ x`. -/
theorem primeTrace_primePowers (x τ : ℝ) :
    primeTrace x τ = ∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter IsPrimePow,
      (ArithmeticFunction.vonMangoldt n : ℂ) * (n : ℂ) ^ (-((1 / 2 : ℂ) + τ * Complex.I)) := by
  unfold primeTrace
  symm
  apply Finset.sum_filter_of_ne
  intro n _ h
  by_contra hc
  apply h
  rw [ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hc]; simp

/-- The letter `p` wound `m` times carries the energy `log p` (not `m log p`): `Λ(p^m) = log p`. -/
theorem vonMangoldt_prime_pow (p m : ℕ) (hp : p.Prime) (hm : m ≠ 0) :
    ArithmeticFunction.vonMangoldt (p ^ m) = Real.log p := by
  rw [ArithmeticFunction.vonMangoldt_apply_pow hm, ArithmeticFunction.vonMangoldt_apply_prime hp]

/-- The prime flips of a window: its pairing with the real part of the prime trace. -/
noncomputable def primeFlips (x : ℝ) (g : ℝ → ℝ) : ℝ :=
  (2 / Real.pi) * ∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ ^ 2 * (primeTrace x τ).re

theorem flipTerm_eq_primeFlips (x : ℝ) (g : ℝ → ℝ) : flipTerm x g = primeFlips x g := by
  unfold flipTerm primeFlips
  simp only [primeSym_eq_re]

/-- **RH with a trace on one side and the operator on the other**: RH iff on every window with zero pole moment the
pairing with the prime trace (the energy of the prime letters at inverse temperature `½ + iτ`, cut at the level) is at
most the pairing with the one-loop dilatation eigenvalue at spin `−¾ + iτ/2`. -/
theorem rh_iff_primeTrace_le_oneLoop :
    _root_.RiemannHypothesis ↔
      ∀ x : ℝ, 1 < x → ∀ g : ℝ → ℝ, IsWindow x g → poleMoment g = 0 → primeFlips x g ≤ oneLoopFloor g := by
  rw [rh_iff_flips_le_oneLoopFloor]
  simp only [flipTerm_eq_primeFlips]

end

/-- **`ζ` is the confined partition function with one mode per prime**: `ζ(s) = ∏_p (1 − p^{−s})⁻¹`, the form
`∏ₙ (1 − zₙ)⁻¹` of the paper's confined phase with `z_p = p^{−s}` (Mathlib's Euler product). -/
theorem zeta_confined (s : ℂ) (hs : 1 < s.re) :
    riemannZeta s = ∏' p : Nat.Primes, (1 - (p : ℂ) ^ (-s))⁻¹ :=
  (riemannZeta_eulerProduct_tprod hs).symm

/-- **The energy of the prime letters is the von Mangoldt series**: `Σ Λ(n) n^{−s} = −ζ′(s)/ζ(s)`, the derivative in
the inverse temperature of `log` of the confined partition function (Mathlib). -/
theorem primeEnergy (s : ℂ) (hs : 1 < s.re) :
    LSeries (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) s = -deriv riemannZeta s / riemannZeta s :=
  ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs

/-- **On rung `D` the prime letters come in two copies**, the second shifted by `D/2 − 1`:
`−(rungM D)′/rungM D (w) = Σ Λ(n) n^{−w} + Σ Λ(n) n^{−(w − D/2 + 1)}`. -/
theorem rung_logDeriv {D : ℝ} {w : ℂ} (h1 : 1 < w.re) (h2 : 1 < (w - (D : ℂ) / 2 + 1).re) :
    -(deriv (RH.FoldOrbits.rungM D) w / RH.FoldOrbits.rungM D w) =
      LSeries (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) w +
        LSeries (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) (w - (D : ℂ) / 2 + 1) := by
  have hz1 : riemannZeta w ≠ 0 := riemannZeta_ne_zero_of_one_le_re h1.le
  have hz2 : riemannZeta (w - (D : ℂ) / 2 + 1) ≠ 0 := riemannZeta_ne_zero_of_one_le_re h2.le
  have hw1 : w ≠ 1 := by intro h; rw [h] at h1; simp at h1
  have hw2 : w - (D : ℂ) / 2 + 1 ≠ 1 := by intro h; rw [h] at h2; simp at h2
  have d1 : HasDerivAt riemannZeta (deriv riemannZeta w) w := (differentiableAt_riemannZeta hw1).hasDerivAt
  have hin : HasDerivAt (fun w : ℂ => w - (D : ℂ) / 2 + 1) 1 w := by
    simpa using ((hasDerivAt_id w).sub_const ((D : ℂ) / 2)).add_const 1
  have d2 : HasDerivAt (fun w : ℂ => riemannZeta (w - (D : ℂ) / 2 + 1))
      (deriv riemannZeta (w - (D : ℂ) / 2 + 1)) w :=
    (((differentiableAt_riemannZeta hw2).hasDerivAt).comp w hin).congr_deriv (mul_one _)
  have d : HasDerivAt (RH.FoldOrbits.rungM D)
      (deriv riemannZeta w * riemannZeta (w - (D : ℂ) / 2 + 1) +
        riemannZeta w * deriv riemannZeta (w - (D : ℂ) / 2 + 1)) w := d1.mul d2
  rw [d.deriv, ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div h1,
    ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div h2]
  unfold RH.FoldOrbits.rungM
  generalize riemannZeta (w - (D : ℂ) / 2 + 1) = Z2 at hz2 ⊢
  generalize deriv riemannZeta (w - (D : ℂ) / 2 + 1) = dZ2
  generalize riemannZeta w = Z1 at hz1 ⊢
  generalize deriv riemannZeta w = dZ1
  field_simp; ring

/-- On the line `Re w = ½` the first copy of the prime letters has the weight `n^{−1/2}`. -/
theorem prime_weight_norm (n : ℕ) (hn : 0 < n) (w : ℂ) (hw : w.re = 1 / 2) :
    ‖(n : ℂ) ^ (-w)‖ = (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
  rw [Complex.norm_natCast_cpow_of_pos hn]; simp [hw]

/-- **On the line `Re w = (D − 1)/2` the shifted copy has the weight `n^{−1/2}`**: the rung's second line
(`spinAxis D`, the outer horizon `r₊`) is where the second copy of the primes is at its critical weight, as the first is
on `Re w = ½` (the inner horizon `r₋`). -/
theorem shifted_prime_weight_norm (D : ℝ) (n : ℕ) (hn : 0 < n) (w : ℂ) (hw : w.re = RH.FoldOrbits.spinAxis D) :
    ‖(n : ℂ) ^ (-(w - (D : ℂ) / 2 + 1))‖ = (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
  rw [Complex.norm_natCast_cpow_of_pos hn]
  congr 1
  have : ((D : ℂ) / 2).re = D / 2 := by simp
  simp only [Complex.neg_re, Complex.add_re, Complex.sub_re, Complex.one_re, this, hw, RH.FoldOrbits.spinAxis]
  ring

/-! ## `S⁷` is two copies of `S³` glued -/

/-- **The harmonics of `S⁷` are pairs of harmonics of `S³` with a radial tower of step two**:
`(1 + x)/(1 − x)⁷ = ((1 + x)/(1 − x)³)² · 1/(1 − x²)` (generating functions of `dim H_k(ℝ⁸)` and `dim H_k(ℝ⁴)`; `ℝ⁸ = ℝ⁴ ⊕ ℝ⁴`,
`S⁷` the join of two `S³`). -/
theorem harmonics_join (x : ℝ) (h1 : x ≠ 1) (h2 : x ≠ -1) :
    (1 + x) / (1 - x) ^ 7 = ((1 + x) / (1 - x) ^ 3) ^ 2 * (1 / (1 - x ^ 2)) := by
  have a1 : (1 - x) ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
  have a2 : (1 + x) ≠ 0 := by intro h; apply h2; linarith
  have a3 : (1 - x ^ 2) ≠ 0 := by
    rw [show (1 - x ^ 2) = (1 - x) * (1 + x) by ring]; exact mul_ne_zero a1 a2
  field_simp
  ring

/-- **The conformal scalar on `S⁷` is the square of the conformal scalar on `S³`, times the glue `x/(1 − x²)`**:
`x³(1 + x)/(1 − x)⁷ = (x(1 + x)/(1 − x)³)² · x/(1 − x²)`. -/
theorem scalar_join (x : ℝ) (h1 : x ≠ 1) (h2 : x ≠ -1) :
    x ^ 3 * (1 + x) / (1 - x) ^ 7 = (x * (1 + x) / (1 - x) ^ 3) ^ 2 * (x / (1 - x ^ 2)) := by
  have a1 : (1 - x) ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
  have a2 : (1 + x) ≠ 0 := by intro h; apply h2; linarith
  have a3 : (1 - x ^ 2) ≠ 0 := by
    rw [show (1 - x ^ 2) = (1 - x) * (1 + x) by ring]; exact mul_ne_zero a1 a2
  field_simp
  ring

/-- **Gluing two rungs**: the horizon ratio of rung `D₁ + D₂` is the sum of the two ratios plus one (the dimension of
the join of `S^{D₁−1}` and `S^{D₂−1}`), and its second line is the sum of the two second lines plus one half. For
`D₁ = D₂ = 4`: ratio `7 = 3 + 3 + 1`, line `7/2 = 3/2 + 3/2 + 1/2`, shift `3 = 1 + 1 + 1`. -/
theorem rung_join {D₁ D₂ : ℝ} (h1 : 2 < D₁) (h2 : 2 < D₂) :
    RH.KerrComplexTime.km ((D₁ + D₂) / 4) (Real.sqrt (D₁ + D₂ - 1) / 2) /
        RH.KerrComplexTime.kp ((D₁ + D₂) / 4) (Real.sqrt (D₁ + D₂ - 1) / 2) =
      RH.KerrComplexTime.km (D₁ / 4) (Real.sqrt (D₁ - 1) / 2) / RH.KerrComplexTime.kp (D₁ / 4) (Real.sqrt (D₁ - 1) / 2) +
        RH.KerrComplexTime.km (D₂ / 4) (Real.sqrt (D₂ - 1) / 2) / RH.KerrComplexTime.kp (D₂ / 4) (Real.sqrt (D₂ - 1) / 2) + 1 ∧
      RH.FoldOrbits.spinAxis (D₁ + D₂) = RH.FoldOrbits.spinAxis D₁ + RH.FoldOrbits.spinAxis D₂ + 1 / 2 ∧
      (D₁ + D₂) / 2 - 1 = (D₁ / 2 - 1) + (D₂ / 2 - 1) + 1 := by
  refine ⟨?_, ?_, by ring⟩
  · rw [RH.KerrComplexTime.foldKerr_ratio (D := D₁ + D₂) (by linarith), RH.KerrComplexTime.foldKerr_ratio h1,
      RH.KerrComplexTime.foldKerr_ratio h2]; ring
  · unfold RH.FoldOrbits.spinAxis; ring

/-- The cap integrand of `S⁷` is two copies of the cap integrand of `S³` and one glue factor. -/
theorem cap_join (s : ℝ) : (1 - s ^ 2) ^ 3 = (1 - s ^ 2) * (1 - s ^ 2) * (1 - s ^ 2) := by ring

/-! ## Gluing: the twist is the exchange of the horizons, and the rung is a count -/

/-- **The twist is the dual rung**: the fermion sign `y ↦ −y` sends rung `D` to rung `D′ = D/(D − 1)`, and
`1/D + 1/D′ = 1`. In `t = √(D − 1) = √(r₊/r₋)` it is `t ↦ 1/t`: the exchange of the two horizons. -/
theorem twist_dual_rung {D : ℝ} (hD : 1 < D) :
    -yRung D = yRung (D / (D - 1)) ∧ 1 / D + 1 / (D / (D - 1)) = 1 ∧
      Real.sqrt (D / (D - 1) - 1) = (Real.sqrt (D - 1))⁻¹ := by
  have a1 : D - 1 ≠ 0 := by linarith
  have a2 : D ≠ 0 := by linarith
  have e : D / (D - 1) - 1 = (D - 1)⁻¹ := by field_simp; ring
  have ht : 0 < Real.sqrt (D - 1) := Real.sqrt_pos.mpr (by linarith)
  refine ⟨?_, ?_, ?_⟩
  · unfold yRung
    rw [e, Real.sqrt_inv]
    have b1 : Real.sqrt (D - 1) + 1 ≠ 0 := by linarith
    have b2 : (Real.sqrt (D - 1))⁻¹ + 1 ≠ 0 := by positivity
    have b3 : Real.sqrt (D - 1) ≠ 0 := ht.ne'
    field_simp
    ring
  · field_simp; ring
  · rw [e, Real.sqrt_inv]

/-- The mass of the Polyakov loop in the twisted sector (what a mode with the fermion sign sees) on rung `D`:
`1 − z(−y_D) = (3D − 4)/(2(D − 1)√(D − 1))`; it is the untwisted mass `t(3 − t²)/2` at `t ↦ 1/t`. -/
theorem polyakovMass_twisted {D : ℝ} (hD : 1 < D) :
    1 - z (-yRung D) = (3 * D - 4) / (2 * (D - 1) * Real.sqrt (D - 1)) := by
  obtain ⟨t, ht, hs, hdef⟩ : ∃ t : ℝ, 0 < t ∧ t ^ 2 = D - 1 ∧ Real.sqrt (D - 1) = t :=
    ⟨_, Real.sqrt_pos.mpr (by linarith), Real.sq_sqrt (by linarith), rfl⟩
  unfold z yRung; rw [hdef]
  have hD' : D = t ^ 2 + 1 := by linarith
  rw [hD']
  have a2 : t + 1 ≠ 0 := by linarith
  have a3 : t ≠ 0 := ht.ne'
  have e : 1 - -((t - 1) / (t + 1)) = 2 * t / (t + 1) := by field_simp; ring
  have e3 : 3 - -((t - 1) / (t + 1)) = (4 * t + 2) / (t + 1) := by field_simp; ring
  rw [e, e3]; field_simp; ring

/-- **The rung is a count**: `(D − 2)/4 = y_D/(1 − y_D)² = Σ_k k y_D^k`. The half horizon gap `(r₊ − r₋)/2` of the rung
is the thermal count of a tower with `k` states at level `k`. -/
theorem rung_count {D : ℝ} (hD : 2 < D) :
    yRung D / (1 - yRung D) ^ 2 = (D - 2) / 4 ∧
      HasSum (fun k : ℕ => (k : ℝ) * yRung D ^ k) ((D - 2) / 4) := by
  obtain ⟨t, ht, hs, hdef⟩ : ∃ t : ℝ, 1 < t ∧ t ^ 2 = D - 1 ∧ Real.sqrt (D - 1) = t :=
    ⟨_, one_lt_sqrt hD, Real.sq_sqrt (by linarith), rfl⟩
  have a2 : t + 1 ≠ 0 := by linarith
  have h1 : yRung D / (1 - yRung D) ^ 2 = (D - 2) / 4 := by
    unfold yRung; rw [hdef]
    have e : 1 - (t - 1) / (t + 1) = 2 / (t + 1) := by field_simp; ring
    rw [e, show D = t ^ 2 + 1 by linarith]; field_simp; ring
  refine ⟨h1, ?_⟩
  have hy : ‖yRung D‖ < 1 := by
    rw [Real.norm_eq_abs, abs_lt]
    have hpos := yRung_pos hD
    refine ⟨by linarith, ?_⟩
    unfold yRung; rw [hdef, div_lt_one (by linarith)]; linarith
  rw [← h1]
  exact hasSum_coe_mul_geometric_of_norm_lt_one hy

/-- **The Hagedorn point as a count**: for `0 < y < 1`, `z(y) = 1` iff `y/(1 − y)² = ½`, i.e. `Σ_k k y^k = ½`
(on the rung: `(D − 2)/4 = ½`). -/
theorem hagedorn_iff_count (y : ℝ) (h0 : 0 < y) (h1 : y < 1) : z y = 1 ↔ y / (1 - y) ^ 2 = 1 / 2 := by
  have a1 : (1 - y) ≠ 0 := by linarith
  unfold z
  rw [div_eq_one_iff_eq (pow_ne_zero 3 a1), div_eq_iff (pow_ne_zero 2 a1)]
  constructor
  · intro h
    have hf : (y + 1) * (y ^ 2 - 4 * y + 1) = 0 := by linear_combination (-1 : ℝ) * h
    rcases mul_eq_zero.mp hf with h2 | h2
    · linarith
    · linear_combination (-1 / 2 : ℝ) * h2
  · intro h
    have h2 : y ^ 2 - 4 * y + 1 = 0 := by linear_combination (-2 : ℝ) * h
    linear_combination (-(y + 1)) * h2

/-- The conformal scalar on `S³` and on `S⁷` at rung `D`: `√(D − 1)·((D − 2)/4)^p`, `p = 1` and `p = 3`. So the glue
between two copies is `((D − 2)/4)/√(D − 1)`: the half horizon gap over the root of the horizon ratio. -/
theorem scalar_rung {D : ℝ} (hD : 2 < D) :
    yRung D * (1 + yRung D) / (1 - yRung D) ^ 3 = Real.sqrt (D - 1) * ((D - 2) / 4) ∧
      yRung D ^ 3 * (1 + yRung D) / (1 - yRung D) ^ 7 = Real.sqrt (D - 1) * ((D - 2) / 4) ^ 3 := by
  obtain ⟨t, ht, hs, hdef⟩ : ∃ t : ℝ, 1 < t ∧ t ^ 2 = D - 1 ∧ Real.sqrt (D - 1) = t :=
    ⟨_, one_lt_sqrt hD, Real.sq_sqrt (by linarith), rfl⟩
  have a2 : t + 1 ≠ 0 := by linarith
  have e : 1 - (t - 1) / (t + 1) = 2 / (t + 1) := by field_simp; ring
  have e' : 1 + (t - 1) / (t + 1) = 2 * t / (t + 1) := by field_simp; ring
  unfold yRung; rw [hdef, e, e', show D = t ^ 2 + 1 by linarith]
  constructor <;> (field_simp; ring)

/-- The single middle-degree field on `S⁷` in the count `u = (D − 2)/4`: `1 − z₈ = −√(D − 1)(20u³ − 6u² + 2u − 1)`, against
`1 − z = −√(D − 1)(2u − 1)` on `S³`: the coefficients `1, 2, 6, 20` are the central binomials, the Taylor coefficients of
`(1 + 4u)^{−1/2} = 1/√(D − 1)`. -/
theorem middle_form_count {D : ℝ} (hD : 2 < D) :
    1 - z (yRung D) = -Real.sqrt (D - 1) * (2 * ((D - 2) / 4) - 1) ∧
      1 - z8 (yRung D) =
        -Real.sqrt (D - 1) * (20 * ((D - 2) / 4) ^ 3 - 6 * ((D - 2) / 4) ^ 2 + 2 * ((D - 2) / 4) - 1) := by
  refine ⟨?_, ?_⟩
  · rw [polyakovMass_rung hD]; ring
  · rw [z8_rung hD]; ring

/-- Two copies of the `S³` letters glued by the scalar's rule (`scalar_join`): a pair of letters of energies `E₁, E₂`
gives letters of energies `E₁ + E₂ + 1 + 2j`, `j ≥ 0`; in `y = e^{−β/2}` the glue is `y²/(1 − y⁴)`. -/
noncomputable def glued (y : ℝ) : ℝ := z y ^ 2 * (y ^ 2 / (1 - y ^ 4))

/-- The glued function on rung `D`: the glue is `u²/(√(D − 1)·2M)`, `u = (D − 2)/4`, `M = D/4`. -/
theorem glued_rung {D : ℝ} (hD : 2 < D) :
    glued (yRung D) =
      (1 + Real.sqrt (D - 1) * (D - 4) / 2) ^ 2 * (((D - 2) / 4) ^ 2 / (Real.sqrt (D - 1) * (D / 2))) := by
  have hz : z (yRung D) = 1 + Real.sqrt (D - 1) * (D - 4) / 2 := by
    have := polyakovMass_rung hD; linarith
  unfold glued; rw [hz]; congr 1
  obtain ⟨t, ht, hs, hdef⟩ : ∃ t : ℝ, 1 < t ∧ t ^ 2 = D - 1 ∧ Real.sqrt (D - 1) = t :=
    ⟨_, one_lt_sqrt hD, Real.sq_sqrt (by linarith), rfl⟩
  have a2 : t + 1 ≠ 0 := by linarith
  have a3 : t ≠ 0 := by linarith
  have a4 : t ^ 2 + 1 ≠ 0 := by positivity
  unfold yRung; rw [hdef, show D = t ^ 2 + 1 by linarith]
  have e : 1 - ((t - 1) / (t + 1)) ^ 4 = 8 * t * (t ^ 2 + 1) / (t + 1) ^ 4 := by field_simp; ring
  rw [e]; field_simp; ring

/-- **The scalar's gluing rule does not put the Hagedorn point of two glued `S³` theories at rung 8**: the glued
function is below `1` at rung 4 and above `1` at rung 8. -/
theorem glued_rung_values : glued (yRung 4) < 1 ∧ 1 < glued (yRung 8) := by
  refine ⟨?_, ?_⟩
  · rw [glued_rung (by norm_num)]
    have h3 : (1 : ℝ) < Real.sqrt (4 - 1) := one_lt_sqrt (by norm_num)
    generalize Real.sqrt (4 - 1) = r at h3 ⊢
    have e : (1 + r * ((4 : ℝ) - 4) / 2) ^ 2 * ((((4 : ℝ) - 2) / 4) ^ 2 / (r * (4 / 2))) = 1 / (8 * r) := by
      field_simp; ring
    rw [e, div_lt_one (by positivity)]; linarith
  · rw [glued_rung (by norm_num)]
    have h7 : (1 : ℝ) < Real.sqrt (8 - 1) := one_lt_sqrt (by norm_num)
    generalize Real.sqrt (8 - 1) = r at h7 ⊢
    have e : (1 + r * ((8 : ℝ) - 4) / 2) ^ 2 * ((((8 : ℝ) - 2) / 4) ^ 2 / (r * (8 / 2))) =
        9 * (1 + 2 * r) ^ 2 / (16 * r) := by
      field_simp; ring
    rw [e, lt_div_iff₀ (by positivity)]; nlinarith

/-! ## Lattice letters: `S³` carries `D₄` (the Hurwitz units), `S⁷` carries `E₈` -/

/-- **Rung 4 is the spectral zeta of the lattice letters of `ℤ⁴`**, up to the factor at 2:
`Σ_{v ≠ 0} |v|^{−2s} = 8(1 − 4^{1−s}) · rungM 4 s` (the sealed `ZZ4_eq_zeta`). -/
theorem rung_four_is_Z4 {s : ℂ} (hs : 2 < s.re) :
    RH.DLadder.Four.ZZ4 s = 8 * (1 - (4 : ℂ) ^ (1 - s)) * RH.FoldOrbits.rungM 4 s := by
  rw [RH.DLadder.Four.ZZ4_eq_zeta hs]
  unfold RH.FoldOrbits.rungM
  rw [show s - ((4 : ℝ) : ℂ) / 2 + 1 = s - 1 by push_cast; ring]
  ring

/-- **Rung 8 is the spectral zeta of the lattice letters of `E₈`**: `Σ_{v ≠ 0} (vᵀE₈v)^{−s} = 240 · 2^{−s} · rungM 8 s`
(the sealed `ZE8_eq_zeta`): no factor at 2. -/
theorem rung_eight_is_E8 {s : ℂ} (hs : 4 < s.re) :
    RH.E8Absorption.ZE8 s = 240 * (2 : ℂ) ^ (-s) * RH.FoldOrbits.rungM 8 s := by
  rw [RH.DLadder.ZE8_eq_zeta hs]
  unfold RH.FoldOrbits.rungM
  rw [show s - ((8 : ℝ) : ℂ) / 2 + 1 = s - 3 by push_cast; ring]

/-- The first shells: `24` Hurwitz units on `S³`, `240` roots of `E₈` on `S⁷`. -/
theorem first_shells : (RH.DLadder.Four.S 1).card = 24 ∧ RH.DLadder.rE8 1 = 240 := by
  refine ⟨?_, ?_⟩
  · rw [RH.DLadder.Four.card_S_eq 1 one_pos]; decide
  · rw [RH.DLadder.rE8_eq 1 le_rfl]; simp

/-- **On `E₈` the prime letters come in two copies, the second shifted by 3**:
`−(rungM 8)′/rungM 8 (w) = Σ Λ(n) n^{−w} + Σ Λ(n) n^{−(w − 3)}` for `Re w > 4`. -/
theorem e8_two_copies {w : ℂ} (hw : 4 < w.re) :
    -(deriv (RH.FoldOrbits.rungM 8) w / RH.FoldOrbits.rungM 8 w) =
      LSeries (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) w +
        LSeries (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) (w - 3) := by
  have h2 : 1 < (w - ((8 : ℝ) : ℂ) / 2 + 1).re := by
    rw [show w - ((8 : ℝ) : ℂ) / 2 + 1 = w - 3 by push_cast; ring]; simp; linarith
  have := rung_logDeriv (D := 8) (w := w) (by linarith) h2
  rw [show w - ((8 : ℝ) : ℂ) / 2 + 1 = w - 3 by push_cast; ring] at this
  exact this

/-- **The offset between the two copies of a zero is four times the rung's count**: the sealed `copy2 D ρ − copy1 ρ = D − 2`
equals `4·y_D/(1 − y_D)² = 4 Σ_k k y_D^k`. -/
theorem copies_offset_is_count {D : ℝ} (hD : 2 < D) (ρ : ℂ) :
    RH.DLadderMap.copy2 D ρ - RH.DLadderMap.copy1 ρ = ((4 * (yRung D / (1 - yRung D) ^ 2) : ℝ) : ℂ) := by
  rw [(rung_count hD).1]
  unfold RH.DLadderMap.copy2 RH.DLadderMap.copy1
  push_cast; ring

/-- The shell count of `D₄` with the zero vector: `r₀(0) = 1`, `r₀(j) = 24·Fo(j)` (Hurwitz quaternions of norm `j`). -/
def r0 (j : ℕ) : ℕ := if j = 0 then 1 else 24 * RH.DLadder.Four.Fo j

/-- The right-hand side of the gluing: pairs from `D₄ × D₄` plus the three glue classes (`8σ(a)` vectors of odd norm `a` in
each coset of `D₄` in its dual). -/
def glueCount (n : ℕ) : ℕ :=
  ∑ j ∈ Finset.range (n + 1), r0 j * r0 (n - j) +
    192 * ∑ a ∈ (Finset.range (2 * n + 1)).filter Odd, ArithmeticFunction.sigma 1 a * ArithmeticFunction.sigma 1 (2 * n - a)

/-- **`E₈` is two copies of `D₄` glued, shell by shell** (first shells): `240 σ₃(n)` vectors of `E₈` on the `n`-th shell of
`S⁷` are the pairs of `D₄` vectors with norms adding to `n`, plus `3 · 8 · 8` times the pairs of odd norms adding to `2n` from
the three glue classes. `n = 1`: `240 = 24 + 24 + 192`. -/
theorem e8_glue_counts_one : 240 * ArithmeticFunction.sigma 3 1 = glueCount 1 := by decide

theorem e8_glue_counts_two : 240 * ArithmeticFunction.sigma 3 2 = glueCount 2 := by decide

theorem e8_glue_counts_three : 240 * ArithmeticFunction.sigma 3 3 = glueCount 3 := by decide

theorem e8_glue_counts_four : 240 * ArithmeticFunction.sigma 3 4 = glueCount 4 := by decide

theorem e8_glue_counts_five : 240 * ArithmeticFunction.sigma 3 5 = glueCount 5 := by decide

theorem e8_glue_counts_six : 240 * ArithmeticFunction.sigma 3 6 = glueCount 6 := by decide

/-- Jacobi's count of the vectors of `ℤ⁴` of norm `n` (the sealed `jacobi_four_squares`). -/
def jac (n : ℕ) : ℕ := 8 * ∑ d ∈ n.divisors.filter (fun d => ¬ 4 ∣ d), d

/-- **The twist on the lattice: `ℤ⁴` splits by the parity of the norm into `D₄` and its vector coset** (first shells): the
vectors of even norm `2m` are the `24·Fo(m)` vectors of `D₄` (the Hurwitz quaternions of norm `m`), and the vectors of odd
norm `a` are the `8σ(a)` vectors of the coset, the count that enters the glue. The sign `(−1)^{norm}` is the lattice's
fermion sign: `D₄ = ½(untwisted + twisted)`, coset `= ½(untwisted − twisted)`. -/
theorem z4_parity_split :
    ∀ m ∈ Finset.Icc 1 6, jac (2 * m) = 24 * RH.DLadder.Four.Fo m ∧
      jac (2 * m - 1) = 8 * ArithmeticFunction.sigma 1 (2 * m - 1) := by decide

/-- **The zeros of the factor at 2 lie on the Hagedorn line**: `4^{1−w} = 1` forces `Re w = 1`, the corner line of the
photon rung (`D/4` at `D = 4`), the line of the pole. The twist of `ℤ⁴` puts its zeros exactly there; `E₈` has none. -/
theorem twist_zeros_on_hagedorn_line (w : ℂ) (h : (4 : ℂ) ^ (1 - w) = 1) : w.re = 1 := by
  have hn := congrArg norm h
  rw [show (4 : ℂ) = ((4 : ℕ) : ℂ) by norm_num, Complex.norm_natCast_cpow_of_pos (by norm_num), norm_one] at hn
  push_cast at hn
  have h0 : (1 - w).re = 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := Real.rpow_lt_one_of_one_lt_of_neg (x := (4 : ℝ)) (by norm_num) hlt
      linarith
    · have := Real.one_lt_rpow (x := (4 : ℝ)) (by norm_num) hgt
      linarith
  simp at h0
  linarith

/-! ## `E₈` is two copies of `D₄` glued: all shells at once -/

section
open Real HurwitzZeta RH.E8Absorption

/-- The Gaussian weight of a vector of `ℤ⁴`. -/
noncomputable def w4 (t : ℝ) (n : Fin 4 → ℤ) : ℝ := rexp (-π * (∑ i, ((n i : ℤ) : ℝ) ^ 2) * t)

/-- The Gaussian weight of a vector of `(ℤ + ½)⁴`. -/
noncomputable def w4h (t : ℝ) (n : Fin 4 → ℤ) : ℝ := rexp (-π * (∑ i, (((n i : ℤ) : ℝ) + 1 / 2) ^ 2) * t)

lemma w4_prod (t : ℝ) (n : Fin 4 → ℤ) : w4 t n = ∏ i, rexp (-π * ((n i : ℤ) : ℝ) ^ 2 * t) := by
  unfold w4; rw [← Real.exp_sum]; congr 1; rw [Finset.mul_sum, Finset.sum_mul]

lemma w4h_prod (t : ℝ) (n : Fin 4 → ℤ) : w4h t n = ∏ i, rexp (-π * (((n i : ℤ) : ℝ) + 1 / 2) ^ 2 * t) := by
  unfold w4h; rw [← Real.exp_sum]; congr 1; rw [Finset.mul_sum, Finset.sum_mul]

/-- The theta function of `D₄`: `½(θ₃⁴ + θ₄⁴)`, untwisted plus twisted. -/
noncomputable def thD4 (t : ℝ) : ℝ := (1 / 2) * (evenKernel 0 t ^ 4 + cosKernel half t ^ 4)

/-- The theta function of the vector coset of `D₄`: `½(θ₃⁴ − θ₄⁴)`, untwisted minus twisted. -/
noncomputable def thV (t : ℝ) : ℝ := (1 / 2) * (evenKernel 0 t ^ 4 - cosKernel half t ^ 4)

/-- The theta function of each spinor coset of `D₄`: `½ θ₂⁴`. -/
noncomputable def thS (t : ℝ) : ℝ := (1 / 2) * evenKernel half t ^ 4

/-- `D₄` (the vectors of `ℤ⁴` with even coordinate sum) has theta function `½(θ₃⁴ + θ₄⁴)`. -/
theorem hasSum_D4 {t : ℝ} (ht : 0 < t) :
    HasSum (fun n : Fin 4 → ℤ => if (∑ i, n i) % 2 = 0 then w4 t n else 0) (thD4 t) := by
  have hA := hasSum_pi_prod 4 _ (summ3 ht)
  have hA' := hasSum_pi_prod 4 _ (summ4 ht)
  rw [(hasSum_th3 ht).tsum_eq] at hA
  rw [(hasSum_th4 ht).tsum_eq] at hA'
  refine ((hA.add hA').mul_left (1 / 2)).congr_fun fun n => ?_
  simp only [w4_prod, Finset.prod_mul_distrib, prod_negOne_zpow]
  rw [negOne_zpow_eq]
  by_cases h : (∑ i, n i) % 2 = 0
  · simp only [if_pos h]; ring
  · simp only [if_neg h]; ring

/-- The vector coset (odd coordinate sum) has theta function `½(θ₃⁴ − θ₄⁴)`. -/
theorem hasSum_V {t : ℝ} (ht : 0 < t) :
    HasSum (fun n : Fin 4 → ℤ => if (∑ i, n i) % 2 = 0 then 0 else w4 t n) (thV t) := by
  have hA := hasSum_pi_prod 4 _ (summ3 ht)
  have hA' := hasSum_pi_prod 4 _ (summ4 ht)
  rw [(hasSum_th3 ht).tsum_eq] at hA
  rw [(hasSum_th4 ht).tsum_eq] at hA'
  refine ((hA.sub hA').mul_left (1 / 2)).congr_fun fun n => ?_
  simp only [w4_prod, Finset.prod_mul_distrib, prod_negOne_zpow]
  rw [negOne_zpow_eq]
  by_cases h : (∑ i, n i) % 2 = 0
  · simp only [if_pos h]; ring
  · simp only [if_neg h]; ring

/-- Each of the two spinor cosets (half-integer vectors, by the parity of the sum) has theta function `½ θ₂⁴`. -/
theorem hasSum_S {t : ℝ} (ht : 0 < t) :
    HasSum (fun n : Fin 4 → ℤ => if (∑ i, n i) % 2 = 0 then w4h t n else 0) (thS t) ∧
      HasSum (fun n : Fin 4 → ℤ => if (∑ i, n i) % 2 = 0 then 0 else w4h t n) (thS t) := by
  have hB := hasSum_pi_prod 4 _ (summ2 ht)
  have hB' := hasSum_pi_prod 4 _ (summ2' ht)
  rw [(hasSum_th2 ht).tsum_eq] at hB
  rw [(hasSum_th2_alt ht).tsum_eq] at hB'
  have hv : (1 / 2 : ℝ) * (evenKernel half t ^ 4 + 0 ^ 4) = thS t := by unfold thS; ring
  have hv' : (1 / 2 : ℝ) * (evenKernel half t ^ 4 - 0 ^ 4) = thS t := by unfold thS; ring
  refine ⟨?_, ?_⟩
  · rw [← hv]
    refine ((hB.add hB').mul_left (1 / 2)).congr_fun fun n => ?_
    simp only [w4h_prod, Finset.prod_mul_distrib, prod_negOne_zpow]
    rw [negOne_zpow_eq]
    by_cases h : (∑ i, n i) % 2 = 0
    · simp only [if_pos h]; ring
    · simp only [if_neg h]; ring
  · rw [← hv']
    refine ((hB.sub hB').mul_left (1 / 2)).congr_fun fun n => ?_
    simp only [w4h_prod, Finset.prod_mul_distrib, prod_negOne_zpow]
    rw [negOne_zpow_eq]
    by_cases h : (∑ i, n i) % 2 = 0
    · simp only [if_pos h]; ring
    · simp only [if_neg h]; ring

/-- **`E₈` is two copies of `D₄` glued, on every shell at once**: for every `t > 0`,
`Σ_{v ∈ E₈} e^{−πt·vᵀE₈v} = Θ_{D₄}(t)² + Θ_{D₄+v}(t)² + Θ_{D₄+s}(t)² + Θ_{D₄+c}(t)²`: the pairs from `D₄ × D₄` and the pairs
from each of the three glue classes with itself. (`thS` is the theta function of each spinor class.) -/
theorem e8_glue_all_shells {t : ℝ} (ht : 0 < t) :
    1 + thetaP Qz t = thD4 t ^ 2 + thV t ^ 2 + thS t ^ 2 + thS t ^ 2 := by
  rw [theta_E8_eq_jacobi ht]
  unfold thetaE8 thD4 thV thS
  ring

/-- The same as a sum over the lattice in the coordinate model. -/
theorem hasSum_E8_glue {t : ℝ} (ht : 0 < t) :
    HasSum (E8ind t) (thD4 t ^ 2 + thV t ^ 2 + thS t ^ 2 + thS t ^ 2) := by
  have h := hasSum_E8ind ht
  have e : thetaE8 t = thD4 t ^ 2 + thV t ^ 2 + thS t ^ 2 + thS t ^ 2 := by
    unfold thetaE8 thD4 thV thS; ring
  rwa [e] at h

/-- With triality (the three glue classes have one theta function, `Θ_{D₄+v} = Θ_{D₄+s}`: Jacobi's `θ₃⁴ = θ₂⁴ + θ₄⁴`),
the gluing is `Θ_{E₈} = Θ_{D₄}² + 3 Θ_{D₄+v}²`, the form whose shell counts are `240σ₃(n) = Σ r₀r₀ + 192 Σ σσ`. -/
theorem e8_glue_triality {t : ℝ} (ht : 0 < t) (htri : thV t = thS t) :
    1 + thetaP Qz t = thD4 t ^ 2 + 3 * thV t ^ 2 := by
  rw [e8_glue_all_shells ht, ← htri]; ring

/-- **`ℤ⁴` is `D₄` and its vector coset**: `θ₃⁴ = Θ_{D₄} + Θ_{D₄+v}`, and the twisted sum is their difference,
`θ₄⁴ = Θ_{D₄} − Θ_{D₄+v}`. -/
theorem z4_split (t : ℝ) :
    evenKernel 0 t ^ 4 = thD4 t + thV t ∧ cosKernel half t ^ 4 = thD4 t - thV t := by
  unfold thD4 thV; constructor <;> ring

end

/-! ## More from the paper: every winding, the exchange of `u₂`, the sectors of table 3, the two-loop shift -/

/-- In the twisted sector the letter function never reaches `1`: `z(−w) < 1` for `0 ≤ w < 1`. -/
theorem z_twisted_lt_one (w : ℝ) (h0 : 0 ≤ w) (h1 : w < 1) : z (-w) < 1 := by
  unfold z
  have hp : (0 : ℝ) < (1 - -w) ^ 3 := pow_pos (by linarith) 3
  rw [div_lt_one hp]
  nlinarith [mul_pos (sub_pos.mpr h1) (show (0 : ℝ) < w ^ 2 + 4 * w + 1 by positivity)]

/-- The letter function increases with temperature on `[0, 1)`. -/
theorem z_mono (a b : ℝ) (h0 : 0 ≤ a) (hab : a ≤ b) (hb : b < 1) : z a ≤ z b := by
  unfold z
  have ha1 : a < 1 := lt_of_le_of_lt hab hb
  have hnum : 2 * a ^ 2 * (3 - a) ≤ 2 * b ^ 2 * (3 - b) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hab) (show (0 : ℝ) ≤ 3 * (a + b) - (a ^ 2 + a * b + b ^ 2) by nlinarith),
      mul_nonneg h0 (le_trans h0 hab)]
  have hden : (1 - b) ^ 3 ≤ (1 - a) ^ 3 := pow_le_pow_left₀ (by linarith) (by linarith) 3
  have hpb : (0 : ℝ) < (1 - b) ^ 3 := by have : 0 < 1 - b := by linarith
                                         positivity
  have hpa : (0 : ℝ) < (1 - a) ^ 3 := by have : 0 < 1 - a := by linarith
                                         positivity
  have hnb : (0 : ℝ) ≤ 2 * b ^ 2 * (3 - b) := by
    have : 0 ≤ 3 - b := by linarith
    positivity
  calc 2 * a ^ 2 * (3 - a) / (1 - a) ^ 3 ≤ 2 * b ^ 2 * (3 - b) / (1 - a) ^ 3 := by gcongr
    _ ≤ 2 * b ^ 2 * (3 - b) / (1 - b) ^ 3 := by gcongr

/-- **Below the Hagedorn point every winding mode is massive** (paper §2.3): the mode `uₙ` sees `zₙ = z(−(−y)ⁿ)` (the
letters wound `n` times, with the fermion sign for even `n`), and `z(y) < 1` gives `zₙ < 1` for every `n ≥ 1`. The first
mode to go soft is `n = 1`. -/
theorem confined_all_windings (y : ℝ) (h0 : 0 < y) (h1 : y < 1) (hz : z y < 1) (n : ℕ) (hn : 1 ≤ n) :
    z (-(-y) ^ n) < 1 := by
  have hn0 : n ≠ 0 := by omega
  have hpow1 : y ^ n < 1 := pow_lt_one₀ h0.le h1 hn0
  have hpow0 : 0 ≤ y ^ n := by positivity
  rcases Nat.even_or_odd n with he | ho
  · rw [Even.neg_pow he]; exact z_twisted_lt_one _ hpow0 hpow1
  · rw [Odd.neg_pow ho, neg_neg]
    exact lt_of_le_of_lt (z_mono _ _ hpow0 (pow_le_of_le_one h0.le h1.le hn0) h1) hz

/-- **The exchange of the second winding is a completed square** (paper eq. 18): for a mass `m > 0` and a real cubic
coupling `κ`, `m|u₂|² + 2κ Re(u₁² ū₂) = m|u₂ + (κ/m)u₁²|² − (κ²/m)|u₁|⁴`. Integrating `u₂` out leaves `−(κ²/m)|u₁|⁴`,
negative whatever the sign of `κ`. -/
theorem exchange_complete_square (m κ : ℝ) (hm : 0 < m) (u1 u2 : ℂ) :
    m * Complex.normSq u2 + 2 * κ * (u1 ^ 2 * (starRingEnd ℂ) u2).re =
      m * Complex.normSq (u2 + ((κ / m : ℝ) : ℂ) * u1 ^ 2) - κ ^ 2 / m * Complex.normSq u1 ^ 2 := by
  obtain ⟨a, b⟩ := u1
  obtain ⟨c, d⟩ := u2
  have hm' : m ≠ 0 := hm.ne'
  simp only [Complex.normSq_apply, pow_two, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
    Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]
  field_simp
  ring

/-- The exchange can only lower the quartic term: `m|u₂|² + 2κ Re(u₁² ū₂) ≥ −(κ²/m)|u₁|⁴`. -/
theorem exchange_lower_bound (m κ : ℝ) (hm : 0 < m) (u1 u2 : ℂ) :
    -(κ ^ 2 / m * Complex.normSq u1 ^ 2) ≤ m * Complex.normSq u2 + 2 * κ * (u1 ^ 2 * (starRingEnd ℂ) u2).re := by
  rw [exchange_complete_square m κ hm]
  have := mul_nonneg hm.le (Complex.normSq_nonneg (u2 + ((κ / m : ℝ) : ℂ) * u1 ^ 2))
  linarith

/-! ### The near-BPS sectors (paper table 3) -/

/-- Letter functions of eight of the decoupled sectors, in `y = √x̃` (letters inferred from the sector names: scalars at `y²`,
fermions at `y³`, a derivative tower `1/(1 − y²)`); each reproduces the table's `x̃_H` and `A₂`. -/
noncomputable def zSU2 (y : ℝ) : ℝ := 2 * y ^ 2
noncomputable def zSU11 (y : ℝ) : ℝ := y ^ 2 + y ^ 3
noncomputable def zSU12 (y : ℝ) : ℝ := 2 * y ^ 2 + y ^ 3
noncomputable def zSU23 (y : ℝ) : ℝ := 3 * y ^ 2 + 2 * y ^ 3
noncomputable def zSL2b (y : ℝ) : ℝ := y ^ 2 / (1 - y ^ 2)
noncomputable def zSL2f (y : ℝ) : ℝ := y ^ 3 / (1 - y ^ 2)
noncomputable def zSL2s1 (y : ℝ) : ℝ := (y ^ 2 + y ^ 3) / (1 - y ^ 2)
noncomputable def zSL2s2 (y : ℝ) : ℝ := (2 * y ^ 2 + 2 * y ^ 3) / (1 - y ^ 2)

/-- The rational sectors: `su(2)` and bosonic `su(1,1)` have `x̃_H = ½`; `su(2|3)` and `su(1,1|2)` have `x̃_H = ¼`. -/
theorem sectors_rational (y : ℝ) (hy : y ^ 2 = 1 / 2) :
    zSU2 y = 1 ∧ zSL2b y = 1 ∧ zSU23 (1 / 2) = 1 ∧ zSL2s2 (1 / 2) = 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold zSU2; rw [hy]; norm_num
  · unfold zSL2b; rw [hy]; norm_num
  · unfold zSU23; norm_num
  · unfold zSL2s2; norm_num

/-- The table's `A₂ = 1 − z(−y_H²)` (the second winding sees the fermion sign): `½`, `27/32`, `2/3`, `9/10`. -/
theorem sectors_A2 :
    1 - zSU2 (-(1 / 2)) = 1 / 2 ∧ 1 - zSU23 (-(1 / 4)) = 27 / 32 ∧ 1 - zSL2b (-(1 / 2)) = 2 / 3 ∧
      1 - zSL2s2 (-(1 / 4)) = 9 / 10 := by
  unfold zSU2 zSU23 zSL2b zSL2s2; norm_num

/-- **The golden sectors**: `su(1|2)` and `su(1,1|1)` have their Hagedorn point at `y = 1/φ`, `x̃_H = φ⁻²`
(the table's `0.381966`). -/
theorem sectors_golden : zSU12 Real.goldenRatio⁻¹ = 1 ∧ zSL2s1 Real.goldenRatio⁻¹ = 1 := by
  have hφ := Real.goldenRatio_sq
  have hpos := Real.goldenRatio_pos
  obtain ⟨g, hg⟩ : ∃ g : ℝ, g = Real.goldenRatio⁻¹ := ⟨_, rfl⟩
  rw [← hg]
  have hgφ : g * Real.goldenRatio = 1 := by rw [hg]; exact inv_mul_cancel₀ hpos.ne'
  have hg1 : g ^ 2 + g = 1 := by
    have e1 : g ^ 2 * Real.goldenRatio ^ 2 = 1 := by rw [← mul_pow, hgφ, one_pow]
    have e2 : g ^ 2 * (Real.goldenRatio + 1) = g * (g * Real.goldenRatio) + g ^ 2 := by ring
    rw [hgφ] at e2
    rw [hφ] at e1
    linarith
  have hg3 : g ^ 3 = 2 * g - 1 := by
    have : g ^ 2 = 1 - g := by linarith
    rw [pow_succ, this]; nlinarith
  have hgpos : 0 < g := by rw [hg]; exact inv_pos.mpr hpos
  refine ⟨?_, ?_⟩
  · unfold zSU12; nlinarith
  · unfold zSL2s1
    have hd : (1 - g ^ 2) ≠ 0 := by
      have : g ^ 2 = 1 - g := by linarith
      rw [this]; linarith
    rw [div_eq_one_iff_eq hd]; nlinarith

/-- **The golden sectors sit on the golden Kerr**: their Hagedorn Boltzmann factor `x̃_H = φ⁻²` is `κ₊/κ₋` of the
golden Kerr hole (the sealed `golden_kerr`: `κ₋/κ₊ = φ²`), and `1/(D − 1)` on the golden rung `D² − 5D + 5 = 0`
(the sealed `foldKerr_golden`). -/
theorem golden_sector_kerr {M : ℝ} (hM : 0 < M) {D : ℝ} (hD : 2 < D) (hgold : D ^ 2 - 5 * D + 5 = 0) :
    (Real.goldenRatio⁻¹) ^ 2 =
        RH.KerrComplexTime.kp M (2 * M / Real.sqrt 5) / RH.KerrComplexTime.km M (2 * M / Real.sqrt 5) ∧
      (Real.goldenRatio⁻¹) ^ 2 = 1 / (D - 1) := by
  obtain ⟨-, -, -, hk⟩ := RH.KerrComplexTime.golden_kerr hM
  have hr := (RH.KerrComplexTime.foldKerr_golden hD).mpr hgold
  rw [RH.KerrComplexTime.foldKerr_ratio hD] at hr
  refine ⟨?_, ?_⟩
  · rw [inv_pow, ← hk, inv_div]
  · rw [inv_pow, ← hr, one_div]

/-- The plastic sectors: `su(1|1)` and fermionic `su(1,1)` have their Hagedorn point at the root of `y³ + y² = 1`
(`x̃_H = y² = 0.569840`). -/
theorem sectors_plastic (y : ℝ) (hy : y ^ 3 + y ^ 2 = 1) (hy1 : 1 - y ^ 2 ≠ 0) : zSU11 y = 1 ∧ zSL2f y = 1 := by
  refine ⟨?_, ?_⟩
  · unfold zSU11; linarith
  · unfold zSL2f; rw [div_eq_one_iff_eq hy1]; linarith

/-- `su(2)`: the paper's exact `Q₄ = 4x³ + 8x⁴`, `c₃ = 2x³` at `x̃_H = ½`, `A₂ = ½` give `b/G̃² = −(½Q₄ + 2c₃²/A₂) = −¾`. -/
theorem su2_quartic :
    -((4 * (1 / 2 : ℝ) ^ 3 + 8 * (1 / 2 : ℝ) ^ 4) / 2 + 2 * (2 * (1 / 2 : ℝ) ^ 3) ^ 2 / (1 / 2)) = -(3 / 4) := by
  norm_num

/-! ### The Hagedorn temperature and its two-loop shift -/

/-- `β₀ = −log x_H = 2 log(2 + √3)` (paper eq. 15: `2.6339158`). -/
theorem beta0_eq : -Real.log (yH ^ 2) = 2 * Real.log (2 + Real.sqrt 3) := by
  have hpos : (0 : ℝ) < 2 + Real.sqrt 3 := by positivity
  have e : yH = (2 + Real.sqrt 3)⁻¹ :=
    eq_inv_of_mul_eq_one_left (by unfold yH; nlinarith [sqrt3_sq])
  rw [e, Real.log_pow, Real.log_inv]; push_cast; ring

/-- **The two-loop shift of the Hagedorn temperature in closed form** (paper eq. 43): with `1/T_H⁽⁰⁾ = 2 log(2 + √3)`,
`(1/T_H⁽⁰⁾)(−86/√3 + 24 log 12 / log(2 + √3)) = 48 log 12 − (172/√3) log(2 + √3)`, and `log 12 = 2 log 2 + log 3`:
the shift is built from `log 2`, `log 3` and the Hagedorn point's own `log(2 + √3)`. -/
theorem hagedorn_two_loop_closed :
    2 * Real.log (2 + Real.sqrt 3) * (-86 / Real.sqrt 3 + 24 * Real.log 12 / Real.log (2 + Real.sqrt 3)) =
        48 * Real.log 12 - 172 / Real.sqrt 3 * Real.log (2 + Real.sqrt 3) ∧
      Real.log 12 = 2 * Real.log 2 + Real.log 3 := by
  have hL : Real.log (2 + Real.sqrt 3) ≠ 0 := by
    have : 0 < Real.log (2 + Real.sqrt 3) := Real.log_pos (by linarith [sqrt3_gt])
    exact this.ne'
  have h3 : Real.sqrt 3 ≠ 0 := by linarith [sqrt3_gt]
  refine ⟨by field_simp; ring, ?_⟩
  rw [show (12 : ℝ) = 2 ^ 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
  push_cast; ring

/-! ### One dictionary for the theory and its sectors: the duality `sinh τ · sinh τ* = 1` -/

/-- **The duality of the rung variable**: for `t = e^τ > 1` put `t* = (t + 1)/(t − 1)` (`e^{τ*} = coth(τ/2)`). It is an
involution, and `sinh τ · sinh τ* = 1`. -/
theorem kw_duality (t : ℝ) (ht : 1 < t) :
    1 < (t + 1) / (t - 1) ∧ ((t + 1) / (t - 1) + 1) / ((t + 1) / (t - 1) - 1) = t ∧
      (t - t⁻¹) / 2 * (((t + 1) / (t - 1) - ((t + 1) / (t - 1))⁻¹) / 2) = 1 := by
  have a1 : t - 1 ≠ 0 := by linarith
  have a2 : t + 1 ≠ 0 := by linarith
  have a3 : t ≠ 0 := by linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [lt_div_iff₀ (by linarith)]; linarith
  · have e1 : (t + 1) / (t - 1) + 1 = 2 * t / (t - 1) := by field_simp; ring
    have e2 : (t + 1) / (t - 1) - 1 = 2 / (t - 1) := by field_simp; ring
    rw [e1, e2]; field_simp
  · rw [inv_div]; field_simp; ring

/-- **The rung's Boltzmann variable is `e^{−τ*}`**: `y_D = 1/t*` with `t* = (√(D−1) + 1)/(√(D−1) − 1)`, the dual of
`t = √(D − 1) = e^{touch_D}`. So "`y = tanh(touch/2)`" (the theory on `S³`, §2) and "`y = e^{−touch}`" (the sectors on the
golden Kerr) are one rule read on a rung and on its dual. -/
theorem yRung_eq_dual (D : ℝ) :
    yRung D = ((Real.sqrt (D - 1) + 1) / (Real.sqrt (D - 1) - 1))⁻¹ := by
  unfold yRung; rw [inv_div]

/-- In the theory's own dictionary the sectors sit on these rungs: `su(2|3)` and `su(1,1|2)` (`y_H = ½`) on rung `10`,
and the golden sectors (`y_H = 1/φ`) on rung `φ⁶ + 1`, the dual of the golden rung `φ² + 1`. -/
theorem sector_rungs :
    yRung 10 = 1 / 2 ∧ yRung (Real.goldenRatio ^ 6 + 1) = Real.goldenRatio⁻¹ := by
  have hφ := Real.goldenRatio_sq
  have hpos := Real.goldenRatio_pos
  refine ⟨?_, ?_⟩
  · unfold yRung
    rw [show (10 : ℝ) - 1 = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num
  · unfold yRung
    rw [show Real.goldenRatio ^ 6 + 1 - 1 = (Real.goldenRatio ^ 3) ^ 2 by ring, Real.sqrt_sq (by positivity)]
    have h3 : Real.goldenRatio ^ 3 = 2 * Real.goldenRatio + 1 := by
      rw [pow_succ, hφ]; nlinarith
    rw [h3]
    have a : 2 * Real.goldenRatio + 1 + 1 ≠ 0 := by linarith
    rw [div_eq_iff a, show 2 * Real.goldenRatio + 1 - 1 = 2 * Real.goldenRatio by ring]
    have hne := hpos.ne'
    have hg : Real.goldenRatio⁻¹ * Real.goldenRatio = 1 := inv_mul_cancel₀ hne
    have h1 : Real.goldenRatio = 1 + Real.goldenRatio⁻¹ := by
      have h := congrArg (fun v => Real.goldenRatio⁻¹ * v) hφ
      beta_reduce at h
      rw [pow_two, ← mul_assoc, hg, one_mul, mul_add, hg, mul_one] at h
      linarith
    linear_combination 2 * h1 - 2 * hg

/-! ## Triality: the three glue classes have one theta function (Jacobi's `θ₃⁴ = θ₂⁴ + θ₄⁴`) -/

section
open Real HurwitzZeta RH.E8Absorption

/-- Parametrisation of the odd-sum vectors of `ℤ⁴`: `(a, b, c, m) ↦ (a, b, c, 2m + 1 − a − b − c)`. -/
def trialP (p : Fin 4 → ℤ) : Fin 4 → ℤ := ![p 0, p 1, p 2, 2 * p 3 + 1 - p 0 - p 1 - p 2]

/-- The same vector after the triality isometry `½[[1,1,1,1],[1,1,−1,−1],[1,−1,1,−1],[1,−1,−1,1]]`, minus `½`:
`(a, b, c, m) ↦ (m, a + b − m − 1, a + c − m − 1, m − b − c)`. -/
def trialQ (p : Fin 4 → ℤ) : Fin 4 → ℤ :=
  ![p 3, p 0 + p 1 - p 3 - 1, p 0 + p 2 - p 3 - 1, p 3 - p 1 - p 2]

lemma trialP_injective : Function.Injective trialP := by
  intro p q h
  have h0 := congrFun h 0; have h1 := congrFun h 1; have h2 := congrFun h 2; have h3 := congrFun h 3
  simp [trialP] at h0 h1 h2 h3
  funext i; fin_cases i <;> simp <;> omega

lemma trialQ_injective : Function.Injective trialQ := by
  intro p q h
  have h0 := congrFun h 0; have h1 := congrFun h 1; have h2 := congrFun h 2; have h3 := congrFun h 3
  simp [trialQ] at h0 h1 h2 h3
  funext i; fin_cases i <;> simp <;> omega

/-- The isometry keeps the norm: the weight of an odd-sum vector is the weight of its image in the spinor coset. -/
lemma trial_weights {t : ℝ} (p : Fin 4 → ℤ) :
    (if (∑ i, trialP p i) % 2 = 0 then 0 else w4 t (trialP p)) =
      (if (∑ i, trialQ p i) % 2 = 0 then w4h t (trialQ p) else 0) := by
  have hP : ¬ (∑ i, trialP p i) % 2 = 0 := by simp [trialP, Fin.sum_univ_four]
  have hQ : (∑ i, trialQ p i) % 2 = 0 := by simp [trialQ, Fin.sum_univ_four]; omega
  rw [if_neg hP, if_pos hQ]
  unfold w4 w4h
  congr 3
  simp only [trialP, trialQ, Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  push_cast
  ring

/-- **Triality**: the vector coset and the spinor coset of `D₄` have the same theta function, `Θ_{D₄+v} = Θ_{D₄+s}`,
i.e. Jacobi's `θ₃⁴ − θ₄⁴ = θ₂⁴`. The isometry carries the odd-sum vectors of `ℤ⁴` onto the even-sum vectors of
`(ℤ + ½)⁴`, norm for norm. -/
theorem triality {t : ℝ} (ht : 0 < t) : thV t = thS t := by
  set V : (Fin 4 → ℤ) → ℝ := fun n => if (∑ i, n i) % 2 = 0 then 0 else w4 t n with hV
  set S : (Fin 4 → ℤ) → ℝ := fun n => if (∑ i, n i) % 2 = 0 then w4h t n else 0 with hS
  have hVs : HasSum V (thV t) := hasSum_V ht
  have hSs : HasSum S (thS t) := (hasSum_S ht).1
  have hVP : HasSum (V ∘ trialP) (thV t) := by
    refine (trialP_injective.hasSum_iff fun x hx => ?_).2 hVs
    simp only [hV]
    by_cases hodd : (∑ i, x i) % 2 = 0
    · rw [if_pos hodd]
    exfalso
    apply hx
    refine ⟨![x 0, x 1, x 2, (x 0 + x 1 + x 2 + x 3 - 1) / 2], ?_⟩
    have hs : ∑ i, x i = x 0 + x 1 + x 2 + x 3 := Fin.sum_univ_four _
    rw [hs] at hodd
    funext i; fin_cases i <;> simp [trialP] <;> omega
  have hSQ : HasSum (S ∘ trialQ) (thS t) := by
    refine (trialQ_injective.hasSum_iff fun x hx => ?_).2 hSs
    simp only [hS]
    by_cases hev : (∑ i, x i) % 2 = 0
    swap
    · rw [if_neg hev]
    exfalso
    apply hx
    have hs : ∑ i, x i = x 0 + x 1 + x 2 + x 3 := Fin.sum_univ_four _
    rw [hs] at hev
    set a := (x 0 + x 1 + x 2 + x 3 + 2) / 2
    refine ⟨![a, x 1 + x 0 + 1 - a, x 2 + x 0 + 1 - a, x 0], ?_⟩
    funext i; fin_cases i <;> simp [trialQ, a] <;> omega
  have hEq : V ∘ trialP = S ∘ trialQ := funext fun p => trial_weights p
  rw [hEq] at hVP
  exact hVP.unique hSQ

/-- Jacobi's identity in Mathlib's kernels: `θ₃(t)⁴ − θ₄(t)⁴ = θ₂(t)⁴` for `t > 0`. -/
theorem jacobi_theta_identity {t : ℝ} (ht : 0 < t) :
    evenKernel 0 t ^ 4 - cosKernel half t ^ 4 = evenKernel half t ^ 4 := by
  have h := triality ht
  unfold thV thS at h
  linarith

/-- **`E₈` is two copies of `D₄` and three times the glue**: for every `t > 0`,
`Σ_{v ∈ E₈} e^{−πt·vᵀE₈v} = Θ_{D₄}(t)² + 3·Θ_{D₄+v}(t)²`. -/
theorem e8_glue_three {t : ℝ} (ht : 0 < t) : 1 + thetaP Qz t = thD4 t ^ 2 + 3 * thV t ^ 2 :=
  e8_glue_triality ht (triality ht)

end

/-! ## The duality tested against rung definiteness -/

/-- The dual rung: `D* = 1 + t*²`, `t* = (t + 1)/(t − 1)`, `t = √(D − 1)` (`kw_duality`). -/
noncomputable def dualRung (D : ℝ) : ℝ := 1 + ((Real.sqrt (D - 1) + 1) / (Real.sqrt (D - 1) - 1)) ^ 2

lemma sqrt_dualRung {D : ℝ} (hD : 2 < D) :
    Real.sqrt (dualRung D - 1) = (Real.sqrt (D - 1) + 1) / (Real.sqrt (D - 1) - 1) := by
  unfold dualRung
  rw [add_sub_cancel_left, Real.sqrt_sq]
  exact (div_pos (by linarith [one_lt_sqrt hD]) (by linarith [one_lt_sqrt hD])).le

theorem dualRung_gt_two {D : ℝ} (hD : 2 < D) : 2 < dualRung D := by
  have h := (kw_duality _ (one_lt_sqrt hD)).1
  unfold dualRung
  nlinarith [h]

/-- The duality is an involution on the rungs above the extremal one. -/
theorem dualRung_involutive {D : ℝ} (hD : 2 < D) : dualRung (dualRung D) = D := by
  have ht := one_lt_sqrt hD
  have hs : Real.sqrt (D - 1) ^ 2 = D - 1 := Real.sq_sqrt (by linarith)
  rw [dualRung, sqrt_dualRung hD, (kw_duality _ ht).2.1, hs]; ring

/-- On the dual rung the Boltzmann variable is `e^{−touch}`: `y_{D*} = 1/√(D − 1)`. -/
theorem yRung_dualRung {D : ℝ} (hD : 2 < D) : yRung (dualRung D) = (Real.sqrt (D - 1))⁻¹ := by
  rw [yRung_eq_dual, sqrt_dualRung hD, (kw_duality _ (one_lt_sqrt hD)).2.1]

/-- **The duality sends the open range to the decided range**: for `2 < D < 4`, `D* > 12` (in fact `D* > 8 + 4√3`). -/
theorem dualRung_gt_twelve {D : ℝ} (h2 : 2 < D) (h4 : D < 4) : 12 < dualRung D := by
  obtain ⟨t, ht, hs, hdef⟩ : ∃ t : ℝ, 1 < t ∧ t ^ 2 = D - 1 ∧ Real.sqrt (D - 1) = t :=
    ⟨_, one_lt_sqrt h2, Real.sq_sqrt (by linarith), rfl⟩
  have ht2 : t < 1.74 := by nlinarith
  unfold dualRung; rw [hdef, div_pow]
  have hp : (0 : ℝ) < (t - 1) ^ 2 := pow_pos (by linarith) 2
  have key : 11 < (t + 1) ^ 2 / (t - 1) ^ 2 := by
    rw [lt_div_iff₀ hp]
    nlinarith [mul_pos (sub_pos.mpr ht) (sub_pos.mpr ht2)]
  linarith

/-- The dual-exceptional rungs: for `n ≥ 1` the dual of the lattice rung `8n + 12` lies in the open range `(2, 4)`. -/
theorem dualRung_exceptional_range (n : ℕ) (hn : 1 ≤ n) :
    2 < dualRung (8 * n + 12) ∧ dualRung (8 * n + 12) < 4 := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hD : (2 : ℝ) < 8 * n + 12 := by linarith
  refine ⟨dualRung_gt_two hD, ?_⟩
  obtain ⟨r, hr, hs, hdef⟩ : ∃ r : ℝ, 1 < r ∧ r ^ 2 = 8 * (n : ℝ) + 12 - 1 ∧ Real.sqrt (8 * (n : ℝ) + 12 - 1) = r :=
    ⟨_, one_lt_sqrt hD, Real.sq_sqrt (by linarith), rfl⟩
  have hr4 : 4 ≤ r := by nlinarith
  unfold dualRung; rw [hdef, div_pow]
  have hp : (0 : ℝ) < (r - 1) ^ 2 := pow_pos (by linarith) 2
  have key : (r + 1) ^ 2 / (r - 1) ^ 2 < 3 := by
    rw [div_lt_iff₀ hp]; nlinarith
  linarith

/-- **On the dual side definiteness is decided**: for `2 < D < 4`, rung `D*` is definite iff `D*` is not one of the
lattice rungs `8n + 12` (the sealed `rungDefinite_of_gt_four`, `not_rungDefinite_twelve_add`): there the only
obstruction is a trivial zero of `ζ`. -/
theorem dual_definite_iff {D : ℝ} (h2 : 2 < D) (h4 : D < 4) :
    RH.FoldOrbits.RungDefinite (dualRung D) ↔ ∀ n : ℕ, dualRung D ≠ 8 * n + 12 := by
  have h12 := dualRung_gt_twelve h2 h4
  constructor
  · intro hd n hn
    rw [hn] at hd
    exact RH.FoldOrbits.not_rungDefinite_twelve_add n hd
  · intro hex
    exact RH.FoldOrbits.rungDefinite_of_gt_four (by linarith) hex

/-- **The duality does not carry definiteness**: if rung `D` were definite exactly when its dual is, for every
`2 < D < 4`, the Riemann hypothesis would be false. (The dual of rung 20 lies in `(2, 4)`; rung 20 is not definite,
because of the trivial zero `ζ(−4) = 0`.) -/
theorem duality_preserving_refutes_rh
    (h : ∀ D : ℝ, 2 < D → D < 4 → (RH.FoldOrbits.RungDefinite D ↔ RH.FoldOrbits.RungDefinite (dualRung D))) :
    ¬ RiemannHypothesis := by
  intro hRH
  obtain ⟨h2, h4⟩ := dualRung_exceptional_range 1 le_rfl
  have hinv : dualRung (dualRung (8 * ((1 : ℕ) : ℝ) + 12)) = 8 * ((1 : ℕ) : ℝ) + 12 :=
    dualRung_involutive (by norm_num)
  have hdef := RH.FoldOrbits.rungDefinite_of_rh hRH h2 h4.le
  have hdual := (h _ h2 h4).mp hdef
  rw [hinv] at hdual
  exact RH.FoldOrbits.not_rungDefinite_twelve_add 1 hdual

/-- **RH through the duality**: RH iff definiteness pulls back along the duality from the decided side, and the
countably many dual-exceptional rungs `(8n + 12)*`, `n ≥ 1`, are definite. -/
theorem rh_iff_pullback_and_exceptional :
    RiemannHypothesis ↔
      (∀ D : ℝ, 2 < D → D < 4 → RH.FoldOrbits.RungDefinite (dualRung D) → RH.FoldOrbits.RungDefinite D) ∧
        (∀ n : ℕ, 1 ≤ n → RH.FoldOrbits.RungDefinite (dualRung (8 * n + 12))) := by
  constructor
  · intro hRH
    refine ⟨fun D h2 h4 _ => RH.FoldOrbits.rungDefinite_of_rh hRH h2 h4.le, fun n hn => ?_⟩
    obtain ⟨h2, h4⟩ := dualRung_exceptional_range n hn
    exact RH.FoldOrbits.rungDefinite_of_rh hRH h2 h4.le
  · rintro ⟨hpull, hex⟩
    refine RH.KerrComplexTime.rh_iff_corner.mpr fun D h2 h4 => ?_
    rcases lt_or_eq_of_le h4 with hlt | heq
    · by_cases hd : RH.FoldOrbits.RungDefinite (dualRung D)
      · exact hpull D h2 hlt hd
      · have h12 := dualRung_gt_twelve h2 hlt
        have hx : ∃ n : ℕ, dualRung D = 8 * n + 12 := by
          by_contra hne
          exact hd (RH.FoldOrbits.rungDefinite_of_gt_four (by linarith) fun n hn => hne ⟨n, hn⟩)
        obtain ⟨n, hn⟩ := hx
        have hn1 : 1 ≤ n := by
          by_contra h0
          have hz : n = 0 := by omega
          subst hz
          simp at hn
          linarith
        have hfin := hex n hn1
        rw [← hn, dualRung_involutive h2] at hfin
        exact hfin
    · rw [heq]; exact RH.FoldOrbits.rungDefinite_four

/-- The dual-exceptional lines: the corner line of `(8n + 12)*` is at distance
`√(8n + 11)/(√(8n + 11) − 1)²` from the critical line (`σ − ½ = (D − 2)/4`); they accumulate at `σ = ½`. -/
theorem exceptional_line (n : ℕ) :
    (dualRung (8 * n + 12) - 2) / 4 =
      Real.sqrt (8 * (n : ℝ) + 11) / (Real.sqrt (8 * (n : ℝ) + 11) - 1) ^ 2 := by
  have hD : (2 : ℝ) < 8 * n + 12 := by have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
                                       linarith
  have hr := one_lt_sqrt hD
  unfold dualRung
  rw [show (8 : ℝ) * n + 12 - 1 = 8 * n + 11 by ring] at hr ⊢
  have a : Real.sqrt (8 * (n : ℝ) + 11) - 1 ≠ 0 := by linarith
  field_simp
  ring

/-- The reflection `D ↦ 4 − D` (the corner line `σ ↦ 1 − σ`) does carry definiteness: the rung function on its corner
line is the same product. This is the symmetry the duality is not. -/
theorem rungDefinite_reflect (D : ℝ) :
    RH.FoldOrbits.RungDefinite (4 - D) ↔ RH.FoldOrbits.RungDefinite D := by
  have key : ∀ t : ℝ, RH.FoldOrbits.rungM (4 - D) (((4 - D : ℝ) : ℂ) / 4 + t * Complex.I) =
      RH.FoldOrbits.rungM D ((D : ℂ) / 4 + t * Complex.I) := by
    intro t
    unfold RH.FoldOrbits.rungM
    rw [show ((4 - D : ℝ) : ℂ) / 4 + t * Complex.I - ((4 - D : ℝ) : ℂ) / 2 + 1 = (D : ℂ) / 4 + t * Complex.I by
        push_cast; ring,
      show (D : ℂ) / 4 + t * Complex.I - (D : ℂ) / 2 + 1 = ((4 - D : ℝ) : ℂ) / 4 + t * Complex.I by push_cast; ring]
    ring
  unfold RH.FoldOrbits.RungDefinite
  constructor
  · intro h t; rw [← key t]; exact h t
  · intro h t; rw [key t]; exact h t

end RH.HawkingPage
