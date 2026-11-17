-- VENDORED from intake/raw/plans_2026-11-16/modular_bootstrap/StepThree.lean@b5bc51102 (whole file, sealed as it is; source sha256 1055c56386079cbcb8bae248e1b187b74f2a03bb91a3185a78188da9e34844b6): only the import lines are mapped to the
-- build's modules.
-- Generator: scripts/seal_whole.py. Do not edit; regenerate.
/-
`RH.Bootstrap.StepThree` — the step from level 3 to level 4 of the level-certificate route, written out: the certificate
kernel at every level `3 ≤ y < 5` is the continuous kernel minus the flip minus the Wilson loops of the primes 2 and 3;
the size of the flip on photon-free windows of level 4; a certificate for `PFLevel 4` whose far frequencies are loops of
2 and 3 only.
-/
import Mathlib
import Vendor.Whole.Nov16.Bootstrap
import Vendor.Nov03.HornWick
import Theorems.Thm_RH_Sections_Ex_eq_archKernel_sub_loopKernel
import Theorems.Thm_RH_ZQSwitch_MagicMap_flip_decouple
import Theorems.Thm_RH_Hammer_WeilCohnElkies_pfLevel_of_magicP
import Theorems.Thm_RH_Stitch_TransferStep_widen_core_iff
import Theorems.Thm_RH_KerrModeMap_omega_photon

namespace RH.Bootstrap.StepThree

open MeasureTheory RH.Thesis RH.Hammer.WeilCohnElkies

/-- The primes up to a level `3 ≤ y < 5` are 2 and 3. -/
theorem primes_low {y : ℝ} (h3 : 3 ≤ y) (h5 : y < 5) :
    (Finset.Icc 1 ⌊y⌋₊).filter Nat.Prime = {2, 3} := by
  have hN3 : 3 ≤ ⌊y⌋₊ := Nat.le_floor (by exact_mod_cast h3)
  have hN5 : ⌊y⌋₊ < 5 := (Nat.floor_lt (by linarith)).mpr (by exact_mod_cast h5)
  ext p
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨⟨h1, h2⟩, hp⟩
    have h4 : p ≤ 4 := by omega
    interval_cases p
    · exact absurd hp (by norm_num)
    · left; rfl
    · right; rfl
    · exact absurd hp (by norm_num)
  · rintro (rfl | rfl)
    · exact ⟨⟨by norm_num, by omega⟩, by norm_num⟩
    · exact ⟨⟨by norm_num, by omega⟩, by norm_num⟩

/-- **The certificate kernel at a level `3 ≤ y < 5` has two primes.** In the eigenvalue form of each Euler term,
`Ex y τ = archKernel τ + log 2 · (2 − e₂)/(3 − e₂) + log 3 · (2 − e₃)/(4 − e₃)` with `e_p = 2√p cos(τ log p)`: the Kerr
black holes of rungs 3 and 4.  It serves the steps `3 → 4` and `4 → 5` of the level route, whose critical levels lie in
this range. -/
theorem Ex_low {y : ℝ} (h3 : 3 ≤ y) (h5 : y < 5) (τ : ℝ) :
    Ex y τ = archKernel τ
      + Real.log 2 * ((2 - 2 * Real.sqrt 2 * Real.cos (τ * Real.log 2))
          / (3 - 2 * Real.sqrt 2 * Real.cos (τ * Real.log 2)))
      + Real.log 3 * ((2 - 2 * Real.sqrt 3 * Real.cos (τ * Real.log 3))
          / (4 - 2 * Real.sqrt 3 * Real.cos (τ * Real.log 3))) := by
  have e2 := RH.Bootstrap.Kerr.euler_term_eigen (p := 2) (by norm_num) (τ * Real.log 2)
  have e3 := RH.Bootstrap.Kerr.euler_term_eigen (p := 3) (by norm_num) (τ * Real.log 3)
  unfold Ex
  rw [primes_low h3 h5, Finset.sum_pair (by norm_num)]
  simp only [Nat.cast_ofNat]
  rw [e2, e3, show (2:ℝ) + 1 = 3 by norm_num, show (3:ℝ) + 1 = 4 by norm_num]
  ring

/-- The kernel is the same at every level `3 ≤ y < 5`. -/
theorem Ex_eq_three {y : ℝ} (h3 : 3 ≤ y) (h5 : y < 5) (τ : ℝ) : Ex y τ = Ex 3 τ := by
  rw [Ex_low h3 h5, Ex_low le_rfl (by norm_num)]

/-- **Continuous kernel, minus the flip, minus the Wilson loops of 2 and 3.** For `3 ≤ y < 5`,
`Ex y τ = contKernel τ − flipKernel τ − 2 · loopKernel 3 τ`: the archimedean kernel splits into the continuous kernel
`Re ψ(½ + iτ) − log 2π` and the flip `(π/2)/cosh(πτ)`, and the prime side is the loops of the primes up to 3. -/
theorem Ex_low_wick {y : ℝ} (h3 : 3 ≤ y) (h5 : y < 5) (τ : ℝ) :
    Ex y τ = RH.HornWick.Wick.contKernel τ - RH.HornWick.Wick.flipKernel τ
      - 2 * RH.Sections.loopKernel 3 τ := by
  have hs := RH.HornWick.Arch.archKernel_split τ
  rw [RH.HornWick.Arch.archKernel_eq_thesis_vendored] at hs
  rw [Ex_eq_three h3 h5, RH.Sections.Ex_eq_archKernel_sub_loopKernel, hs]
  unfold RH.HornWick.Wick.contKernel RH.HornWick.Wick.flipKernel
  ring

/-- **The flip at level 4 on photon-free windows**: `|flip pairing| ≤ (2 log 4/20) ‖g‖²`, with the photon multiple
`c = 1/5`: on `[−log 4, log 4]`, `(1/4)/cosh(t/2)` is within `1/20` of `(1/5) cosh(t/2)`.  It bounds what the flip can
contribute at the step `3 → 4`. -/
theorem flip_decouple_four {g : ℝ → ℝ} (hg : IsWindow 4 g) (hM : poleMoment g = 0) :
    |(1 / Real.pi) * (∫ τ in Set.Ioi (0:ℝ), cosTransform g τ ^ 2 * RH.HornWick.Wick.flipKernel τ)|
      ≤ 2 * Real.log 4 * (1 / 20) * ∫ w, g w ^ 2 := by
  refine RH.ZQSwitch.MagicMap.flip_decouple (by norm_num) hg hM (1 / 5) (1 / 20) fun t ht => ?_
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4:ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  have hc1 : 1 ≤ Real.cosh (t / 2) := Real.one_le_cosh _
  have hc2 : Real.cosh (t / 2) ≤ 5 / 4 := by
    have habs : |t / 2| ≤ |Real.log 2| := by
      rw [abs_of_pos hl2, abs_le]
      obtain ⟨h1, h2⟩ := ht
      rw [hlog] at h1 h2
      constructor <;> linarith
    calc Real.cosh (t / 2) ≤ Real.cosh (Real.log 2) := Real.cosh_le_cosh.mpr habs
      _ = 5 / 4 := by rw [Real.cosh_log (by norm_num)]; norm_num
  generalize Real.cosh (t / 2) = u at hc1 hc2
  have hu : 0 < u := by linarith
  have e : 1 / 4 * (1 / u) - 1 / 5 * u = (5 - 4 * u ^ 2) / (20 * u) := by
    field_simp
    ring
  rw [e, abs_le]
  constructor
  · rw [le_div_iff₀ (by positivity)]
    nlinarith
  · rw [div_le_iff₀ (by positivity)]
    nlinarith

/-- **Level 4 from Wilson loops of 2 and 3.** Weights `a k` on the loops of the prime 2 of length `(k + 3) log 2`
(the powers `8, 16, …`) and `b k` on the loops of the prime 3 of length `(k + 2) log 3` (the powers `9, 27, …`), all
beyond the level, and a multiple `c` of the photon kernel, such that
`Ex 3 τ + Σ a_k cos((k + 3) τ log 2) + Σ b_k cos((k + 2) τ log 3) + c · photonK(log 4, τ) ≥ 0` for every `τ > 0`, give
photon-free positivity at level 4. -/
theorem pfLevel_four_of_wilson_loops (K : ℕ) (a b : Fin K → ℝ) (c : ℝ)
    (h : ∀ τ : ℝ, 0 < τ → 0 ≤ Ex 3 τ
      + ∑ k : Fin K, a k * Real.cos (τ * ((((k : ℕ) : ℝ) + 3) * Real.log 2))
      + ∑ k : Fin K, b k * Real.cos (τ * ((((k : ℕ) : ℝ) + 2) * Real.log 3))
      + c * photonK (Real.log 4) τ) :
    RH.Thesis.Transfer.PFLevel 4 := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hlog : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4:ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  have h49 : Real.log 4 < 2 * Real.log 3 := by
    have h9 : Real.log 9 = 2 * Real.log 3 := by
      rw [show (9:ℝ) = 3 ^ 2 by norm_num, Real.log_pow]
      norm_num
    rw [← h9]
    exact Real.log_lt_log (by norm_num) (by norm_num)
  refine pfLevel_of_magicP (by norm_num)
    ⟨K + K, Fin.addCases a b,
      Fin.addCases (fun k => (((k : ℕ) : ℝ) + 3) * Real.log 2) (fun k => (((k : ℕ) : ℝ) + 2) * Real.log 3),
      ?_, c, ?_⟩
  · intro j
    refine Fin.addCases (fun k => ?_) (fun k => ?_) j
    · rw [Fin.addCases_left, hlog]
      have hk : (0:ℝ) ≤ ((k : ℕ) : ℝ) := Nat.cast_nonneg _
      nlinarith
    · rw [Fin.addCases_right]
      have hk : (0:ℝ) ≤ ((k : ℕ) : ℝ) := Nat.cast_nonneg _
      nlinarith
  · intro τ hτ
    have h' := h τ hτ
    rw [Fin.sum_univ_add]
    simp only [Fin.addCases_left, Fin.addCases_right]
    rw [Ex_eq_three (by norm_num) (by norm_num)]
    linarith

/-- **The first open step of the level route from Wilson loops of 2 and 3**: the same certificate gives the widening
step at `n = 3`, `0 ≤ weilForm 3 g` on every photon-free window of level 4. -/
theorem widen_three_of_wilson_loops (K : ℕ) (a b : Fin K → ℝ) (c : ℝ)
    (h : ∀ τ : ℝ, 0 < τ → 0 ≤ Ex 3 τ
      + ∑ k : Fin K, a k * Real.cos (τ * ((((k : ℕ) : ℝ) + 3) * Real.log 2))
      + ∑ k : Fin K, b k * Real.cos (τ * ((((k : ℕ) : ℝ) + 2) * Real.log 3))
      + c * photonK (Real.log 4) τ) :
    ∀ g : ℝ → ℝ, IsWindow (((3 : ℕ) : ℝ) + 1) g → poleMoment g = 0 → 0 ≤ weilForm ((3 : ℕ) : ℝ) g := by
  refine (RH.Stitch.TransferStep.widen_core_iff (n := 3) (by norm_num)).mpr ?_
  have h4 : (((3 : ℕ) : ℝ) + 1) = 4 := by norm_num
  rw [h4]
  exact pfLevel_four_of_wilson_loops K a b c h

/-! ## The flip `r ↦ 2M − r` and the shells

In units where the outer horizon of the rung-3 Kerr black hole (`M = ¾`, `a = √2/2`, `r₋ = ½`, `r₊ = 1`) is the
nearest-neighbour distance, put `r = √p cos θ`.  The term of the prime `p` in the certificate kernel is
`(1 − r)/((p + 1)/2 − r)`: it lives on `|r| ≤ √p`, vanishes at `r = 1` and has its pole at `r = (p + 1)/2`.  At `p = 2`
the denominator is the flip `r ↦ 2M − r = 3/2 − r` of that black hole. -/

/-- **The term of a prime in the radius `r = √p cos θ`**: `1 − poissonK(1/√p, θ) = (1 − r)/((p + 1)/2 − r)`. -/
theorem euler_term_shell {p : ℝ} (hp : 1 < p) (θ : ℝ) :
    1 - poissonK (1 / Real.sqrt p) θ
      = (1 - Real.sqrt p * Real.cos θ) / ((p + 1) / 2 - Real.sqrt p * Real.cos θ) := by
  have hpos : 0 < Real.sqrt p := Real.sqrt_pos.mpr (by linarith)
  have hs : Real.sqrt p ^ 2 = p := Real.sq_sqrt (by linarith)
  have h1 : 1 < Real.sqrt p := (Real.lt_sqrt (by norm_num)).mpr (by nlinarith)
  have hc := Real.cos_le_one θ
  have hden : 0 < p + 1 - 2 * Real.sqrt p * Real.cos θ := by
    nlinarith [mul_le_mul_of_nonneg_left hc hpos.le, sq_nonneg (Real.sqrt p - 1),
      mul_pos (sub_pos.mpr h1) (sub_pos.mpr h1)]
  rw [RH.Bootstrap.Kerr.euler_term_eigen hp, div_eq_div_iff hden.ne' (by linarith)]
  ring

/-- The radius stays inside the shell of radius `√p`: `|√p cos θ| ≤ √p`. -/
theorem abs_shell_le {p : ℝ} (θ : ℝ) : |Real.sqrt p * Real.cos θ| ≤ Real.sqrt p := by
  rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg p)]
  exact mul_le_of_le_one_right (Real.sqrt_nonneg p) (Real.abs_cos_le_one θ)

/-- **The prime 2 is the flip of the rung-3 black hole**: with `r = √2 cos θ`, the term is `(r₊ − r)/(r₊ + r₋ − r)`
for `M = ¾`, `a = √2/2`: the outer horizon minus `r`, over the flip `r ↦ 2M − r` of `r`. -/
theorem euler_two_flip (θ : ℝ) :
    1 - poissonK (1 / Real.sqrt 2) θ
      = (RH.KerrComplexTime.rp (3 / 4) (Real.sqrt 2 / 2) - Real.sqrt 2 * Real.cos θ)
          / (RH.KerrComplexTime.rp (3 / 4) (Real.sqrt 2 / 2) + RH.KerrComplexTime.rm (3 / 4) (Real.sqrt 2 / 2)
              - Real.sqrt 2 * Real.cos θ) := by
  have h := RH.Bootstrap.Kerr.rung_horizons (p := 2) (by norm_num)
  rw [show ((2:ℝ) + 1) / 4 = 3 / 4 by norm_num] at h
  rw [h.1, h.2, euler_term_shell (by norm_num)]
  norm_num

/-- **The inverse Poisson kernel of the prime 2 is twice the flipped radius**: `1/poissonK(1/√2, θ) = 2(3/2 − r)`,
`r = √2 cos θ`; this is the uniformizing variable `e^{−2πb}` of the modular bootstrap at the place 2. -/
theorem inv_poissonK_two_flip (θ : ℝ) :
    (poissonK (1 / Real.sqrt 2) θ)⁻¹ = 2 * (3 / 2 - Real.sqrt 2 * Real.cos θ) := by
  rw [RH.Bootstrap.Duality.poissonK_two, inv_inv]
  ring

/-- **The flip on the first, second and fourth shells** (radii `1, √2, 2`): `3/2 − 1 = ½ = r₋` (the nearest
neighbours go to the inner horizon; twice it is `1`, the BTZ threshold `e^{−2πb} = 1`); `2(3/2 − √2) = e^{−2 arcsinh 1}`
(the second shell goes to the tip); `3/2 − 2 = −½ = −r₋` (the fourth shell goes through the centre to the inner horizon;
twice it is `−1`, the vacuum). -/
theorem flip_shells :
    (3 / 2 - 1 : ℝ) = RH.KerrComplexTime.rm (3 / 4) (Real.sqrt 2 / 2) ∧
      2 * (3 / 2 - Real.sqrt 2) = Real.exp (-(2 * Real.arsinh 1)) ∧
      (3 / 2 - 2 : ℝ) = -RH.KerrComplexTime.rm (3 / 4) (Real.sqrt 2 / 2) := by
  have h := RH.Bootstrap.Kerr.rung_horizons (p := 2) (by norm_num)
  rw [show ((2:ℝ) + 1) / 4 = 3 / 4 by norm_num] at h
  rw [h.2, RH.Bootstrap.Kerr.exp_two_arsinh.2]
  refine ⟨by norm_num, by ring, by norm_num⟩

/-- **The two-prime kernel on the shells.** For `3 ≤ y < 5`, with `r₂ = √2 cos(τ log 2)` (inside the second shell) and
`r₃ = √3 cos(τ log 3)` (inside the third), `Ex y τ = archKernel τ + log 2 · (1 − r₂)/(3/2 − r₂) + log 3 · (1 − r₃)/(2 − r₃)`:
both terms vanish on the first shell `r = 1`; the pole of the prime 2 is at `3/2`, between the second and third
shells, and the pole of the prime 3 is the fourth shell `r = 2`. -/
theorem Ex_low_shells {y : ℝ} (h3 : 3 ≤ y) (h5 : y < 5) (τ : ℝ) :
    Ex y τ = archKernel τ
      + Real.log 2 * ((1 - Real.sqrt 2 * Real.cos (τ * Real.log 2))
          / (3 / 2 - Real.sqrt 2 * Real.cos (τ * Real.log 2)))
      + Real.log 3 * ((1 - Real.sqrt 3 * Real.cos (τ * Real.log 3))
          / (2 - Real.sqrt 3 * Real.cos (τ * Real.log 3))) := by
  have e2 := euler_term_shell (p := 2) (by norm_num) (τ * Real.log 2)
  have e3 := euler_term_shell (p := 3) (by norm_num) (τ * Real.log 3)
  unfold Ex
  rw [primes_low h3 h5, Finset.sum_pair (by norm_num)]
  simp only [Nat.cast_ofNat]
  rw [e2, e3, show ((2:ℝ) + 1) / 2 = 3 / 2 by norm_num, show ((3:ℝ) + 1) / 2 = 2 by norm_num]
  ring

/-! ## The flip tested against the kernel and the zeros

For a Kerr black hole `0 < a < M` put `ρ = a cos θ`.  The term of the kernel is `(r₋ − ρ)/(M − ρ)`; the flip
`r ↦ 2M − r` applied to `ρ` exchanges the horizons in the numerator and turns `1 − poissonK` into `1 + poissonK`.  The
denominator vanishes where the two ergosurfaces `M ± √(M² − a² cos²θ)` meet, at the imaginary angle `iy`,
`y = ½ log(r₊/r₋)`; for the rung of a prime that is the pole `s = 1` of `ζ`, at every prime at once. -/

/-- **The flipped term**: `1 + poissonK(a/r₊, θ) = (r₊ − a cos θ)/(M − a cos θ)`, the outer horizon in the numerator. -/
theorem kerr_one_add_poisson {M a : ℝ} (h : a < M) (ha : 0 < a) (θ : ℝ) :
    1 + poissonK (a / RH.KerrComplexTime.rp M a) θ
      = (RH.KerrComplexTime.rp M a - a * Real.cos θ) / (M - a * Real.cos θ) := by
  have hc := Real.cos_le_one θ
  have hden : 0 < M - a * Real.cos θ := by nlinarith [mul_le_mul_of_nonneg_left hc ha.le]
  rw [RH.Bootstrap.Kerr.kerr_poisson h ha, eq_div_iff hden.ne', add_mul, one_mul, div_mul_cancel₀ _ hden.ne']
  unfold RH.KerrComplexTime.rp
  ring

/-- **The flip exchanges the two horizons in the term**: for `ρ ≠ M`, the term `(r₋ − ρ)/(M − ρ)` taken at the flipped
radius `r₊ + r₋ − ρ` is `(r₊ − ρ)/(M − ρ)`. -/
theorem kerr_flip_term {M a ρ : ℝ} (hρ : ρ ≠ M) :
    (RH.KerrComplexTime.rm M a - (RH.KerrComplexTime.rp M a + RH.KerrComplexTime.rm M a - ρ))
        / (M - (RH.KerrComplexTime.rp M a + RH.KerrComplexTime.rm M a - ρ))
      = (RH.KerrComplexTime.rp M a - ρ) / (M - ρ) := by
  have h1 : M - ρ ≠ 0 := sub_ne_zero.mpr (Ne.symm hρ)
  have h2 : M - (RH.KerrComplexTime.rp M a + RH.KerrComplexTime.rm M a - ρ) ≠ 0 := by
    rw [RH.KerrComplexTime.rp_add_rm]
    intro h
    apply h1
    linarith
  rw [div_eq_div_iff h2 h1, RH.KerrComplexTime.rp_add_rm]
  unfold RH.KerrComplexTime.rp RH.KerrComplexTime.rm
  ring

/-- **The flipped term is positive**: `0 < 1 + poissonK`, where the kernel's own term `1 − poissonK` changes sign. -/
theorem kerr_flipped_term_pos {M a : ℝ} (h : a < M) (ha : 0 < a) (θ : ℝ) :
    0 < 1 + poissonK (a / RH.KerrComplexTime.rp M a) θ := by
  have hc := Real.cos_le_one θ
  have hden : 0 < M - a * Real.cos θ := by nlinarith [mul_le_mul_of_nonneg_left hc ha.le]
  have hD := RH.KerrComplexTime.D_pos h ha.le
  rw [RH.Bootstrap.Kerr.kerr_poisson h ha]
  have : 0 < RH.KerrComplexTime.D M a / (M - a * Real.cos θ) := div_pos hD hden
  linarith

/-- **The Poisson kernel times its twist is a square of gaps**: `poissonK(θ) · poissonK(θ + π) = (M² − a²)/(M² − a² cos²θ)`,
the square of the horizon half-gap `√(M² − a²)` over the half-gap `√(M² − a² cos²θ)` of the two ergosurfaces at `θ`. -/
theorem kerr_poisson_twist {M a : ℝ} (h : a < M) (ha : 0 < a) (θ : ℝ) :
    poissonK (a / RH.KerrComplexTime.rp M a) θ * poissonK (a / RH.KerrComplexTime.rp M a) (θ + Real.pi)
      = (M ^ 2 - a ^ 2) / (M ^ 2 - a ^ 2 * Real.cos θ ^ 2) := by
  have hc := Real.cos_le_one θ
  have hc' := Real.neg_one_le_cos θ
  have h1 : 0 < M - a * Real.cos θ := by nlinarith [mul_le_mul_of_nonneg_left hc ha.le]
  have h2 : 0 < M + a * Real.cos θ := by nlinarith [mul_le_mul_of_nonneg_left hc' ha.le]
  have hD := RH.KerrComplexTime.D_sq h.le ha.le
  rw [RH.Bootstrap.Kerr.kerr_poisson h ha, RH.Bootstrap.Kerr.kerr_poisson h ha, Real.cos_add_pi,
    show M - a * -Real.cos θ = M + a * Real.cos θ by ring, div_mul_div_comm,
    show RH.KerrComplexTime.D M a * RH.KerrComplexTime.D M a = M ^ 2 - a ^ 2 by rw [← hD]; ring,
    show (M - a * Real.cos θ) * (M + a * Real.cos θ) = M ^ 2 - a ^ 2 * Real.cos θ ^ 2 by ring]

/-- **The touching angle of the rung of a prime**: for `M = (p + 1)/4`, `a = √p/2`, `a · cosh(½ log p) = M`: at the
imaginary angle `i · ½ log p` the two ergosurfaces meet. -/
theorem rung_touch {p : ℝ} (hp : 1 < p) :
    Real.sqrt p / 2 * Real.cosh (Real.log p / 2) = (p + 1) / 4 := by
  have hpos : 0 < p := by linarith
  have hsp : 0 < Real.sqrt p := Real.sqrt_pos.mpr hpos
  have hs : Real.sqrt p ^ 2 = p := Real.sq_sqrt hpos.le
  have hE : Real.exp (Real.log p / 2) = Real.sqrt p := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hpos]
    congr 1
    ring
  have hEn : Real.exp (-(Real.log p / 2)) = (Real.sqrt p)⁻¹ := by rw [Real.exp_neg, hE]
  rw [Real.cosh_eq, hE, hEn]
  field_simp
  nlinarith [hs]

/-- **The pole of a prime's term is the touching point**: at `cos θ = cosh(½ log p)` the denominator `M − a cos θ` of the
term of the prime `p` vanishes and its numerator `r₋ − a cos θ` is `−(p − 1)/4`, minus the horizon half-gap. -/
theorem euler_pole_at_touch {p : ℝ} (hp : 1 < p) :
    (p + 1) / 4 - Real.sqrt p / 2 * Real.cosh (Real.log p / 2) = 0 ∧
      RH.KerrComplexTime.rm ((p + 1) / 4) (Real.sqrt p / 2) - Real.sqrt p / 2 * Real.cosh (Real.log p / 2)
        = -((p - 1) / 4) := by
  rw [rung_touch hp, (RH.Bootstrap.Kerr.rung_horizons hp).2]
  constructor <;> ring

/-- **At the pole of `ζ` every prime is at its touching angle**: the mode of `s = 1` is `ω = −i/2`, so the angle
`ω · log ℓ` of the prime `ℓ` is `−i · ½ log ℓ`. -/
theorem touch_is_photon (ℓ : ℝ) :
    RH.KerrModeMap.omega 1 * (Real.log ℓ : ℂ) = -(Complex.I * ((Real.log ℓ / 2 : ℝ) : ℂ)) := by
  rw [RH.KerrModeMap.omega_photon]
  push_cast
  ring

/-- **The flip is the half-period shift of the strip**: `e^{−2π(b + i/2)} = −e^{−2πb}`.  The flip `r ↦ 2M − r` changes
the sign of `M − a cos θ`, which at the place 2 is `e^{−2πb}/4`. -/
theorem flip_is_half_period (b : ℂ) :
    Complex.exp (-(2 * Real.pi * (b + Complex.I / 2))) = -Complex.exp (-(2 * Real.pi * b)) := by
  rw [show -(2 * (Real.pi : ℂ) * (b + Complex.I / 2)) = -(2 * Real.pi * b) + -(Real.pi * Complex.I) by ring,
    Complex.exp_add, Complex.exp_neg ((Real.pi : ℂ) * Complex.I), Complex.exp_pi_mul_I]
  simp

/-- **The flip is not a symmetry of the zero condition.** A real value in the range `[(√ℓ − 1)², (√ℓ + 1)²]` that the
zeros must lie in (`RH.Bootstrap.Kerr.riemannHypothesis_of_zeros_in_kerr_range`) is sent by the flip to its negative,
which is outside the range. -/
theorem kerr_range_flip_disjoint {ℓ : ℝ} (hℓ : 1 < ℓ) {X : ℝ} (hX : (Real.sqrt ℓ - 1) ^ 2 ≤ X) :
    ¬ ((Real.sqrt ℓ - 1) ^ 2 ≤ -X) := by
  have h1 : 1 < Real.sqrt ℓ := (Real.lt_sqrt (by norm_num)).mpr (by nlinarith)
  have hpos : 0 < (Real.sqrt ℓ - 1) ^ 2 := pow_pos (by linarith) 2
  intro h
  linarith

end RH.Bootstrap.StepThree

#print axioms RH.Bootstrap.StepThree.primes_low
#print axioms RH.Bootstrap.StepThree.Ex_low
#print axioms RH.Bootstrap.StepThree.Ex_eq_three
#print axioms RH.Bootstrap.StepThree.Ex_low_wick
#print axioms RH.Bootstrap.StepThree.flip_decouple_four
#print axioms RH.Bootstrap.StepThree.pfLevel_four_of_wilson_loops
#print axioms RH.Bootstrap.StepThree.widen_three_of_wilson_loops
#print axioms RH.Bootstrap.StepThree.euler_term_shell
#print axioms RH.Bootstrap.StepThree.abs_shell_le
#print axioms RH.Bootstrap.StepThree.euler_two_flip
#print axioms RH.Bootstrap.StepThree.inv_poissonK_two_flip
#print axioms RH.Bootstrap.StepThree.flip_shells
#print axioms RH.Bootstrap.StepThree.Ex_low_shells
#print axioms RH.Bootstrap.StepThree.kerr_one_add_poisson
#print axioms RH.Bootstrap.StepThree.kerr_flip_term
#print axioms RH.Bootstrap.StepThree.kerr_flipped_term_pos
#print axioms RH.Bootstrap.StepThree.kerr_poisson_twist
#print axioms RH.Bootstrap.StepThree.rung_touch
#print axioms RH.Bootstrap.StepThree.euler_pole_at_touch
#print axioms RH.Bootstrap.StepThree.touch_is_photon
#print axioms RH.Bootstrap.StepThree.flip_is_half_period
#print axioms RH.Bootstrap.StepThree.kerr_range_flip_disjoint
