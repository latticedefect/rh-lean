import Mathlib.NumberTheory.LSeries.RiemannZeta
import Vendor.Nov01.XiConj
import Vendor.Nov01.GraphCasimir
import Vendor.Nov01.RealZeros
import Vendor.Nov01.Ramanujan167
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.Summable
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.Defs
import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-!
# The scattering door (2026-11-01)
Tom: "this is it.. chase hard", "Riemann has gravity, we are squeezing the primes to the line".

ζ's zeros as resonances of the modular surface `SL₂(ℤ)\ℍ`. The Laplacian eigenvalue of `y^s` is
`λ = s(1 − s)` = the sealed `RH.Thesis.GraphCasimir.casimir`; the continuous spectrum starts at `λ = ¼`;
`ζ` enters only through the scattering matrix `φ(s) = Λ(2s − 1)/Λ(2s)`, which is the coefficient of
`y^{1−s}` in the constant term of the non-holomorphic Eisenstein series `E(z, s)`.

* §1 `phi`: `phi_one_sub` (`φ(1 − s) = φ(s)⁻¹`, unconditional), `phi_mul_one_sub_iff`, `phi_conj`,
  `norm_phi_critical` (`|φ(½ + it)| = 1`), `tendsto_phi_half` (`φ(½) = −1` as a limit), `isPole_phi_iff`
  (in `0 < Re s < ½`: pole ⟺ `ζ(2s) = 0`).
* §2 **`rh_iff_resonances_quarter`** (Mathlib's `RiemannHypothesis` ⟺ every resonance in the strip is on
  `Re s = ¼`), `isPole_phi_reflect` (`s ↦ ½ − s̄`), `rh_iff_resonances_re_le_quarter` (one-sided).
* §3 the three floors (`three_floors`), the RH parabola (`rh_iff_casimir_parabola`: `Re λ = 3/16 + 4(Im λ)²`).
* §4 `hypLap`, `hypLap_constantTerm`, `eisensteinE` (lattice sum), convergence, `eisensteinStar_eq_zeta_mul`,
  `integral_inv_sq_add_sq_cpow`, **`eisensteinE_constantTerm`** (`∫₀¹ E(x + iy, s) dx = y^s + φ(s)y^{1−s}`).
* §5 Lax–Phillips: `LaxPhillips.Z_add` (semigroup law), `eigen_re_nonpos`, `rh_iff_LP_vertical`,
  `rh_iff_LP_decay`.

Open (`sorry`): `hypLap_eisensteinE`, `laxPhillips_modular_exists`. Neither is on the RH path: the door
itself is proved, and it is an equivalence, not progress on RH (see NOTES.md).
-/

namespace RH.Paths.Scattering

open Complex Filter Topology Matrix
open RH.Thesis.GraphCasimir (casimir)

noncomputable section

/-! ## 0. Zero-free regions of Λ, and the strip -/

theorem Λ_ne_zero_of_one_le_re {s : ℂ} (hs : 1 ≤ s.re) : completedRiemannZeta s ≠ 0 := by
  have hs0 : s ≠ 0 := by rintro rfl; simp at hs; linarith
  have hΓ : Gammaℝ s ≠ 0 := Gammaℝ_ne_zero_of_re_pos (by linarith)
  intro h
  have := riemannZeta_ne_zero_of_one_le_re hs
  rw [riemannZeta_def_of_ne_zero hs0, h, zero_div] at this
  exact this rfl

theorem Λ_ne_zero_of_re_nonpos {s : ℂ} (hs : s.re ≤ 0) : completedRiemannZeta s ≠ 0 := by
  rw [← completedRiemannZeta_one_sub]
  exact Λ_ne_zero_of_one_le_re (by simp; linarith)

/-- In the open right half-plane, `ζ(s) = 0 ↔ Λ(s) = 0` (Γℝ has no zeros there). -/
theorem zeta_eq_zero_iff_Λ {s : ℂ} (hs : 0 < s.re) :
    riemannZeta s = 0 ↔ completedRiemannZeta s = 0 := by
  have hs0 : s ≠ 0 := by rintro rfl; simp at hs
  have hΓ : Gammaℝ s ≠ 0 := Gammaℝ_ne_zero_of_re_pos hs
  rw [riemannZeta_def_of_ne_zero hs0, div_eq_zero_iff]
  simp [hΓ]

/-- Every zero of ζ that is not trivial and not `1` lies in the open critical strip. -/
theorem zeta_zero_strip {ρ : ℂ} (hζ : riemannZeta ρ = 0) (htriv : ¬∃ n : ℕ, ρ = -2 * (n + 1))
    (h1 : ρ ≠ 1) : 0 < ρ.re ∧ ρ.re < 1 := by
  refine ⟨?_, ?_⟩
  · by_contra hle
    push Not at hle
    have hρ0 : ρ ≠ 0 := by rintro rfl; rw [riemannZeta_zero] at hζ; norm_num at hζ
    have hΓ : Gammaℝ ρ ≠ 0 := by
      rw [Ne, Gammaℝ_eq_zero_iff]
      rintro ⟨n, rfl⟩
      rcases n with _ | n
      · exact hρ0 (by simp)
      · exact htriv ⟨n, by push_cast; ring⟩
    have hΛ : completedRiemannZeta ρ = 0 := by
      rw [riemannZeta_def_of_ne_zero hρ0, div_eq_zero_iff] at hζ
      exact hζ.resolve_right hΓ
    exact Λ_ne_zero_of_re_nonpos hle hΛ
  · by_contra hle
    push Not at hle
    exact riemannZeta_ne_zero_of_one_le_re hle hζ

/-! ## 1. The scattering matrix `φ(s) = Λ(2s − 1)/Λ(2s)` -/

/-- **The scattering matrix of `SL₂(ℤ)\ℍ`** (one cusp, so a scalar): `φ(s) = Λ(2s − 1)/Λ(2s)`,
`Λ = completedRiemannZeta = π^{-s/2}Γ(s/2)ζ(s)`. Lean's `x/0 = 0` makes `φ` total; at the genuine poles
(`Λ(2s) = 0`, and `s = 1`) the Lean value is junk, which is why poles are defined analytically
(`IsPole`) and never read off the value. -/
def phi (s : ℂ) : ℂ := completedRiemannZeta (2 * s - 1) / completedRiemannZeta (2 * s)

/-- `f` has a pole at `s`: `‖f z‖ → ∞` as `z → s`, `z ≠ s`. Value-free, so junk values never matter. -/
def IsPole (f : ℂ → ℂ) (s : ℂ) : Prop := Tendsto (fun z => ‖f z‖) (𝓝[≠] s) atTop

/-- **(a) The scattering functional equation, unconditional form:** `φ(1 − s) = φ(s)⁻¹` for every `s`
(both sides are `Λ(2s)/Λ(2s − 1)`, by `Λ(1 − u) = Λ(u)` twice). -/
theorem phi_one_sub (s : ℂ) : phi (1 - s) = (phi s)⁻¹ := by
  unfold phi
  have e1 : 2 * (1 - s) - 1 = 1 - 2 * s := by ring
  have e2 : 2 * (1 - s) = 1 - (2 * s - 1) := by ring
  rw [e1, e2, completedRiemannZeta_one_sub, completedRiemannZeta_one_sub, inv_div]

/-- **(a) `φ(s)·φ(1 − s) = 1`, exactly where defined** (numerator and denominator both nonzero). -/
theorem phi_mul_one_sub_iff (s : ℂ) :
    phi s * phi (1 - s) = 1 ↔ completedRiemannZeta (2 * s - 1) ≠ 0 ∧ completedRiemannZeta (2 * s) ≠ 0 := by
  rw [phi_one_sub]
  constructor
  · intro h
    have hφ : phi s ≠ 0 := by rintro h0; rw [h0, zero_mul] at h; exact zero_ne_one h
    unfold phi at hφ
    exact ⟨fun h1 => hφ (by rw [h1, zero_div]), fun h2 => hφ (by rw [h2, div_zero])⟩
  · rintro ⟨h1, h2⟩
    exact mul_inv_cancel₀ (div_ne_zero h1 h2)

theorem phi_mul_one_sub {s : ℂ} (h1 : completedRiemannZeta (2 * s - 1) ≠ 0)
    (h2 : completedRiemannZeta (2 * s) ≠ 0) : phi s * phi (1 - s) = 1 :=
  (phi_mul_one_sub_iff s).mpr ⟨h1, h2⟩

/-- `φ` is real on the real axis and, generally, `φ(s̄) = conj φ(s)` (unit 24's sealed
`completedRiemannZeta_conj`, unconditional). -/
theorem phi_conj (s : ℂ) : phi (starRingEnd ℂ s) = starRingEnd ℂ (phi s) := by
  unfold phi
  rw [map_div₀, ← RH.Thesis.Xi.completedRiemannZeta_conj_vendored,
    ← RH.Thesis.Xi.completedRiemannZeta_conj_vendored]
  congr 2 <;> simp [map_sub, map_mul, map_ofNat]

theorem phi_ne_zero_of_re_eq_half {s : ℂ} (hs : s.re = 1 / 2) : phi s ≠ 0 := by
  unfold phi
  refine div_ne_zero (Λ_ne_zero_of_re_nonpos ?_) (Λ_ne_zero_of_one_le_re ?_) <;>
    simp [Complex.mul_re, hs]

/-- **(b) Unitarity on the line.** `‖φ(½ + it)‖ = 1`: on `Re s = ½`, `1 − s = s̄`, so
`conj φ(s) = φ(s̄) = φ(1 − s) = φ(s)⁻¹`. -/
theorem norm_phi_critical (t : ℝ) : ‖phi (1 / 2 + t * I)‖ = 1 := by
  set s : ℂ := 1 / 2 + t * I
  have hs : s.re = 1 / 2 := by simp [s]
  have hconj : (1 : ℂ) - s = starRingEnd ℂ s := by
    apply Complex.ext <;> simp [s]; norm_num
  have hne := phi_ne_zero_of_re_eq_half hs
  have key : starRingEnd ℂ (phi s) * phi s = 1 := by
    rw [← phi_conj, ← hconj, phi_one_sub, inv_mul_cancel₀ hne]
  have hn : ((Complex.normSq (phi s) : ℝ) : ℂ) = 1 := by
    rw [Complex.normSq_eq_conj_mul_self]; exact key
  have hn' : ‖phi s‖ ^ 2 = 1 := by
    rw [← Complex.normSq_eq_norm_sq]; exact_mod_cast hn
  nlinarith [norm_nonneg (phi s)]

theorem norm_phi_of_re_eq_half {s : ℂ} (hs : s.re = 1 / 2) : ‖phi s‖ = 1 := by
  have : s = 1 / 2 + (s.im : ℂ) * I := by
    apply Complex.ext <;> simp [hs]
  rw [this]; exact norm_phi_critical _

/-- **The true value at the centre is `φ(½) = −1`** (as a limit; Lean's raw `phi (1/2)` is the junk
quotient `Λ(0)/Λ(1) = 1`). Both `Λ(2s − 1)` and `Λ(2s)` have simple poles at `s = ½`, residues `∓`. -/
theorem tendsto_phi_half : Tendsto phi (𝓝[≠] (1 / 2)) (𝓝 (-1)) := by
  have hcont0 := differentiable_completedZeta₀.continuous
  set N : ℂ → ℂ := fun z => (2 * z - 1) * completedRiemannZeta₀ (2 * z - 1) - 1 - (2 * z - 1) / (2 - 2 * z)
  set D : ℂ → ℂ := fun z => (2 * z - 1) * completedRiemannZeta₀ (2 * z) - (2 * z - 1) / (2 * z) + 1
  have hN : Tendsto N (𝓝 (1 / 2)) (𝓝 (-1)) := by
    have : ContinuousAt N (1 / 2) := by
      apply ContinuousAt.sub
      · exact ((continuous_const.mul continuous_id).sub continuous_const |>.mul
          (hcont0.comp ((continuous_const.mul continuous_id).sub continuous_const))).continuousAt.sub
          continuousAt_const
      · exact ((continuous_const.mul continuous_id).sub continuous_const).continuousAt.div
          ((continuous_const.sub (continuous_const.mul continuous_id)).continuousAt) (by norm_num)
    have h := this.tendsto
    convert h using 2; simp [N]
  have hD : Tendsto D (𝓝 (1 / 2)) (𝓝 1) := by
    have : ContinuousAt D (1 / 2) := by
      apply ContinuousAt.add _ continuousAt_const
      apply ContinuousAt.sub
      · exact ((continuous_const.mul continuous_id).sub continuous_const |>.mul
          (hcont0.comp (continuous_const.mul continuous_id))).continuousAt
      · exact ((continuous_const.mul continuous_id).sub continuous_const).continuousAt.div
          ((continuous_const.mul continuous_id).continuousAt) (by norm_num)
    have h := this.tendsto
    convert h using 2; simp [D]
  have hq := (hN.mono_left (nhdsWithin_le_nhds (s := {(1 / 2 : ℂ)}ᶜ))).div
    (hD.mono_left (nhdsWithin_le_nhds (s := {(1 / 2 : ℂ)}ᶜ))) one_ne_zero
  rw [div_one] at hq
  refine hq.congr' ?_
  have hne0 : ∀ᶠ z in 𝓝 (1 / 2 : ℂ), z ≠ 0 ∧ z ≠ 1 :=
    (continuousAt_id.eventually_ne (by norm_num)).and (continuousAt_id.eventually_ne (by norm_num))
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hne0] with z hz ⟨hz0, hz1⟩
  have hz' : 2 * z - 1 ≠ 0 := by
    intro h; apply hz; simp only [Set.mem_singleton_iff]; linear_combination h / 2
  have h2z : 2 * z ≠ 0 := mul_ne_zero two_ne_zero hz0
  have h22z : 2 - 2 * z ≠ 0 := by
    intro h; apply hz1; linear_combination -h / 2
  have h12z : 1 - 2 * z ≠ 0 := by intro h; apply hz'; linear_combination -h
  have h12z' : 1 - (2 * z - 1) = 2 - 2 * z := by ring
  show N z / D z = phi z
  simp only [N, D, phi, completedRiemannZeta_eq, h12z']
  rw [← mul_div_mul_left (completedRiemannZeta₀ (2 * z - 1) - 1 / (2 * z - 1) - 1 / (2 - 2 * z)) _ hz']
  congr 1
  · field_simp
  · field_simp; ring

/-- `φ` is holomorphic on `Re s > ½`, `s ≠ 1`: there `Λ(2s) ≠ 0`. The only pole right of the line is
the residual pole at `s = 1` (the constant eigenfunction, `λ = 0`, the photon's Casimir). -/
theorem phi_differentiableAt_of_half_lt_re {s : ℂ} (hs : 1 / 2 < s.re) (hs1 : s ≠ 1) :
    DifferentiableAt ℂ phi s := by
  have hre2 : (2 * s).re = 2 * s.re := by simp [Complex.mul_re]
  have hre21 : (2 * s - 1).re = 2 * s.re - 1 := by simp [Complex.mul_re]
  have hnum : DifferentiableAt ℂ (fun z : ℂ => completedRiemannZeta (2 * z - 1)) s := by
    refine (differentiableAt_completedZeta ?_ ?_).comp s (by fun_prop)
    · intro h; have := congrArg Complex.re h; rw [hre21] at this; simp at this; linarith
    · intro h; apply hs1; linear_combination h / 2
  have hden : DifferentiableAt ℂ (fun z : ℂ => completedRiemannZeta (2 * z)) s := by
    refine (differentiableAt_completedZeta ?_ ?_).comp s (by fun_prop)
    · intro h; have := congrArg Complex.re h; rw [hre2] at this; simp at this; linarith
    · intro h; have := congrArg Complex.re h; rw [hre2] at this; simp at this; linarith
  exact hnum.div hden (Λ_ne_zero_of_one_le_re (by rw [hre2]; linarith))

/-! ## 1(c). The resonances -/

/-- The zeros of `z ↦ Λ(2z)` are isolated (via the entire `ξ`, which is not identically zero). -/
theorem Λ_two_mul_eventually_ne (s : ℂ) (hs0 : 2 * s ≠ 0) (hs1 : 2 * s ≠ 1) :
    ∀ᶠ z in 𝓝[≠] s, completedRiemannZeta (2 * z) ≠ 0 := by
  set g : ℂ → ℂ := fun z => RH.Thesis.Xi.xi (2 * z)
  have hg : Differentiable ℂ g := RH.Thesis.Xi.xi_differentiable_vendored.comp (by fun_prop)
  have hgan : AnalyticOnNhd ℂ g Set.univ := fun z _ => hg.analyticAt z
  have hg1 : g 1 ≠ 0 := by
    simp only [g, mul_one]
    rw [RH.Thesis.Xi.xi_eq_completed_vendored two_ne_zero (by norm_num)]
    exact mul_ne_zero (by norm_num) (Λ_ne_zero_of_one_le_re (by norm_num))
  have hev : ∀ᶠ z in 𝓝[≠] s, g z ≠ 0 := by
    rcases (hgan s trivial).eventually_eq_zero_or_eventually_ne_zero with h | h
    · exact absurd (hgan.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
        trivial h (Set.mem_univ 1)) hg1
    · exact h
  have hopen : ∀ᶠ z in 𝓝 s, 2 * z ≠ 0 ∧ 2 * z ≠ 1 := by
    have hc : Continuous fun z : ℂ => 2 * z := by fun_prop
    exact (hc.continuousAt.eventually_ne hs0).and (hc.continuousAt.eventually_ne hs1)
  filter_upwards [hev, nhdsWithin_le_nhds hopen] with z hz ⟨h0, h1⟩ hΛ
  apply hz
  simp only [g]
  rw [RH.Thesis.Xi.xi_eq_completed_vendored h0 h1, hΛ, mul_zero]

/-- **(c) The resonances.** In the strip `0 < Re s < ½`, `φ` has a pole at `s` exactly when
`ζ(2s) = 0`. So the resonances there are the points `s = ρ/2`, `ρ` a nontrivial zero. -/
theorem isPole_phi_iff {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 1 / 2) :
    IsPole phi s ↔ riemannZeta (2 * s) = 0 := by
  have hre2 : (2 * s).re = 2 * s.re := by simp [Complex.mul_re]
  have hre21 : (2 * s - 1).re = 2 * s.re - 1 := by simp [Complex.mul_re]
  have hs0 : 2 * s ≠ 0 := by intro h; have := congrArg Complex.re h; rw [hre2] at this; simp at this; linarith
  have hs1 : 2 * s ≠ 1 := by intro h; have := congrArg Complex.re h; rw [hre2] at this; simp at this; linarith
  have ht0 : 2 * s - 1 ≠ 0 := by
    intro h; have := congrArg Complex.re h; rw [hre21] at this; simp at this; linarith
  have ht1 : 2 * s - 1 ≠ 1 := by
    intro h; have := congrArg Complex.re h; rw [hre21] at this; simp at this; linarith
  have hnumc : ContinuousAt (fun z : ℂ => completedRiemannZeta (2 * z - 1)) s :=
    ((differentiableAt_completedZeta ht0 ht1).comp s (by fun_prop)).continuousAt
  have hdenc : ContinuousAt (fun z : ℂ => completedRiemannZeta (2 * z)) s :=
    ((differentiableAt_completedZeta hs0 hs1).comp s (by fun_prop)).continuousAt
  -- the numerator never vanishes here: `Λ(2s − 1) = Λ(2 − 2s)`, `Re(2 − 2s) > 1`
  have hnum : completedRiemannZeta (2 * s - 1) ≠ 0 := by
    rw [← completedRiemannZeta_one_sub]
    exact Λ_ne_zero_of_one_le_re (by simp [Complex.mul_re]; linarith)
  rw [zeta_eq_zero_iff_Λ (by rw [hre2]; linarith)]
  constructor
  · intro hpole
    by_contra hden
    have hc : ContinuousAt phi s := hnumc.div hdenc hden
    have ht : Tendsto (fun z => ‖phi z‖) (𝓝[≠] s) (𝓝 ‖phi s‖) :=
      (hc.norm.tendsto).mono_left nhdsWithin_le_nhds
    exact not_tendsto_atTop_of_tendsto_nhds ht hpole
  · intro hden
    have hN : Tendsto (fun z => ‖completedRiemannZeta (2 * z - 1)‖) (𝓝[≠] s)
        (𝓝 ‖completedRiemannZeta (2 * s - 1)‖) := hnumc.norm.tendsto.mono_left nhdsWithin_le_nhds
    have hD0 : Tendsto (fun z => ‖completedRiemannZeta (2 * z)‖) (𝓝[≠] s) (𝓝 0) := by
      have := hdenc.norm.tendsto.mono_left (nhdsWithin_le_nhds (s := {s}ᶜ))
      rwa [hden, norm_zero] at this
    have hD : Tendsto (fun z => ‖completedRiemannZeta (2 * z)‖) (𝓝[≠] s) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨hD0, ?_⟩
      filter_upwards [Λ_two_mul_eventually_ne s hs0 hs1] with z hz
      exact norm_pos_iff.mpr hz
    have hinv := tendsto_inv_nhdsGT_zero.comp hD
    have := Tendsto.pos_mul_atTop (norm_pos_iff.mpr hnum) hN hinv
    refine this.congr ?_
    intro z
    simp [phi, div_eq_mul_inv]

/-! ## 2. The door -/

/-- RH, halved: Mathlib's `RiemannHypothesis` ⟺ `ζ(2s) = 0` in `0 < Re s < ½` forces `Re s = ¼`. -/
theorem rh_iff_zeta_two_mul :
    RiemannHypothesis ↔ ∀ s : ℂ, 0 < s.re → s.re < 1 / 2 → riemannZeta (2 * s) = 0 → s.re = 1 / 4 := by
  constructor
  · intro hRH s h0 h1 hz
    have hre : (2 * s).re = 2 * s.re := by simp [Complex.mul_re]
    have := hRH (2 * s) hz
      (by rintro ⟨n, hn⟩; have := congrArg Complex.re hn; rw [hre] at this; simp at this
          have : (0 : ℝ) ≤ n := n.cast_nonneg; linarith)
      (by intro h; have := congrArg Complex.re h; rw [hre] at this; simp at this; linarith)
    rw [hre] at this; linarith
  · intro h ρ hζ htriv h1
    obtain ⟨hp, hl⟩ := zeta_zero_strip hζ htriv h1
    have hs : (ρ / 2).re = ρ.re / 2 := by simp
    have := h (ρ / 2) (by rw [hs]; linarith) (by rw [hs]; linarith) (by rw [mul_div_cancel₀ _ two_ne_zero]; exact hζ)
    rw [hs] at this; linarith

/-- **THE DOOR.** Mathlib's `RiemannHypothesis` ⟺ every resonance of the modular surface's scattering
matrix in the strip `0 < Re s < ½` lies on `Re s = ¼`. -/
theorem rh_iff_resonances_quarter :
    RiemannHypothesis ↔ ∀ s : ℂ, 0 < s.re → s.re < 1 / 2 → IsPole phi s → s.re = 1 / 4 := by
  rw [rh_iff_zeta_two_mul]
  refine forall_congr' fun s => imp_congr_right fun h0 => imp_congr_right fun h1 => ?_
  rw [isPole_phi_iff h0 h1]

/-- The resonance set is symmetric about `Re s = ¼`: `s ↦ ½ − s̄` (functional equation + conjugation). -/
theorem isPole_phi_reflect {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 1 / 2) (hs : IsPole phi s) :
    IsPole phi (1 / 2 - starRingEnd ℂ s) := by
  have hr : (1 / 2 - starRingEnd ℂ s).re = 1 / 2 - s.re := by simp
  rw [isPole_phi_iff (by rw [hr]; linarith) (by rw [hr]; linarith)]
  rw [isPole_phi_iff h0 h1] at hs
  have hre2 : (2 * s).re = 2 * s.re := by simp [Complex.mul_re]
  rw [zeta_eq_zero_iff_Λ (by rw [hre2]; linarith)] at hs
  rw [zeta_eq_zero_iff_Λ (by simp [Complex.mul_re]; linarith)]
  have e : 2 * (1 / 2 - starRingEnd ℂ s) = 1 - starRingEnd ℂ (2 * s) := by
    simp [map_mul, map_ofNat]; ring
  rw [e, completedRiemannZeta_one_sub, RH.Thesis.Xi.completedRiemannZeta_conj_vendored, hs, map_zero]

/-- **One-sided door (decay-rate form).** Because the resonances come in pairs `s, ½ − s̄`, RH is
equivalent to the half-plane bound `Re s ≤ ¼` alone. In Lax–Phillips language (§5): every eigenmode of
the cut-off wave group decays at least like `e^{-t/4}`. -/
theorem rh_iff_resonances_re_le_quarter :
    RiemannHypothesis ↔ ∀ s : ℂ, 0 < s.re → s.re < 1 / 2 → IsPole phi s → s.re ≤ 1 / 4 := by
  rw [rh_iff_resonances_quarter]
  constructor
  · intro h s h0 h1 hs; exact (h s h0 h1 hs).le
  · intro h s h0 h1 hs
    have hr : (1 / 2 - starRingEnd ℂ s).re = 1 / 2 - s.re := by simp
    have := h _ (by rw [hr]; linarith) (by rw [hr]; linarith) (isPole_phi_reflect h0 h1 hs)
    rw [hr] at this
    linarith [h s h0 h1 hs]

/-- Resonances are never real: `ζ` has no zeros on `(0, 1)` (the sealed `RealZeros`). -/
theorem resonance_im_ne_zero {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 1 / 2) (hs : IsPole phi s) :
    s.im ≠ 0 := by
  rw [isPole_phi_iff h0 h1] at hs
  have hre2 : (2 * s).re = 2 * s.re := by simp [Complex.mul_re]
  have hξ : RH.Thesis.Xi.xi (2 * s) = 0 :=
    (RH.Thesis.Xi.xi_zero_iff_vendored _).mpr ⟨hs, by rw [hre2]; linarith, by rw [hre2]; linarith⟩
  have := RH.Thesis.xiZero_im_ne_zero_vendored hξ
  intro h; apply this; simp [Complex.mul_im, h]

/-! ## 3. The Casimir: three floors, one `¼`

On `SL₂(ℤ)\ℍ` the Laplacian eigenvalue of `y^s` (and of `E(·, s)`) is `λ = s(1 − s) = casimir s`
(`hypLap_im_cpow` in §4 proves this for `y^s` and `y^{1−s}` against an explicit `Δ = −y²(∂ₓ² + ∂ᵧ²)`).

* **modular floor** — continuous spectrum `E(·, ½ + it)`: `λ = casimir(½ + it) = ¼ + t² ≥ ¼`, and there
  `|φ| = 1` (`modular_floor`).
* **archimedean floor** — the throat/oscillator Casimir `A†A = −∂²_w + ¼` has symbol `τ² + ¼`
  = `casimir(½ + iτ)` (`archimedean_floor`, the same sealed `casimir_critical_line`).
* **graph floor** — every photon-free Ihara root `u = 2^{-s}` of `B₂(167)` has `C(s)` real and `≥ ¼`
  (`graph_floor_167`, from the sealed Ramanujan certificate). The photon itself sits at `C = 0`,
  which on the modular surface is the constant function: the residual pole of `φ` at `s = 1`.

The resonances `s = ρ/2` sit *below and off* the floor: `casimir(ρ/2) = (casimir ρ + ρ)/4`; under RH
`λ = 3/16 + γ²/4 + iγ/4`, i.e. on the parabola `Re λ = 3/16 + 4 (Im λ)²` whose vertex `3/16` is `1/16`
under the floor; an off-line zero `β + iγ` sits on `Re λ = (β/2)(1 − β/2) + (Im λ)²/(1 − β)²` instead
(`casimir_resonance_parabola`, `casimir_parabola_iff`). Never on the real axis (`resonance_im_ne_zero`).
-/

theorem casimir_re' (s : ℂ) : (casimir s).re = s.re - s.re ^ 2 + s.im ^ 2 := by
  simp [casimir, Complex.mul_re]; ring

theorem casimir_im' (s : ℂ) : (casimir s).im = s.im * (1 - 2 * s.re) := by
  simp [casimir, Complex.mul_im]; ring

theorem casimir_one_sub (s : ℂ) : casimir (1 - s) = casimir s := by simp [casimir]; ring

/-- `4·C(s) = C(2s) + 2s`; at a resonance, `C(ρ/2) = (C(ρ) + ρ)/4`. -/
theorem casimir_half (ρ : ℂ) : casimir (ρ / 2) = (casimir ρ + ρ) / 4 := by
  simp [casimir]; ring

/-- The modular floor: on the continuous spectrum, `λ = ¼ + t²` and `|φ| = 1`. -/
theorem modular_floor (t : ℝ) :
    casimir (1 / 2 + t * I) = ((1 / 4 + t ^ 2 : ℝ) : ℂ) ∧ ‖phi (1 / 2 + t * I)‖ = 1 :=
  ⟨RH.Thesis.GraphCasimir.casimir_critical_line t, norm_phi_critical t⟩

/-- The archimedean floor: the oscillator symbol `τ² + ¼` is `casimir(½ + iτ)`. -/
theorem archimedean_floor (τ : ℝ) : ((τ ^ 2 + 1 / 4 : ℝ) : ℂ) = casimir (1 / 2 + τ * I) := by
  rw [RH.Thesis.GraphCasimir.casimir_critical_line]; push_cast; ring

theorem casimir_floor_iff' (s : ℂ) :
    ((casimir s).im = 0 ∧ 1 / 4 ≤ (casimir s).re) ↔ s.re = 1 / 2 := by
  rw [casimir_re', casimir_im']
  constructor
  · rintro ⟨him, hre⟩
    rcases mul_eq_zero.mp him with h | h
    · rw [h] at hre; nlinarith [sq_nonneg (s.re - 1 / 2)]
    · linarith
  · intro h
    exact ⟨by rw [h]; ring, by rw [h]; nlinarith [sq_nonneg s.im]⟩

theorem re_half_of_normSq (s : ℂ) (h : Complex.normSq ((2 : ℂ) ^ (-s)) = 1 / 2) : s.re = 1 / 2 := by
  rw [Complex.normSq_eq_norm_sq] at h
  have h2 : ‖(2 : ℂ) ^ (-s)‖ = (2 : ℝ) ^ (-s).re := by
    have := Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num : (0 : ℝ) < 2) (-s)
    simpa using this
  rw [h2, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)] at h
  have h3 : (2 : ℝ) ^ ((-s).re * ((2 : ℕ) : ℝ)) = (2 : ℝ) ^ (-1 : ℝ) := by
    rw [h]; norm_num
  rw [Real.rpow_right_inj (by norm_num) (by norm_num)] at h3
  simp at h3
  linarith

/-- The graph floor at 167 (sealed Ramanujan certificate). -/
theorem graph_floor_167 (v : Fin 15 → ℝ) (lam : ℝ)
    (hv : RH.Thesis.Ramanujan167.brandt167.map (Int.cast : ℤ → ℝ) *ᵥ v = lam • v)
    (hperp : (fun i => (RH.Thesis.Ramanujan167.mass167 i : ℝ)) ⬝ᵥ v = 0) (hne : v ≠ 0) (s : ℂ)
    (hs : 2 * ((2 : ℂ) ^ (-s)) ^ 2 - lam * (2 : ℂ) ^ (-s) + 1 = 0) :
    (casimir s).im = 0 ∧ 1 / 4 ≤ (casimir s).re :=
  (casimir_floor_iff' s).mpr (re_half_of_normSq s
    (RH.Thesis.Ramanujan167.brandt167_ihara_rh_vendored v lam hv hperp hne _ hs))

/-- **Three floors, one `casimir`, one `¼`.** -/
theorem three_floors :
    (∀ t : ℝ, (casimir (1 / 2 + t * I)).im = 0 ∧ 1 / 4 ≤ (casimir (1 / 2 + t * I)).re ∧
        ‖phi (1 / 2 + t * I)‖ = 1) ∧
    (∀ τ : ℝ, ((τ ^ 2 + 1 / 4 : ℝ) : ℂ) = casimir (1 / 2 + τ * I)) ∧
    (∀ (v : Fin 15 → ℝ) (lam : ℝ),
      RH.Thesis.Ramanujan167.brandt167.map (Int.cast : ℤ → ℝ) *ᵥ v = lam • v →
      (fun i => (RH.Thesis.Ramanujan167.mass167 i : ℝ)) ⬝ᵥ v = 0 → v ≠ 0 → ∀ s : ℂ,
      2 * ((2 : ℂ) ^ (-s)) ^ 2 - lam * (2 : ℂ) ^ (-s) + 1 = 0 →
      (casimir s).im = 0 ∧ 1 / 4 ≤ (casimir s).re) := by
  refine ⟨fun t => ?_, archimedean_floor, graph_floor_167⟩
  have h := (casimir_floor_iff' (1 / 2 + t * I)).mpr (by simp)
  exact ⟨h.1, h.2, norm_phi_critical t⟩

/-- Where a point with `Re s ≠ ½` sits in the Casimir plane: on the parabola
`Re λ = σ(1 − σ) + (Im λ)²/(1 − 2σ)²`, vertex `σ(1 − σ) < ¼`. -/
theorem casimir_resonance_parabola (s : ℂ) (hs : s.re ≠ 1 / 2) :
    (casimir s).re = s.re * (1 - s.re) + (casimir s).im ^ 2 / (1 - 2 * s.re) ^ 2 := by
  have h : (1 - 2 * s.re) ≠ 0 := by intro h; apply hs; linarith
  rw [casimir_re', casimir_im']
  have e : (s.im * (1 - 2 * s.re)) ^ 2 / (1 - 2 * s.re) ^ 2 = s.im ^ 2 := by
    rw [mul_pow, mul_div_assoc, div_self (pow_ne_zero 2 h), mul_one]
  rw [e]; ring

/-- **The RH parabola.** In `Re s < ½`: `C(s)` lies on `Re λ = 3/16 + 4(Im λ)²` iff `Re s = ¼`. -/
theorem casimir_parabola_iff {s : ℂ} (hs : s.re < 1 / 2) :
    (casimir s).re = 3 / 16 + 4 * (casimir s).im ^ 2 ↔ s.re = 1 / 4 := by
  rw [casimir_re', casimir_im']
  constructor
  · intro h
    have key : (1 - 4 * (1 - 2 * s.re) ^ 2) * (1 / 16 + s.im ^ 2) = 0 := by linear_combination h
    have hpos : 0 < 1 / 16 + s.im ^ 2 := by positivity
    have h2 : 1 - 4 * (1 - 2 * s.re) ^ 2 = 0 := by
      rcases mul_eq_zero.mp key with h | h
      · exact h
      · linarith
    have h3 : (1 - 2 * (1 - 2 * s.re)) * (1 + 2 * (1 - 2 * s.re)) = 0 := by linear_combination h2
    rcases mul_eq_zero.mp h3 with h | h
    · linarith
    · linarith
  · intro h; rw [h]; ring

/-- **The door in the Casimir plane.** RH ⟺ every resonance's Laplace eigenvalue `λ = s(1 − s)`
lies on the parabola `Re λ = 3/16 + 4(Im λ)²`. -/
theorem rh_iff_casimir_parabola :
    RiemannHypothesis ↔ ∀ s : ℂ, 0 < s.re → s.re < 1 / 2 → IsPole phi s →
      (casimir s).re = 3 / 16 + 4 * (casimir s).im ^ 2 := by
  rw [rh_iff_resonances_quarter]
  refine forall_congr' fun s => imp_congr_right fun _ => imp_congr_right fun h1 => ?_
  rw [casimir_parabola_iff h1]

/-- Under RH the resonance `ρ/2`, `ρ = ½ + iγ`, has `λ = 3/16 + γ²/4 + iγ/4`. -/
theorem casimir_resonance_on_line (γ : ℝ) :
    casimir ((1 / 2 + γ * I) / 2) = (3 / 16 + γ ^ 2 / 4 : ℝ) + (γ / 4 : ℝ) * I := by
  apply Complex.ext <;> simp [casimir, Complex.mul_re, Complex.mul_im, -Complex.ofReal_pow] <;> ring

/-! ## 4. The Eisenstein series `E(z, s)` and its constant term

Mathlib has the *holomorphic* Eisenstein series (`eisensteinSeries`, weight `k ∈ ℤ`, `eisSummand`) and the
lattice bounds behind them (`EisensteinSeries.summand_bound`, `summable_one_div_norm_rpow`), but no
non-holomorphic (real-analytic, Maaß) Eisenstein series, no hyperbolic Laplacian, and no constant-term
computation. Below: an explicit `Δ = −y²(∂ₓ² + ∂ᵧ²)` (`hypLap`), the proof that `y^s + c·y^{1−s}` is a
`Δ`-eigenfunction with eigenvalue `casimir s` (so the constant term carries the Casimir), the lattice-sum
definition of `E(z, s)` with its convergence for `Re s > 1` (proved from Mathlib's bounds), the classical
form of `φ`, and — all proved — the gcd decomposition `E* = ζ(2s)E` (i), the archimedean integral
`∫(x² + y²)^{-s} = √π Γ(s − ½)/Γ(s) y^{1−2s}` (ii), the row unfolding and the `ℤ²` swap (iii), assembled into
the constant term `∫₀¹ E(x + iy, s) dx = y^s + φ(s)y^{1−s}` (`eisensteinE_constantTerm`). -/

/-- The hyperbolic Laplacian `Δ F = −y²(∂ₓ²F + ∂ᵧ²F)` at `z = x + iy`, on `F : ℂ → ℂ` (partial derivatives
taken along real lines). Sign convention: `Δ ≥ 0`, continuous spectrum `[¼, ∞)`. -/
def hypLap (F : ℂ → ℂ) (z : ℂ) : ℂ :=
  -((z.im : ℂ) ^ 2) * (deriv (fun x : ℝ => deriv (fun x' : ℝ => F (x' + z.im * I)) x) z.re +
    deriv (fun y : ℝ => deriv (fun y' : ℝ => F (z.re + y' * I)) y) z.im)

theorem hasDerivAt_ofReal_cpow' (s : ℂ) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun t : ℝ => (t : ℂ) ^ s) (s * (y : ℂ) ^ (s - 1)) y := by
  have h := (hasDerivAt_id (y : ℂ)).cpow_const (c := s) (by simpa using Complex.ofReal_mem_slitPlane.mpr hy)
  simpa using h.comp_ofReal

theorem deriv_ofReal_cpow_eventually (s : ℂ) {y : ℝ} (hy : 0 < y) :
    deriv (fun t : ℝ => (t : ℂ) ^ s) =ᶠ[𝓝 y] fun t => s * (t : ℂ) ^ (s - 1) := by
  filter_upwards [lt_mem_nhds hy] with t ht
  exact (hasDerivAt_ofReal_cpow' s ht).deriv

/-- **The constant term is a Casimir eigenfunction.** For `y > 0`,
`Δ(a·y^s + b·y^{1−s}) = casimir s · (a·y^s + b·y^{1−s})`. -/
theorem hypLap_constantTerm (s a b : ℂ) {z : ℂ} (hz : 0 < z.im) :
    hypLap (fun w => a * (w.im : ℂ) ^ s + b * (w.im : ℂ) ^ (1 - s)) z =
      casimir s * (a * (z.im : ℂ) ^ s + b * (z.im : ℂ) ^ (1 - s)) := by
  set y := z.im
  have hx : (fun x : ℝ => deriv (fun x' : ℝ =>
      a * (((x' : ℂ) + y * I).im : ℂ) ^ s + b * (((x' : ℂ) + y * I).im : ℂ) ^ (1 - s)) x) = fun _ => 0 := by
    funext x; simp
  have hyf : (fun y' : ℝ => a * (((z.re : ℂ) + y' * I).im : ℂ) ^ s + b * (((z.re : ℂ) + y' * I).im : ℂ) ^ (1 - s))
      = fun t : ℝ => a * (t : ℂ) ^ s + b * (t : ℂ) ^ (1 - s) := by
    funext t; simp
  have hd1 : deriv (fun t : ℝ => a * (t : ℂ) ^ s + b * (t : ℂ) ^ (1 - s)) =ᶠ[𝓝 y]
      fun t => a * (s * (t : ℂ) ^ (s - 1)) + b * ((1 - s) * (t : ℂ) ^ (1 - s - 1)) := by
    filter_upwards [lt_mem_nhds hz] with t ht
    exact (((hasDerivAt_ofReal_cpow' s ht).const_mul a).add
      ((hasDerivAt_ofReal_cpow' (1 - s) ht).const_mul b)).deriv
  have hd2 : HasDerivAt (fun t : ℝ => a * (s * (t : ℂ) ^ (s - 1)) + b * ((1 - s) * (t : ℂ) ^ (1 - s - 1)))
      (a * (s * ((s - 1) * (y : ℂ) ^ (s - 1 - 1))) + b * ((1 - s) * ((1 - s - 1) * (y : ℂ) ^ (1 - s - 1 - 1)))) y :=
    (((hasDerivAt_ofReal_cpow' (s - 1) hz).const_mul s).const_mul a).add
      (((hasDerivAt_ofReal_cpow' (1 - s - 1) hz).const_mul (1 - s)).const_mul b)
  unfold hypLap
  rw [hx, hyf, hd1.deriv_eq, hd2.deriv, deriv_const]
  have hy0 : (y : ℂ) ≠ 0 := by exact_mod_cast hz.ne'
  have e1 : (y : ℂ) ^ (s - 1 - 1) = (y : ℂ) ^ s / (y : ℂ) ^ 2 := by
    rw [show s - 1 - 1 = s - (2 : ℕ) by push_cast; ring, Complex.cpow_sub _ _ hy0, Complex.cpow_natCast]
  have e2 : (y : ℂ) ^ (1 - s - 1 - 1) = (y : ℂ) ^ (1 - s) / (y : ℂ) ^ 2 := by
    rw [show 1 - s - 1 - 1 = (1 - s) - (2 : ℕ) by push_cast; ring, Complex.cpow_sub _ _ hy0, Complex.cpow_natCast]
  rw [e1, e2]
  unfold casimir
  field_simp
  ring

/-- The lattice summand `Im(γz)^s = (y/|cz + d|²)^s` for the bottom row `v = (c, d)`. -/
def eisSummandS (s z : ℂ) (v : Fin 2 → ℤ) : ℂ :=
  ((z.im / Complex.normSq ((v 0 : ℂ) * z + v 1) : ℝ) : ℂ) ^ s

/-- **The non-holomorphic Eisenstein series of `SL₂(ℤ)`**, as the lattice sum
`E(z, s) = Σ_{Γ∞\Γ} Im(γz)^s = ½ Σ_{gcd(c,d)=1} y^s/|cz + d|^{2s}` (convergent for `Re s > 1`). -/
def eisensteinE (s z : ℂ) : ℂ := (1 / 2) * ∑' v : EisensteinSeries.gammaSet 1 1 0, eisSummandS s z v

/-- The completed series over all nonzero lattice vectors, `E*(z, s) = ½ Σ_{(m,n)≠0} y^s/|mz + n|^{2s}`
(the `v = 0` term is `0^s = 0`). -/
def eisensteinStar (s z : ℂ) : ℂ := (1 / 2) * ∑' v : Fin 2 → ℤ, eisSummandS s z v

theorem norm_eisSummandS_le {s : ℂ} (hs : 1 < s.re) (z : UpperHalfPlane) (v : Fin 2 → ℤ) :
    ‖eisSummandS s z v‖ ≤
      z.im ^ s.re * (EisensteinSeries.r z ^ (-(2 * s.re)) * ‖v‖ ^ (-(2 * s.re))) := by
  have hb := EisensteinSeries.summand_bound z (k := 2 * s.re) (by linarith) v
  have hyp : 0 < z.im := z.im_pos
  unfold eisSummandS
  set w : ℂ := (v 0 : ℂ) * (z : ℂ) + v 1
  by_cases hw : w = 0
  · have hs0 : s ≠ 0 := by rintro rfl; simp at hs; linarith
    rw [hw]; simp [Complex.zero_cpow hs0]
    exact mul_nonneg (Real.rpow_nonneg hyp.le _) (mul_nonneg (Real.rpow_nonneg (EisensteinSeries.r_pos z).le _) (Real.rpow_nonneg (norm_nonneg _) _))
  · have hn : 0 < Complex.normSq w := Complex.normSq_pos.mpr hw
    have hr : 0 < (z : ℂ).im / Complex.normSq w := div_pos (by simpa using hyp) hn
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hr, Real.div_rpow (by simpa using hyp.le) hn.le,
      Complex.normSq_eq_norm_sq, ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _), div_eq_mul_inv,
      ← Real.rpow_neg (norm_nonneg _)]
    simp only [UpperHalfPlane.coe_im, Nat.cast_ofNat]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [show -((2 : ℝ) * s.re) = -(2 * s.re) by ring]
    exact hb

/-- **Convergence for `Re s > 1`** (from Mathlib's `summand_bound` and `summable_one_div_norm_rpow`). -/
theorem summable_eisSummandS {s : ℂ} (hs : 1 < s.re) (z : UpperHalfPlane) :
    Summable (eisSummandS s z) :=
  Summable.of_norm_bounded
    (((EisensteinSeries.summable_one_div_norm_rpow (k := 2 * s.re) (by linarith)).mul_left
      (EisensteinSeries.r z ^ (-(2 * s.re)))).mul_left (z.im ^ s.re))
    (norm_eisSummandS_le hs z)

theorem summable_eisensteinE {s : ℂ} (hs : 1 < s.re) (z : UpperHalfPlane) :
    Summable fun v : EisensteinSeries.gammaSet 1 1 0 => eisSummandS s z v :=
  (summable_eisSummandS hs z).subtype _

/-- **The classical form of the scattering matrix**, `Re s > 1`:
`φ(s) = √π · Γ(s − ½) ζ(2s − 1) / (Γ(s) ζ(2s))` — exactly what the unfolding of the constant term produces. -/
theorem phi_eq_classical {s : ℂ} (hs : 1 < s.re) :
    phi s = (Real.pi : ℂ) ^ (1 / 2 : ℂ) * Complex.Gamma (s - 1 / 2) * riemannZeta (2 * s - 1) /
      (Complex.Gamma s * riemannZeta (2 * s)) := by
  have hre2 : (2 * s).re = 2 * s.re := by simp [Complex.mul_re]
  have hre21 : (2 * s - 1).re = 2 * s.re - 1 := by simp [Complex.mul_re]
  have h0 : 2 * s ≠ 0 := by intro h; have := congrArg Complex.re h; rw [hre2] at this; simp at this; linarith
  have h1 : 2 * s - 1 ≠ 0 := by
    intro h; have := congrArg Complex.re h; rw [hre21] at this; simp at this; linarith
  have hΓ0 : Gammaℝ (2 * s) ≠ 0 := Gammaℝ_ne_zero_of_re_pos (by rw [hre2]; linarith)
  have hΓ1 : Gammaℝ (2 * s - 1) ≠ 0 := Gammaℝ_ne_zero_of_re_pos (by rw [hre21]; linarith)
  have hζ : riemannZeta (2 * s) ≠ 0 := riemannZeta_ne_zero_of_one_le_re (by rw [hre2]; linarith)
  have hG : Complex.Gamma s ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by linarith)
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  unfold phi
  rw [show completedRiemannZeta (2 * s - 1) = riemannZeta (2 * s - 1) * Gammaℝ (2 * s - 1) by
        rw [riemannZeta_def_of_ne_zero h1, div_mul_cancel₀ _ hΓ1],
      show completedRiemannZeta (2 * s) = riemannZeta (2 * s) * Gammaℝ (2 * s) by
        rw [riemannZeta_def_of_ne_zero h0, div_mul_cancel₀ _ hΓ0]]
  rw [Gammaℝ_def, Gammaℝ_def, show (2 * s - 1) / 2 = s - 1 / 2 by ring,
    show (2 * s) / 2 = s by ring]
  have hpow : (Real.pi : ℂ) ^ (-(2 * s - 1) / 2) = (Real.pi : ℂ) ^ (1 / 2 : ℂ) * (Real.pi : ℂ) ^ (-(2 * s) / 2) := by
    rw [← Complex.cpow_add _ _ hπ]; congr 1; ring
  rw [hpow]
  have hp : (Real.pi : ℂ) ^ (-(2 * s) / 2) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hπ)
  field_simp

/-- Scaling: for `v ∈ gammaSet 1 n 0` (gcd `n`), `Im(·)^s` of `v` is `n^{-2s}` times that of `v/n`. -/
theorem eisSummandS_gammaSet {s : ℂ} (hs : s ≠ 0) {z : ℂ} (hz : 0 ≤ z.im) {n : ℕ}
    (v : EisensteinSeries.gammaSet 1 n 0) :
    eisSummandS s z v = 1 / (n : ℂ) ^ (2 * s) * eisSummandS s z (EisensteinSeries.divIntMap n v.1) := by
  set w := EisensteinSeries.divIntMap n v.1
  have hv : (v : Fin 2 → ℤ) = n • w := EisensteinSeries.gammaSet_eq_gcd_mul_divIntMap v.2
  rw [hv]
  rcases eq_or_ne n 0 with rfl | hn
  · have h2s : (2 : ℂ) * s ≠ 0 := mul_ne_zero two_ne_zero hs
    simp [eisSummandS, Complex.zero_cpow hs, Complex.zero_cpow h2s]
  · unfold eisSummandS
    have hq : Complex.normSq ((((n • w) 0 : ℤ) : ℂ) * z + (((n • w) 1 : ℤ) : ℂ)) =
        (n : ℝ) ^ 2 * Complex.normSq (((w 0 : ℤ) : ℂ) * z + ((w 1 : ℤ) : ℂ)) := by
      have : (((n • w) 0 : ℤ) : ℂ) * z + (((n • w) 1 : ℤ) : ℂ) =
          (n : ℂ) * (((w 0 : ℤ) : ℂ) * z + ((w 1 : ℤ) : ℂ)) := by
        simp only [Pi.smul_apply, nsmul_eq_mul]; push_cast; ring
      rw [this, Complex.normSq_mul, Complex.normSq_natCast, sq]
    rw [hq]
    have hn' : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
    have e : z.im / ((n : ℝ) ^ 2 * Complex.normSq (((w 0 : ℤ) : ℂ) * z + ((w 1 : ℤ) : ℂ))) =
        ((n : ℝ) ^ 2)⁻¹ * (z.im / Complex.normSq (((w 0 : ℤ) : ℂ) * z + ((w 1 : ℤ) : ℂ))) := by
      rw [mul_comm ((n : ℝ) ^ 2), div_mul_eq_div_div, div_eq_mul_inv _ ((n : ℝ) ^ 2), mul_comm]
    rw [e, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg (inv_nonneg.mpr hn'.le)
      (div_nonneg hz (Complex.normSq_nonneg _))]
    congr 1
    rw [Complex.ofReal_inv, Complex.inv_cpow _ _ (by
      rw [Complex.arg_ofReal_of_nonneg hn'.le]; exact (Real.pi_pos.ne))]
    rw [one_div, show (((n : ℝ) ^ 2 : ℝ) : ℂ) = (n : ℂ) ^ (2 : ℕ) by push_cast; ring,
      ← Complex.natCast_cpow_natCast_mul n 2 s]
    push_cast; rfl

/-- **Sub-lemma (i) of the constant term, proved: `E*(z, s) = ζ(2s)·E(z, s)`, `Re s > 1`** (the gcd
decomposition, following Mathlib's holomorphic `tsum_eisSummand_eq_riemannZeta_mul_eisensteinSeries`). -/
theorem eisensteinStar_eq_zeta_mul {s : ℂ} (hs : 1 < s.re) (z : UpperHalfPlane) :
    eisensteinStar s z = riemannZeta (2 * s) * eisensteinE s z := by
  have hs0 : s ≠ 0 := by rintro rfl; simp at hs; linarith
  have hz : 0 ≤ (z : ℂ).im := z.im_pos.le
  have hnorm : Summable fun v => ‖eisSummandS s z v‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (norm_eisSummandS_le hs z)
      (((EisensteinSeries.summable_one_div_norm_rpow (k := 2 * s.re) (by linarith)).mul_left
        (EisensteinSeries.r z ^ (-(2 * s.re)))).mul_left (z.im ^ s.re))
  have h2s : 1 < (2 * s).re := by simp [Complex.mul_re]; linarith
  have hζn : Summable fun n : ℕ => ‖1 / (n : ℂ) ^ (2 * s)‖ := by
    simpa using (Complex.summable_one_div_nat_cpow.mpr h2s).norm
  unfold eisensteinStar eisensteinE
  rw [mul_left_comm]
  congr 1
  rw [← EisensteinSeries.gammaSetDivGcdSigmaEquiv.symm.tsum_eq]
  simp_rw [EisensteinSeries.gammaSetDivGcdSigmaEquiv_symm_eq]
  rw [Summable.tsum_sigma ?hsumm, zeta_eq_tsum_one_div_nat_cpow h2s,
    tsum_mul_tsum_of_summable_norm hζn (hnorm.subtype _)]
  case hsumm =>
    exact (EisensteinSeries.gammaSetDivGcdSigmaEquiv.symm.summable_iff.mpr hnorm.of_norm).congr
      (by simp)
  rw [Summable.tsum_prod' ?h₁ fun b => ?h₂]
  case h₁ =>
    exact summable_mul_of_summable_norm (f := fun n : ℕ => 1 / (n : ℂ) ^ (2 * s))
      (g := fun v : EisensteinSeries.gammaSet 1 1 0 => eisSummandS s z v) hζn (hnorm.subtype _)
  case h₂ =>
    exact (hnorm.subtype (EisensteinSeries.gammaSet 1 1 0)).of_norm.mul_left (1 / (b : ℂ) ^ (2 * s))
  refine tsum_congr fun b => ?_
  rw [tsum_congr fun v : EisensteinSeries.gammaSet 1 b 0 => eisSummandS_gammaSet hs0 hz v]
  rcases eq_or_ne b 0 with rfl | hb
  · have h2s0 : (2 : ℂ) * s ≠ 0 := mul_ne_zero two_ne_zero hs0
    simp [Complex.zero_cpow h2s0]
  · have : NeZero b := ⟨hb⟩
    dsimp only
    rw [tsum_mul_left, tsum_mul_left]
    congr 1
    exact (EisensteinSeries.gammaSetDivGcdEquiv b).tsum_eq
      (fun v : EisensteinSeries.gammaSet 1 1 0 => eisSummandS s z v)

/-- The Gamma–Fubini kernel `t^{s−1} e^{−t(x² + y²)}`. -/
def archKernel (s : ℂ) (y t x : ℝ) : ℂ :=
  (t : ℂ) ^ (s - 1) * Complex.exp (-(((x ^ 2 + y ^ 2 : ℝ) : ℂ) * t))

theorem archKernel_eq (s : ℂ) (y t x : ℝ) :
    archKernel s y t x = (t : ℂ) ^ (s - 1) * Complex.exp (-((y ^ 2 : ℝ) * t)) *
      ((Real.exp (-t * x ^ 2) : ℝ) : ℂ) := by
  unfold archKernel
  rw [mul_assoc, Complex.ofReal_exp, ← Complex.exp_add]
  congr 2
  push_cast; ring

theorem norm_archKernel (s : ℂ) (y : ℝ) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    ‖archKernel s y t x‖ = t ^ (s.re - 1) * Real.exp (-(y ^ 2) * t) * Real.exp (-t * x ^ 2) := by
  rw [archKernel_eq, norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht, Complex.norm_exp,
    Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  congr 2; simp [Complex.mul_re, -Complex.ofReal_pow]

theorem integral_archKernel_x (s : ℂ) (y : ℝ) {t : ℝ} (_ht : 0 < t) :
    ∫ x : ℝ, archKernel s y t x =
      (t : ℂ) ^ (s - 1) * Complex.exp (-((y ^ 2 : ℝ) * t)) * ((Real.sqrt (Real.pi / t) : ℝ) : ℂ) := by
  simp_rw [archKernel_eq]
  rw [MeasureTheory.integral_const_mul, integral_complex_ofReal, integral_gaussian]

theorem integral_archKernel_t {s : ℂ} (hs : 0 < s.re) (y : ℝ) (hy : 0 < y) (x : ℝ) :
    ∫ t in Set.Ioi 0, archKernel s y t x =
      (1 / ((x ^ 2 + y ^ 2 : ℝ) : ℂ)) ^ s * Complex.Gamma s := by
  have := Complex.integral_cpow_mul_exp_neg_mul_Ioi (a := s) (r := x ^ 2 + y ^ 2) hs (by positivity)
  simpa [archKernel] using this

/-- The `x`-integral of `‖kernel‖` is `√π t^{σ − 3/2} e^{−y² t}`. -/
theorem integral_norm_archKernel_x (s : ℂ) (y : ℝ) {t : ℝ} (ht : 0 < t) :
    ∫ x : ℝ, ‖archKernel s y t x‖ =
      Real.sqrt Real.pi * (t ^ (s.re - 3 / 2) * Real.exp (-(y ^ 2) * t)) := by
  simp_rw [norm_archKernel s y ht]
  rw [MeasureTheory.integral_const_mul, integral_gaussian, Real.sqrt_div' _ ht.le,
    Real.sqrt_eq_rpow t]
  have : t ^ (s.re - 3 / 2) = t ^ (s.re - 1) / t ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_sub ht]; congr 1; ring
  rw [this]; ring

theorem integrable_archKernel {s : ℂ} (hs : 1 / 2 < s.re) {y : ℝ} (hy : 0 < y) :
    MeasureTheory.Integrable (Function.uncurry (archKernel s y))
      ((MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ))).prod MeasureTheory.volume) := by
  have hmeas : Measurable (Function.uncurry (archKernel s y)) := by
    unfold archKernel Function.uncurry; fun_prop
  rw [MeasureTheory.integrable_prod_iff hmeas.aestronglyMeasurable]
  refine ⟨?_, ?_⟩
  · rw [MeasureTheory.ae_restrict_iff' measurableSet_Ioi]
    refine Filter.Eventually.of_forall fun t (ht : 0 < t) => ?_
    simp only [Function.uncurry_apply_pair, archKernel_eq]
    exact ((integrable_exp_neg_mul_sq ht).ofReal).const_mul _
  · have hI : MeasureTheory.IntegrableOn
        (fun t : ℝ => Real.sqrt Real.pi * (t ^ (s.re - 3 / 2) * Real.exp (-(y ^ 2) * t ^ (1 : ℝ))))
        (Set.Ioi 0) :=
      (integrableOn_rpow_mul_exp_neg_mul_rpow (by linarith) one_pos (by positivity)).const_mul _
    refine (MeasureTheory.integrableOn_congr_fun (fun t (ht : 0 < t) => ?_) measurableSet_Ioi).mp hI
    simp only [Function.uncurry_apply_pair, Real.rpow_one]
    rw [integral_norm_archKernel_x s y ht]

/-- **Sub-lemma (ii) of the constant term, proved: the archimedean integral**
`∫_ℝ (x² + y²)^{-s} dx = √π Γ(s − ½)/Γ(s) · y^{1−2s}`, `Re s > ½` (Gamma–Fubini + Gaussian). -/
theorem integral_inv_sq_add_sq_cpow {s : ℂ} (hs : 1 / 2 < s.re) {y : ℝ} (hy : 0 < y) :
    ∫ x : ℝ, (((x ^ 2 + y ^ 2 : ℝ)) : ℂ) ^ (-s) =
      (Real.pi : ℂ) ^ (1 / 2 : ℂ) * Complex.Gamma (s - 1 / 2) / Complex.Gamma s * (y : ℂ) ^ (1 - 2 * s) := by
  have hs0 : 0 < s.re := by linarith
  have hswap := MeasureTheory.integral_integral_swap (integrable_archKernel hs hy)
  -- right side: integrate `t` first
  have hR : ∫ x : ℝ, ∫ t in Set.Ioi 0, archKernel s y t x =
      Complex.Gamma s * ∫ x : ℝ, (((x ^ 2 + y ^ 2 : ℝ)) : ℂ) ^ (-s) := by
    rw [← MeasureTheory.integral_const_mul]
    congr 1; funext x
    rw [integral_archKernel_t hs0 y hy x, mul_comm, one_div,
      Complex.inv_cpow _ _ (by rw [Complex.arg_ofReal_of_nonneg (by positivity)]; exact Real.pi_pos.ne),
      Complex.cpow_neg]
  -- left side: integrate `x` first
  have hL : ∫ t in Set.Ioi 0, ∫ x : ℝ, archKernel s y t x =
      (Real.pi : ℂ) ^ (1 / 2 : ℂ) * ((1 / ((y ^ 2 : ℝ) : ℂ)) ^ (s - 1 / 2) * Complex.Gamma (s - 1 / 2)) := by
    rw [← Complex.integral_cpow_mul_exp_neg_mul_Ioi (a := s - 1 / 2) (r := y ^ 2)
      (by simp; linarith) (by positivity), ← MeasureTheory.integral_const_mul]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) => ?_
    rw [integral_archKernel_x s y ht]
    have ht0 : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
    have hsq : ((Real.sqrt (Real.pi / t) : ℝ) : ℂ) = (Real.pi : ℂ) ^ (1 / 2 : ℂ) * (t : ℂ) ^ (-(1 / 2 : ℂ)) := by
      rw [Real.sqrt_div' _ ht.le, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, Complex.ofReal_div,
        Complex.ofReal_cpow Real.pi_pos.le, Complex.ofReal_cpow ht.le, Complex.cpow_neg, div_eq_mul_inv]
      push_cast; ring_nf
    rw [hsq, show s - 1 / 2 - 1 = (s - 1) + (-(1 / 2 : ℂ)) by ring, Complex.cpow_add _ _ ht0]
    push_cast; ring
  rw [hL, hR] at hswap
  have hG : Complex.Gamma s ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hs0
  have hy2 : (1 / ((y ^ 2 : ℝ) : ℂ)) ^ (s - 1 / 2) = (y : ℂ) ^ (1 - 2 * s) := by
    have hlog : ((Complex.log (y : ℂ)) * 2).im = 0 := by
      rw [← Complex.ofReal_log hy.le]; simp
    rw [one_div, Complex.inv_cpow _ _ (by
        rw [Complex.arg_ofReal_of_nonneg (by positivity)]; exact Real.pi_pos.ne),
      ← Complex.cpow_neg, show ((y ^ 2 : ℝ) : ℂ) = (y : ℂ) ^ (2 : ℂ) by norm_cast,
      ← Complex.cpow_mul _ (by rw [hlog]; linarith [Real.pi_pos]) (by rw [hlog]; linarith [Real.pi_pos])]
    congr 1; ring
  rw [hy2] at hswap
  rw [div_mul_eq_mul_div, eq_div_iff hG, mul_comm, ← hswap]
  ring

/-! ### 4(iii). Unfolding: the constant term -/

theorem integrable_inv_sq_add_sq_cpow {s : ℂ} (hs : 1 / 2 < s.re) {c : ℝ} (hc : 0 < c) :
    MeasureTheory.Integrable (fun x : ℝ => (((x ^ 2 + c ^ 2 : ℝ)) : ℂ) ^ (-s)) := by
  have h := (integrable_archKernel hs hc).integral_prod_right
  have hG : Complex.Gamma s ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by linarith)
  refine (h.mul_const (Complex.Gamma s)⁻¹).congr (Filter.Eventually.of_forall fun x => ?_)
  simp only [Function.uncurry_apply_pair]
  rw [integral_archKernel_t (by linarith) c hc x, one_div, Complex.inv_cpow _ _ (by
      rw [Complex.arg_ofReal_of_nonneg (by positivity)]; exact Real.pi_pos.ne), ← Complex.cpow_neg]
  field_simp

/-- The `m`-th row profile `u ↦ (y/(u² + m²y²))^s`; the `(m, n)` summand at `x + iy` is its value at `mx + n`. -/
def rowFun (s : ℂ) (y m u : ℝ) : ℂ := (((y / (u ^ 2 + (m * y) ^ 2)) : ℝ) : ℂ) ^ s

theorem eisSummandS_eq_rowFun (s : ℂ) (x y : ℝ) (m n : ℤ) :
    eisSummandS s (x + y * I) ![m, n] = rowFun s y m (m * x + n) := by
  unfold eisSummandS rowFun
  congr 3
  · simp
  · simp [Complex.normSq_apply]; ring

theorem rowFun_eq {s : ℂ} {y : ℝ} (hy : 0 < y) (m u : ℝ) :
    rowFun s y m u = (y : ℂ) ^ s * (((u ^ 2 + (m * y) ^ 2 : ℝ)) : ℂ) ^ (-s) := by
  unfold rowFun
  have hq : 0 ≤ u ^ 2 + (m * y) ^ 2 := by positivity
  rw [div_eq_mul_inv, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hy.le (inv_nonneg.mpr hq),
    Complex.ofReal_inv, Complex.inv_cpow _ _ (by
      rw [Complex.arg_ofReal_of_nonneg hq]; exact Real.pi_pos.ne), ← Complex.cpow_neg]

theorem integrable_rowFun {s : ℂ} (hs : 1 / 2 < s.re) {y : ℝ} (hy : 0 < y) {m : ℝ} (hm : m ≠ 0) :
    MeasureTheory.Integrable (rowFun s y m) := by
  have hc : 0 < |m| * y := mul_pos (abs_pos.mpr hm) hy
  refine ((integrable_inv_sq_add_sq_cpow hs hc).const_mul ((y : ℂ) ^ s)).congr
    (Filter.Eventually.of_forall fun u => ?_)
  simp only [rowFun_eq hy, mul_pow, sq_abs]

theorem integral_rowFun {s : ℂ} (hs : 1 / 2 < s.re) {y : ℝ} (hy : 0 < y) {m : ℝ} (hm : m ≠ 0) :
    ∫ u, rowFun s y m u = (y : ℂ) ^ s * ((Real.pi : ℂ) ^ (1 / 2 : ℂ) * Complex.Gamma (s - 1 / 2) /
      Complex.Gamma s * ((|m| * y : ℝ) : ℂ) ^ (1 - 2 * s)) := by
  have hc : 0 < |m| * y := mul_pos (abs_pos.mpr hm) hy
  simp_rw [rowFun_eq hy]
  rw [MeasureTheory.integral_const_mul, ← integral_inv_sq_add_sq_cpow (by linarith) hc]
  congr 2; funext u; rw [mul_pow (|m|), sq_abs, mul_pow]

/-- **Unfolding a row** (`m ≥ 1`): `Σ_{n∈ℤ} ∫₀¹ F(mx + n) dx = ∫_ℝ F` for integrable `F`. -/
theorem hasSum_row_unfold {F : ℝ → ℂ} (hF : MeasureTheory.Integrable F) {m : ℕ} (hm : 0 < m) :
    HasSum (fun n : ℤ => ∫ x in (0 : ℝ)..1, F (m * x + n)) (∫ u, F u) := by
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  set a : ℤ → ℂ := fun k => ∫ x in (0 : ℝ) + k..(0 : ℝ) + k + 1, F x
  have ha : HasSum a (∫ u, F u) := hF.hasSum_intervalIntegral 0
  have hterm : ∀ n : ℤ, ∫ x in (0 : ℝ)..1, F (m * x + n) =
      ((m : ℝ)⁻¹ : ℂ) * ∑ j ∈ Finset.range m, a (n + j) := by
    intro n
    rw [intervalIntegral.integral_comp_mul_add F hm0, mul_zero, zero_add, mul_one,
      Complex.real_smul, Complex.ofReal_inv]
    congr 1
    have := intervalIntegral.sum_integral_adjacent_intervals (f := F) (μ := MeasureTheory.volume)
      (a := fun k : ℕ => (n : ℝ) + k) (n := m) (fun k _ => hF.intervalIntegrable)
    simp only [Nat.cast_zero, add_zero] at this
    rw [show (m : ℝ) + n = n + m by ring, ← this]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [a]; push_cast; ring_nf
  have hj : ∀ j ∈ Finset.range m, HasSum (fun n : ℤ => a (n + j)) (∫ u, F u) := fun j _ =>
    (Equiv.addRight (j : ℤ)).hasSum_iff.mpr ha
  have hsum := (hasSum_sum hj).mul_left ((m : ℝ)⁻¹ : ℂ)
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  rw [← mul_assoc, show ((m : ℝ)⁻¹ : ℂ) * (m : ℂ) = 1 by
    rw [Complex.ofReal_natCast]; exact inv_mul_cancel₀ (by exact_mod_cast hm.ne'),
    one_mul] at hsum
  exact hsum.congr_fun fun n => hterm n

theorem rowFun_neg (s : ℂ) (y m u : ℝ) : rowFun s y (-m) (-u) = rowFun s y m u := by
  simp [rowFun]

/-- The constant `K(s) = √π Γ(s − ½)/Γ(s)` of the archimedean integral. -/
def archConst (s : ℂ) : ℂ := (Real.pi : ℂ) ^ (1 / 2 : ℂ) * Complex.Gamma (s - 1 / 2) / Complex.Gamma s

/-- **A row `m ≠ 0`**: `Σ_n ∫₀¹ Im(·)^s = y^s K(s) (|m|y)^{1−2s}`. -/
theorem hasSum_row {s : ℂ} (hs : 1 < s.re) {y : ℝ} (hy : 0 < y) {m : ℤ} (hm : m ≠ 0) :
    HasSum (fun n : ℤ => ∫ x in (0 : ℝ)..1, eisSummandS s (x + y * I) ![m, n])
      ((y : ℂ) ^ s * (archConst s * ((|(m : ℝ)| * y : ℝ) : ℂ) ^ (1 - 2 * s))) := by
  have hs' : 1 / 2 < s.re := by linarith
  obtain ⟨k, hk⟩ : ∃ k : ℕ, |m| = k := ⟨|m|.toNat, (Int.toNat_of_nonneg (abs_nonneg m)).symm⟩
  have hk0 : 0 < k := by
    have h := abs_pos.mpr hm; rw [hk] at h; exact_mod_cast h
  have hkR : |(m : ℝ)| = k := by rw [← Int.cast_abs, hk]; push_cast; rfl
  have hrow := hasSum_row_unfold (integrable_rowFun hs' hy (m := (k : ℝ)) (by positivity)) hk0
  rw [integral_rowFun hs' hy (by positivity), abs_of_pos (by positivity : (0 : ℝ) < k)] at hrow
  rw [hkR]
  simp_rw [eisSummandS_eq_rowFun]
  rcases lt_or_gt_of_ne hm with hneg | hpos
  · have hmk : (m : ℝ) = -k := by
      have : m = -(k : ℤ) := by rw [abs_of_neg hneg] at hk; omega
      rw [this]; push_cast; ring
    refine ((Equiv.neg ℤ).hasSum_iff.mpr hrow).congr_fun fun n => ?_
    simp only [Function.comp_apply, Equiv.neg_apply, hmk]
    congr 1; funext x
    rw [← rowFun_neg]; push_cast; ring_nf
  · have hmk : (m : ℝ) = k := by
      have : m = (k : ℤ) := by rw [abs_of_pos hpos] at hk; omega
      rw [this]; push_cast; ring
    exact hrow.congr_fun fun n => by simp only [hmk]

theorem hasSum_zeta_succ {w : ℂ} (hw : 1 < w.re) :
    HasSum (fun k : ℕ => 1 / ((k : ℂ) + 1) ^ w) (riemannZeta w) := by
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow hw]
  have := (summable_nat_add_iff 1).mpr (Complex.summable_one_div_nat_cpow.mpr hw)
  push_cast at this
  exact this.hasSum

theorem cpow_succ_sq_neg (s : ℂ) (k : ℕ) :
    (((((k : ℝ) + 1) ^ 2 : ℝ)) : ℂ) ^ (-s) = 1 / ((k : ℂ) + 1) ^ (2 * s) := by
  rw [Complex.cpow_neg, one_div, show ((((k : ℝ) + 1) ^ 2 : ℝ) : ℂ) = (((k + 1 : ℕ) : ℂ)) ^ (2 : ℕ) by
    push_cast; ring, ← Complex.natCast_cpow_natCast_mul]
  push_cast; ring_nf

/-- **The row `m = 0`**: `Σ_n (y/n²)^s = 2ζ(2s)y^s`. -/
theorem hasSum_row_zero {s : ℂ} (hs : 1 < s.re) {y : ℝ} (hy : 0 < y) :
    HasSum (fun n : ℤ => ∫ x in (0 : ℝ)..1, eisSummandS s (x + y * I) ![0, n])
      (2 * riemannZeta (2 * s) * (y : ℂ) ^ s) := by
  have hs0 : s ≠ 0 := by rintro rfl; simp at hs; linarith
  have h2s : 1 < (2 * s).re := by simp [Complex.mul_re]; linarith
  simp_rw [eisSummandS_eq_rowFun]
  simp only [Int.cast_zero, zero_mul, zero_add, intervalIntegral.integral_const, sub_zero, one_smul]
  have hz := (hasSum_zeta_succ h2s).mul_left ((y : ℂ) ^ s)
  have h1 : HasSum (fun k : ℕ => rowFun s y 0 ((((k : ℤ) + 1 : ℤ) : ℝ))) (riemannZeta (2 * s) * (y : ℂ) ^ s) := by
    rw [mul_comm]
    refine hz.congr_fun fun k => ?_
    rw [rowFun_eq hy, show (((((k : ℤ) + 1 : ℤ) : ℝ)) ^ 2 + ((0 : ℝ) * y) ^ 2 : ℝ) = ((k : ℝ) + 1) ^ 2 by
      push_cast; ring, cpow_succ_sq_neg]
  have h2 : HasSum (fun k : ℕ => rowFun s y 0 ((((-((k : ℤ) + 1)) : ℤ) : ℝ))) (riemannZeta (2 * s) * (y : ℂ) ^ s) := by
    refine h1.congr_fun fun k => ?_
    rw [← rowFun_neg s y 0]; push_cast; ring_nf
  have h0 : rowFun s y 0 ((0 : ℤ) : ℝ) = 0 := by simp [rowFun, Complex.zero_cpow hs0]
  have := HasSum.of_add_one_of_neg_add_one (f := fun n : ℤ => rowFun s y 0 (n : ℝ)) h1 h2
  rw [h0, add_zero] at this
  convert this using 1; ring

/-- The column sum `Σ_m b_m` with `b_0 = 2ζ(2s)y^s`, `b_m = y^s K (|m|y)^{1−2s}`. -/
def colTerm (s : ℂ) (y : ℝ) (m : ℤ) : ℂ :=
  if m = 0 then 2 * riemannZeta (2 * s) * (y : ℂ) ^ s
  else (y : ℂ) ^ s * (archConst s * ((|(m : ℝ)| * y : ℝ) : ℂ) ^ (1 - 2 * s))

theorem hasSum_colTerm {s : ℂ} (hs : 1 < s.re) {y : ℝ} (hy : 0 < y) :
    HasSum (colTerm s y) (2 * riemannZeta (2 * s) * (y : ℂ) ^ s +
      2 * ((y : ℂ) ^ s * (archConst s * (y : ℂ) ^ (1 - 2 * s)) * riemannZeta (2 * s - 1))) := by
  have h2s : 1 < (2 * s - 1).re := by simp [Complex.mul_re]; linarith
  have hz := (hasSum_zeta_succ h2s).mul_left ((y : ℂ) ^ s * (archConst s * (y : ℂ) ^ (1 - 2 * s)))
  have hterm : ∀ k : ℕ, (y : ℂ) ^ s * (archConst s * ((((k : ℝ) + 1) * y : ℝ) : ℂ) ^ (1 - 2 * s)) =
      (y : ℂ) ^ s * (archConst s * (y : ℂ) ^ (1 - 2 * s)) * (1 / ((k : ℂ) + 1) ^ (2 * s - 1)) := by
    intro k
    rw [Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg (by positivity) hy.le,
      show (1 : ℂ) - 2 * s = -(2 * s - 1) by ring, Complex.cpow_neg]
    push_cast; ring
  have h1 : HasSum (fun k : ℕ => colTerm s y ((k : ℤ) + 1))
      ((y : ℂ) ^ s * (archConst s * (y : ℂ) ^ (1 - 2 * s)) * riemannZeta (2 * s - 1)) := by
    refine hz.congr_fun fun k => ?_
    rw [colTerm, if_neg (by omega), ← hterm]
    congr 4; push_cast; rw [abs_of_pos (by positivity)]
  have h2 : HasSum (fun k : ℕ => colTerm s y (-((k : ℤ) + 1)))
      ((y : ℂ) ^ s * (archConst s * (y : ℂ) ^ (1 - 2 * s)) * riemannZeta (2 * s - 1)) := by
    refine h1.congr_fun fun k => ?_
    rw [colTerm, colTerm, if_neg (by omega), if_neg (by omega)]
    push_cast; rw [abs_neg]
  have := HasSum.of_add_one_of_neg_add_one h1 h2
  rw [colTerm, if_pos rfl] at this
  convert this using 1; ring

theorem norm_eisSummandS_le_of {s : ℂ} (hs : 1 < s.re) (z : UpperHalfPlane) (v : Fin 2 → ℤ) {B : ℝ}
    (hb : ‖(v 0 : ℂ) * (z : ℂ) + v 1‖ ^ (-(2 * s.re)) ≤ B) :
    ‖eisSummandS s z v‖ ≤ z.im ^ s.re * B := by
  have hyp : 0 < z.im := z.im_pos
  unfold eisSummandS
  set w : ℂ := (v 0 : ℂ) * (z : ℂ) + v 1
  by_cases hw : w = 0
  · have hs0 : s ≠ 0 := by rintro rfl; simp at hs; linarith
    have hB : 0 ≤ B := by
      rw [hw, norm_zero, Real.zero_rpow (by linarith)] at hb; exact hb
    rw [hw]; simp [Complex.zero_cpow hs0]
    exact mul_nonneg (Real.rpow_nonneg hyp.le _) hB
  · have hn : 0 < Complex.normSq w := Complex.normSq_pos.mpr hw
    have hr : 0 < (z : ℂ).im / Complex.normSq w := div_pos (by simpa using hyp) hn
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hr, Real.div_rpow (by simpa using hyp.le) hn.le,
      Complex.normSq_eq_norm_sq, ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _), div_eq_mul_inv,
      ← Real.rpow_neg (norm_nonneg _)]
    simp only [UpperHalfPlane.coe_im, Nat.cast_ofNat]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [show -((2 : ℝ) * s.re) = -(2 * s.re) by ring]
    exact hb

/-- **The `ℤ²`-Fubini swap on `[0, 1]`** (dominated convergence with Mathlib's vertical-strip bound). -/
theorem hasSum_integral_eisSummandS {s : ℂ} (hs : 1 < s.re) {y : ℝ} (hy : 0 < y) :
    HasSum (fun v : Fin 2 → ℤ => ∫ x in (0 : ℝ)..1, eisSummandS s (x + y * I) v)
      (∫ x in (0 : ℝ)..1, ∑' v : Fin 2 → ℤ, eisSummandS s (x + y * I) v) := by
  set R := EisensteinSeries.r ⟨⟨1, y⟩, hy⟩
  set bound : (Fin 2 → ℤ) → ℝ → ℝ := fun v _ => y ^ s.re * (R ^ (-(2 * s.re)) * ‖v‖ ^ (-(2 * s.re)))
  have hsum : Summable fun v : Fin 2 → ℤ => y ^ s.re * (R ^ (-(2 * s.re)) * ‖v‖ ^ (-(2 * s.re))) :=
    ((EisensteinSeries.summable_one_div_norm_rpow (k := 2 * s.re) (by linarith)).mul_left _).mul_left _
  have hpt : ∀ x : ℝ, 0 < ((x : ℂ) + y * I).im := fun x => by simpa using hy
  refine intervalIntegral.hasSum_integral_of_dominated_convergence bound (fun v => ?_) (fun v => ?_)
    (Filter.Eventually.of_forall fun _ _ => hsum) (by simp only [bound]; exact intervalIntegrable_const)
    (Filter.Eventually.of_forall fun x _ => ?_)
  · refine Measurable.aestronglyMeasurable ?_
    unfold eisSummandS; fun_prop
  · refine Filter.Eventually.of_forall fun x hx => ?_
    rw [Set.uIoc_of_le zero_le_one] at hx
    have hmem : (⟨(x : ℂ) + y * I, hpt x⟩ : UpperHalfPlane) ∈ UpperHalfPlane.verticalStrip 1 y := by
      refine ⟨?_, ?_⟩
      · simp [UpperHalfPlane.re]; rw [abs_le]; constructor <;> linarith [hx.1, hx.2]
      · simp [UpperHalfPlane.im]
    have := norm_eisSummandS_le_of hs ⟨(x : ℂ) + y * I, hpt x⟩ v
      (EisensteinSeries.summand_bound_of_mem_verticalStrip (by linarith) v hy hmem)
    simpa [UpperHalfPlane.im] using this
  · exact (summable_eisSummandS hs ⟨(x : ℂ) + y * I, hpt x⟩).hasSum

/-- **The constant term, proved.** For `Re s > 1`, `y > 0`: `∫₀¹ E(x + iy, s) dx = y^s + φ(s)·y^{1−s}`.
So `ζ` enters `E(z, s)`'s constant term only through `φ(s) = Λ(2s − 1)/Λ(2s)`. -/
theorem eisensteinE_constantTerm {s : ℂ} (hs : 1 < s.re) {y : ℝ} (hy : 0 < y) :
    ∫ x in (0 : ℝ)..1, eisensteinE s (x + y * I) = (y : ℂ) ^ s + phi s * (y : ℂ) ^ (1 - s) := by
  have hpt : ∀ x : ℝ, 0 < ((x : ℂ) + y * I).im := fun x => by simpa using hy
  have h2s : 1 ≤ (2 * s).re := by simp [Complex.mul_re]; linarith
  have hζ : riemannZeta (2 * s) ≠ 0 := riemannZeta_ne_zero_of_one_le_re h2s
  have hE : ∀ x : ℝ, eisensteinE s (x + y * I) =
      (riemannZeta (2 * s))⁻¹ * ((1 / 2) * ∑' v : Fin 2 → ℤ, eisSummandS s (x + y * I) v) := by
    intro x
    have := eisensteinStar_eq_zeta_mul hs ⟨(x : ℂ) + y * I, hpt x⟩
    rw [← eisensteinStar, this, ← mul_assoc, inv_mul_cancel₀ hζ, one_mul]
  simp_rw [hE]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  -- the swapped sum, regrouped by rows
  have hL := hasSum_integral_eisSummandS hs hy
  have hL2 : HasSum (fun p : ℤ × ℤ => ∫ x in (0 : ℝ)..1, eisSummandS s (x + y * I) ![p.1, p.2])
      (∫ x in (0 : ℝ)..1, ∑' v : Fin 2 → ℤ, eisSummandS s (x + y * I) v) := by
    have := (finTwoArrowEquiv ℤ).symm.hasSum_iff.mpr hL
    simpa [Function.comp_def] using this
  have hrows : ∀ m : ℤ, HasSum (fun n : ℤ => ∫ x in (0 : ℝ)..1, eisSummandS s (x + y * I) ![m, n])
      (colTerm s y m) := by
    intro m
    by_cases hm : m = 0
    · subst hm; rw [colTerm, if_pos rfl]; exact hasSum_row_zero hs hy
    · rw [colTerm, if_neg hm]; exact hasSum_row hs hy hm
  have hcol := hL2.prod_fiberwise hrows
  rw [(hasSum_colTerm hs hy).unique hcol |>.symm]
  -- algebra
  have hy0 : (y : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
  have hpow : (y : ℂ) ^ s * (y : ℂ) ^ (1 - 2 * s) = (y : ℂ) ^ (1 - s) := by
    rw [← Complex.cpow_add _ _ hy0]; congr 1; ring
  rw [phi_eq_classical hs]
  unfold archConst
  have hG : Complex.Gamma s ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by linarith)
  field_simp
  rw [← hpow]
  ring

/-- OPEN (not on the RH path; routine but long): `E(·, s)` is a `Δ`-eigenfunction with eigenvalue
`casimir s`. Termwise each `Im(γz)^s` is (for `c = 0` this is `hypLap_constantTerm` with `b = 0`; in
general a direct second-derivative computation of `(y/((cx + d)² + c²y²))^s`, or `SL₂(ℝ)`-invariance of
`Δ`); the remaining analysis is differentiating the lattice sum twice under the `tsum` (locally uniform
convergence of the derivative series on `ℍ`). -/
theorem hypLap_eisensteinE {s : ℂ} (hs : 1 < s.re) {z : ℂ} (hz : 0 < z.im) :
    hypLap (eisensteinE s) z = casimir s * eisensteinE s z := by
  sorry

/-! ## 5. Lax–Phillips

Lax–Phillips (*Scattering theory for automorphic functions*, 1976; Pavlov–Faddeev 1972): the automorphic
wave equation `u_tt = −(Δ − ¼)u` on `Γ\ℍ` is a unitary group `U(t)` on an energy space `H` with outgoing and
incoming subspaces `D±` (data supported high in the cusp). On `K = (D₊ ⊕ D₋)^⊥` the compressions
`Z(t) = P_K U(t)` form a contraction semigroup; on the complement of the cusp forms its generator has pure
point spectrum, and `μ` is an eigenvalue iff `μ = s − ½` with `s` a pole of `φ` in `Re s < ½`.

Formalized here: the abstract LP axioms (`LaxPhillips`), the semigroup law (`Z_add`, **proved**), the
contraction bound (`norm_Z_le`) and its spectral consequence `Re μ ≤ 0` (`eigen_re_nonpos`, **proved**), and,
conditional on the LP spectral identification `ModularSpectrum` for a given system, RH ⟺ the spectrum lies on
the vertical line `Re μ = −¼` (`rh_iff_LP_vertical`) ⟺ every eigenmode decays at rate `≥ ¼`
(`rh_iff_LP_decay`). The contraction gives only `Re s ≤ ½` for resonances (`resonance_re_le_half_of_LP`),
i.e. `Re ρ ≤ 1` — the trivial zero-free region. -/

/-- Abstract Lax–Phillips scattering data on a complex Hilbert space. -/
structure LaxPhillips (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] where
  /-- the unitary wave group -/
  U : ℝ → H ≃ₗᵢ[ℂ] H
  U_zero : ∀ x, U 0 x = x
  U_add : ∀ t s x, U (t + s) x = U t (U s x)
  /-- outgoing and incoming subspaces -/
  Dp : Submodule ℂ H
  Dm : Submodule ℂ H
  Dp_closed : IsClosed (Dp : Set H)
  outgoing : ∀ t, 0 ≤ t → ∀ x ∈ Dp, U t x ∈ Dp
  incoming : ∀ t, t ≤ 0 → ∀ x ∈ Dm, U t x ∈ Dm
  orth : Dp ≤ Dmᗮ

namespace LaxPhillips

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (L : LaxPhillips H)

/-- `K = (D₊ ⊕ D₋)^⊥`, the interaction space. -/
abbrev K : Submodule ℂ H := (L.Dp ⊔ L.Dm)ᗮ

/-- The Lax–Phillips compression `Z(t) = P_K U(t)`. -/
def Z (t : ℝ) (x : H) : H := L.K.starProjection (L.U t x)

theorem U_neg (s : ℝ) (x : H) : L.U s (L.U (-s) x) = x := by
  rw [← L.U_add, add_neg_cancel, L.U_zero]

/-- For `s ≥ 0`, `U(s)` maps `K` into `D₋^⊥`. -/
theorem U_mem_Dm_orth {s : ℝ} (hs : 0 ≤ s) {x : H} (hx : x ∈ L.K) : L.U s x ∈ L.Dmᗮ := by
  rw [Submodule.mem_orthogonal]
  intro d hd
  rw [← L.U_neg s d, LinearIsometryEquiv.inner_map_map]
  exact Submodule.inner_right_of_mem_orthogonal
    (Submodule.mem_sup_right (L.incoming (-s) (by linarith) d hd)) hx

/-- `K^⊥ ∩ D₋^⊥ ⊆ D₊`. -/
theorem mem_Dp_of {p : H} (hpK : p ∈ L.Kᗮ) (hpm : p ∈ L.Dmᗮ) : p ∈ L.Dp := by
  have : CompleteSpace L.Dp := L.Dp_closed.completeSpace_coe
  set q := p - L.Dp.starProjection p
  have hq1 : q ∈ L.Dpᗮ := Submodule.sub_starProjection_mem_orthogonal p
  have hq2 : q ∈ L.Dmᗮ := Submodule.sub_mem _ hpm (L.orth (Submodule.starProjection_apply_mem _ p))
  have hqK : q ∈ L.K := by
    unfold K; rw [← Submodule.inf_orthogonal]; exact ⟨hq1, hq2⟩
  have hDpK : L.Dp ≤ L.Kᗮ := by
    unfold K
    exact le_trans le_sup_left (Submodule.le_orthogonal_orthogonal _)
  have hqK' : q ∈ L.Kᗮ := Submodule.sub_mem _ hpK (hDpK (Submodule.starProjection_apply_mem _ p))
  have hq0 : q = 0 := by
    have := Submodule.inner_right_of_mem_orthogonal hqK hqK'
    exact inner_self_eq_zero.mp this
  have : p = L.Dp.starProjection p := sub_eq_zero.mp hq0
  rw [this]; exact Submodule.starProjection_apply_mem _ p

/-- **The Lax–Phillips semigroup law** `Z(t + s) = Z(t) Z(s)` on `K`, `s, t ≥ 0`. -/
theorem Z_add {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) {x : H} (hx : x ∈ L.K) :
    L.Z (t + s) x = L.Z t (L.Z s x) := by
  set u := L.U s x
  set p := u - L.K.starProjection u
  have hpK : p ∈ L.Kᗮ := Submodule.sub_starProjection_mem_orthogonal u
  have hKm : L.K ≤ L.Dmᗮ := Submodule.orthogonal_le le_sup_right
  have hpm : p ∈ L.Dmᗮ :=
    Submodule.sub_mem _ (L.U_mem_Dm_orth hs hx) (hKm (Submodule.starProjection_apply_mem _ u))
  have hp : p ∈ L.Dp := L.mem_Dp_of hpK hpm
  have hDpK : L.Dp ≤ L.Kᗮ := by
    unfold K
    exact le_trans le_sup_left (Submodule.le_orthogonal_orthogonal _)
  have hUp : L.K.starProjection (L.U t p) = 0 :=
    Submodule.eq_starProjection_of_mem_orthogonal (Submodule.zero_mem _)
      (by rw [sub_zero]; exact hDpK (L.outgoing t ht p hp))
  have hu : u = L.K.starProjection u + p := by simp [p]
  unfold Z
  rw [L.U_add, ← show u = L.U s x from rfl, hu, map_add, map_add, hUp, add_zero]
  simp [p]

/-- `Z(t)` is a contraction. -/
theorem norm_Z_le (t : ℝ) (x : H) : ‖L.Z t x‖ ≤ ‖x‖ := by
  unfold Z
  calc ‖L.K.starProjection (L.U t x)‖ ≤ ‖L.U t x‖ := Submodule.norm_starProjection_apply_le _ _
    _ = ‖x‖ := LinearIsometryEquiv.norm_map _ _

/-- `μ` is an eigenvalue of the Lax–Phillips generator: an eigenmode `Z(t)x = e^{μt}x` in `K`. -/
def IsEigen (μ : ℂ) : Prop :=
  ∃ x ∈ L.K, x ≠ 0 ∧ ∀ t : ℝ, 0 ≤ t → L.Z t x = Complex.exp (μ * t) • x

theorem norm_eigenmode {μ : ℂ} {x : H} (hx : ∀ t : ℝ, 0 ≤ t → L.Z t x = Complex.exp (μ * t) • x)
    {t : ℝ} (ht : 0 ≤ t) : ‖L.Z t x‖ = Real.exp (μ.re * t) * ‖x‖ := by
  rw [hx t ht, norm_smul, Complex.norm_exp]; congr 2; simp

/-- **Contraction ⟹ `Re μ ≤ 0`.** -/
theorem eigen_re_nonpos {μ : ℂ} (h : L.IsEigen μ) : μ.re ≤ 0 := by
  obtain ⟨x, _, hx0, hx⟩ := h
  have h1 := L.norm_Z_le 1 x
  rw [L.norm_eigenmode hx zero_le_one, mul_one] at h1
  have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  have : Real.exp μ.re ≤ 1 := by
    by_contra hc; push Not at hc; nlinarith
  exact Real.exp_le_one_iff.mp this

/-- **The Lax–Phillips identification for `SL₂(ℤ)\ℍ`** (the deep input, LP 1976 Thm 7.x / Pavlov–Faddeev):
the eigenvalues of the generator (on the complement of the cusp forms) are exactly `s − ½`, `s` a pole of
`φ` in the strip `0 < Re s < ½`. As a property of a given LP system. -/
def ModularSpectrum : Prop :=
  ∀ μ : ℂ, L.IsEigen μ ↔ ∃ s : ℂ, 0 < s.re ∧ s.re < 1 / 2 ∧ IsPole phi s ∧ μ = s - 1 / 2

/-- Given the identification, the contraction reproves only `Re s ≤ ½` — no zero-free information. -/
theorem resonance_re_le_half_of_LP (hL : L.ModularSpectrum) {s : ℂ} (h0 : 0 < s.re)
    (h1 : s.re < 1 / 2) (hs : IsPole phi s) : s.re ≤ 1 / 2 := by
  have := L.eigen_re_nonpos ((hL _).mpr ⟨s, h0, h1, hs, rfl⟩)
  simp at this; linarith

/-- **RH ⟺ the Lax–Phillips spectrum lies on the vertical line `Re μ = −¼`.** -/
theorem rh_iff_LP_vertical (hL : L.ModularSpectrum) :
    RiemannHypothesis ↔ ∀ μ : ℂ, L.IsEigen μ → μ.re = -1 / 4 := by
  rw [rh_iff_resonances_quarter]
  constructor
  · intro h μ hμ
    obtain ⟨s, h0, h1, hs, rfl⟩ := (hL μ).mp hμ
    have := h s h0 h1 hs
    simp [this]; norm_num
  · intro h s h0 h1 hs
    have := h _ ((hL _).mpr ⟨s, h0, h1, hs, rfl⟩)
    simp at this; linarith

/-- **RH ⟺ every Lax–Phillips eigenmode decays at least like `e^{-t/4}`** (one-sided, by the
resonance symmetry `s ↦ ½ − s̄`). -/
theorem rh_iff_LP_decay (hL : L.ModularSpectrum) :
    RiemannHypothesis ↔ ∀ (μ : ℂ) (x : H), x ∈ L.K → x ≠ 0 →
      (∀ t : ℝ, 0 ≤ t → L.Z t x = Complex.exp (μ * t) • x) →
      ∀ t : ℝ, 0 ≤ t → ‖L.Z t x‖ ≤ Real.exp (-t / 4) * ‖x‖ := by
  rw [rh_iff_resonances_re_le_quarter]
  constructor
  · intro h μ x hxK hx0 hx t ht
    obtain ⟨s, h0, h1, hs, rfl⟩ := (hL μ).mp ⟨x, hxK, hx0, hx⟩
    have hle := h s h0 h1 hs
    rw [L.norm_eigenmode hx ht]
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (norm_nonneg _)
    simp; nlinarith
  · intro h s h0 h1 hs
    obtain ⟨x, hxK, hx0, hx⟩ := (hL _).mpr ⟨s, h0, h1, hs, rfl⟩
    have h1' := h _ x hxK hx0 hx 1 zero_le_one
    rw [L.norm_eigenmode hx zero_le_one] at h1'
    have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    have := le_of_mul_le_mul_right h1' hpos
    rw [Real.exp_le_exp] at this
    simp at this; linarith

end LaxPhillips

/-- **OPEN (deep; not stateable faithfully in Mathlib today).** The Lax–Phillips system of the modular
surface exists and has the modular spectrum. Caveat, recorded so it is not over-read: this abstract
existential forgets where the system comes from; the faithful statement takes `H` = the automorphic
energy space of `SL₂(ℤ)\ℍ` (finite-energy `Γ`-invariant Cauchy data for `u_tt = −(Δ − ¼)u`, cusp forms
removed) and `D±` = the data that are outgoing/incoming in the cusp `y > a`. Mathlib has neither the
Laplacian on `Γ\ℍ` nor its Sobolev/energy spaces. -/
theorem laxPhillips_modular_exists :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (L : LaxPhillips H), L.ModularSpectrum := by
  sorry

end

end RH.Paths.Scattering
