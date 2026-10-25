import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import RiemannHypothesis.Zeros
import RHClose.RuellePencil
import RHClose.BrandtUnitary

/-!
# `PhotonLine` — the photon's global symmetry against its local defect (skeleton, 2026-09-05)

The operator (`HeckeLOperator`, `BrandtUnitary`) has one eigenline that is the same at every level and index: the
photon, whose eigenvalue on the tower is `(1 − N^{−s})(1 − N^{1−s})·ζ(s)ζ(s−1)`. This file states, as kernel
theorems, the two facts about that line the night of 2026-09-04/05 turned on:

* **Globally**, the completed photon line `Λ(s)·Λ(s−1)` (`Λ = completedRiemannZeta`) is invariant under the
  Fricke reflection `s ↦ 2 − s` about the centre `Re s = 1` (`completedRiemannZeta_one_sub`, twice), and
  **RH is exactly the statement that its zeros in `0 < Re s < 2` sit at distance `½` from that centre** —
  `Re s ∈ {½, 3/2}` (`photon_zeros_iff_rh`). The fourteen cusp lines have their zeros (conjecturally) *on* the
  centre; the photon's are displaced by exactly one half.
* **Locally at `p = 2`**, the photon's Ihara pencil `1 − 3u + 2u²` has roots `u = 1` and `u = ½` — off the circle
  `2|u|² = 1` by the factor `2 = (√2)²` in each direction, product `1` (the Frobenius `diag(1, 2)/√2`, weights `0`
  and `2`); under `u = 2^{−s}` these are `Re s = 0` and `Re s = 1`. Every cusp line's pencil at `2` has its roots
  **on** the circle, `Re s = ½` (`RuellePencil.pencil_root_on_circle` with the sharp bound
  `BrandtUnitary.S2_eigenvalue_abs_bound`; computation-grade through `SharpRamanujan167`).

So the same eigenline is off the circle by `√p` at every prime and — if RH — exactly `½` off the cusp centre
globally. Neither statement here decides RH; `photon_zeros_iff_rh` is an equivalence, stated so.

Rebuild rule (searched 2026-09-05): Mathlib `NumberTheory/LSeries/RiemannZeta.lean` (`completedRiemannZeta`,
`completedRiemannZeta_one_sub`, `riemannZeta_def_of_ne_zero`, `completedRiemannZeta_eq`), `LSeries/Nonvanishing.lean`
(`riemannZeta_ne_zero_of_one_le_re`), `Gamma/Basic.lean` (`Complex.Gamma_ne_zero`, `Gammaℝ`); our trees:
`RiemannHypothesis/Zeros.lean` (`IsNontrivialZero`, `RiemannHypothesis`), `RHClose/RuellePencil.lean`
(`pencil_root_on_circle`, `circle_iff_re_eq_half`), `RHClose/BrandtUnitary.lean` (`S2_eigenvalue_abs_bound`),
`ClassicalRH/PerLevel.lean` (`cuspidal_on_critical_circle`), lean_2's `Axioms.lean` (the same Γ/ζ bookkeeping,
`functional_equation_symmetry`). No Eisenstein `L`-function in any corpus.
-/

namespace RHClose.PhotonLine

open Complex Matrix

noncomputable section

/-! ## §1 The completed photon line and its Fricke symmetry -/

/-- **The completed photon line** (level one): `Λ(s)·Λ(s−1)`, the completion of `ζ(s)ζ(s−1)`. -/
def photonCompleted (s : ℂ) : ℂ := completedRiemannZeta s * completedRiemannZeta (s - 1)

/-- **Fricke symmetry of the photon line**: `Λ(2−s)Λ(1−s) = Λ(s)Λ(s−1)` — invariance under reflection about
`Re s = 1` (`completedRiemannZeta_one_sub` applied to `s` and to `s − 1`). -/
theorem photonCompleted_two_sub (s : ℂ) : photonCompleted (2 - s) = photonCompleted s := by
  unfold photonCompleted
  have h1 : (2 : ℂ) - s - 1 = 1 - s := by ring
  have h2 : completedRiemannZeta (2 - s) = completedRiemannZeta (s - 1) := by
    have h3 := completedRiemannZeta_one_sub (s - 1)
    rwa [show (1 : ℂ) - (s - 1) = 2 - s by ring] at h3
  rw [h1, h2, completedRiemannZeta_one_sub s, mul_comm]

/-- The fixed line of the reflection `s ↦ 2 − s` is `Re s = 1`. -/
theorem two_sub_fixed_iff (s : ℂ) : (2 : ℂ) - s = s ↔ s = 1 := by
  constructor
  · intro h; linear_combination -h / 2
  · intro h; rw [h]; ring

/-! ## §2 RH as the photon's displacement from the cusp centre -/

/-- `Λ(s) = 0` in `0 < Re s < 2`, `s ≠ 1`, forces `ζ(s) = 0` with `0 < Re s < 1`, or `Re s ≥ 1` where ζ does not
vanish — i.e. a nontrivial zero. (`riemannZeta_def_of_ne_zero`, `Gammaℝ` nonvanishing on `Re > 0`,
`riemannZeta_ne_zero_of_one_le_re`.) -/
theorem completed_zero_strip (s : ℂ) (h0 : 0 < s.re) (h2 : s.re < 2) (h1 : s ≠ 1)
    (hz : completedRiemannZeta s = 0) : RiemannHypothesis.IsNontrivialZero s := by
  have hs0 : s ≠ 0 := by intro h; rw [h] at h0; simp at h0
  have hζ : riemannZeta s = 0 := by
    rw [riemannZeta_def_of_ne_zero hs0, hz, zero_div]
  have hlt : s.re < 1 := by
    by_contra hc
    push_neg at hc
    exact riemannZeta_ne_zero_of_one_le_re hc hζ
  exact ⟨hζ, h0, hlt⟩

/-- The shifted factor: `Λ(s−1) = 0` in `0 < Re s < 2`, `s ≠ 1`, forces a nontrivial zero of ζ at `s − 1` (for
`1 < Re s`) or at `2 − s` (for `Re s < 1`, via the functional equation) — in either case `Re s` is `½` away
from `1` under RH. -/
theorem completed_shift_zero_strip (s : ℂ) (h0 : 0 < s.re) (h2 : s.re < 2) (h1 : s ≠ 1)
    (hz : completedRiemannZeta (s - 1) = 0) :
    RiemannHypothesis.IsNontrivialZero (s - 1) ∨ RiemannHypothesis.IsNontrivialZero (2 - s) := by
  have hfe : completedRiemannZeta (2 - s) = completedRiemannZeta (s - 1) := by
    have h3 := completedRiemannZeta_one_sub (s - 1)
    rwa [show (1 : ℂ) - (s - 1) = 2 - s by ring] at h3
  have hre1 : (s - 1).re = s.re - 1 := by simp [Complex.sub_re]
  have hre2 : (2 - s).re = 2 - s.re := by simp [Complex.sub_re]
  rcases lt_trichotomy s.re 1 with hlt | heq | hgt
  · -- `s.re < 1`: functional equation moves the zero to `2 - s`, with `1 < Re(2 - s) < 2`.
    right
    have h0'' : 0 < (2 - s).re := by rw [hre2]; linarith
    have h2'' : (2 - s).re < 2 := by rw [hre2]; linarith
    have h1'' : (2 - s) ≠ 1 := by
      intro hc
      have hre : (2 - s).re = 1 := by rw [hc]; simp
      rw [hre2] at hre; linarith
    have hz'' : completedRiemannZeta (2 - s) = 0 := by rw [hfe]; exact hz
    exact completed_zero_strip (2 - s) h0'' h2'' h1'' hz''
  · -- `s.re = 1`: `Λ(2 - s) = 0` with `Re(2 - s) = 1`, contradicting nonvanishing of `ζ` on `Re ≥ 1`.
    exfalso
    have hre2s : (2 - s).re = 1 := by rw [hre2]; linarith
    have h2sne : (2 - s) ≠ 0 := by
      intro hc; rw [hc] at hre2s; simp at hre2s
    have hz2 : completedRiemannZeta (2 - s) = 0 := by rw [hfe]; exact hz
    have hζ2 : riemannZeta (2 - s) = 0 := by
      rw [riemannZeta_def_of_ne_zero h2sne, hz2, zero_div]
    exact riemannZeta_ne_zero_of_one_le_re hre2s.ge hζ2
  · -- `1 < s.re < 2`: the zero at `s - 1` is directly a nontrivial zero.
    left
    have h0' : 0 < (s - 1).re := by rw [hre1]; linarith
    have h2' : (s - 1).re < 2 := by rw [hre1]; linarith
    have h1' : (s - 1) ≠ 1 := by
      intro hc
      have hre : (s - 1).re = 1 := by rw [hc]; simp
      rw [hre1] at hre; linarith
    exact completed_zero_strip (s - 1) h0' h2' h1' hz

/-- **RH ⟺ the photon's zeros sit at distance exactly `½` from the cusp centre.** Every zero of the completed
photon line with `0 < Re s < 2`, `s ≠ 1`, has `|Re s − 1| = ½` — if and only if every nontrivial zero of ζ has
real part `½`. -/
theorem photon_zeros_iff_rh :
    RiemannHypothesis.RiemannHypothesis ↔
      ∀ s : ℂ, 0 < s.re → s.re < 2 → s ≠ 1 → photonCompleted s = 0 → |s.re - 1| = 1 / 2 := by
  constructor
  · intro hrh s h0 h2 h1 hz
    unfold photonCompleted at hz
    rcases mul_eq_zero.mp hz with hzs | hzs1
    · have hnz := completed_zero_strip s h0 h2 h1 hzs
      have hh := hrh s hnz
      rw [hh]; norm_num
    · rcases completed_shift_zero_strip s h0 h2 h1 hzs1 with hnz | hnz
      · have hh := hrh (s - 1) hnz
        have hre1 : (s - 1).re = s.re - 1 := by simp [Complex.sub_re]
        rw [hre1] at hh
        rw [hh]; norm_num
      · have hh := hrh (2 - s) hnz
        have hre2 : (2 - s).re = 2 - s.re := by simp [Complex.sub_re]
        rw [hre2] at hh
        have hsre : s.re = 3 / 2 := by linarith
        rw [hsre]; norm_num
  · intro hdisp ρ hρ
    obtain ⟨hζ, hpos, hlt⟩ := hρ
    have hρ0 : ρ ≠ 0 := by intro h; rw [h] at hpos; simp at hpos
    have hΛρ : completedRiemannZeta ρ = 0 := by
      rw [riemannZeta_def_of_ne_zero hρ0] at hζ
      have hΓ : Gammaℝ ρ ≠ 0 := Gammaℝ_ne_zero_of_re_pos hpos
      exact (div_eq_zero_iff.mp hζ).resolve_right hΓ
    have hne1 : ρ ≠ 1 := by intro h; rw [h] at hlt; norm_num at hlt
    have hphot : photonCompleted ρ = 0 := by
      unfold photonCompleted; rw [hΛρ, zero_mul]
    have hh := hdisp ρ hpos (by linarith) hne1 hphot
    rw [abs_of_neg (by linarith : ρ.re - 1 < 0)] at hh
    linarith

/-! ## §3 The local defect at `p = 2`: the photon off the circle, the cusp lines on it -/

/-- **The photon's Ihara pencil at `2`** factors: `1 − 3u + 2u² = (1 − u)(1 − 2u)`; its roots are `1` and `½`. -/
theorem photon_pencil_roots (u : ℂ) :
    1 - (3 : ℂ) * u + (2 : ℂ) * u ^ 2 = 0 ↔ u = 1 ∨ u = 1 / 2 := by
  constructor
  · intro h
    have hfac : (1 - u) * (1 - 2 * u) = 0 := by linear_combination h
    rcases mul_eq_zero.mp hfac with h1 | h2
    · left; linear_combination -h1
    · right; linear_combination -h2 / 2
  · rintro (rfl | rfl) <;> ring

/-- The photon's roots are **off** the circle `2|u|² = 1` by the factor `2` in each direction (weights `0` and `2`),
with product `1` — the Frobenius `diag(1, 2)/√2` has determinant one and is not unitary. -/
theorem photon_roots_off_circle :
    (2 : ℝ) * Complex.normSq (1 : ℂ) = 2 ∧ (2 : ℝ) * Complex.normSq ((1 : ℂ) / 2) = 1 / 2 ∧
      ((2 : ℝ) * Complex.normSq (1 : ℂ)) * ((2 : ℝ) * Complex.normSq ((1 : ℂ) / 2)) = 1 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp

/-- Under `u = 2^{−s}`, the photon's roots are at `Re s = 0` and `Re s = 1` — the weights of `H⁰ ⊕ H²`. -/
theorem photon_roots_re (s : ℂ) :
    ((2 : ℂ) ^ (-s) = 1 → s.re = 0) ∧ ((2 : ℂ) ^ (-s) = 1 / 2 → s.re = 1) := by
  have hn : ‖(2 : ℂ) ^ (-s)‖ = (2 : ℝ) ^ (-s).re := by
    have h2 : (2 : ℂ) = ((2 : ℝ) : ℂ) := by norm_num
    rw [h2, Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num : (0 : ℝ) < 2)]
  constructor
  · intro h
    rw [h] at hn
    simp only [norm_one] at hn
    have h0 : (2 : ℝ) ^ (0 : ℝ) = (2 : ℝ) ^ (-s).re := by rw [Real.rpow_zero]; exact hn
    have hle1 : (0 : ℝ) ≤ (-s).re := (Real.rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).mp h0.le
    have hle2 : (-s).re ≤ (0 : ℝ) := (Real.rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).mp h0.ge
    simp only [Complex.neg_re] at hle1 hle2
    linarith
  · intro h
    rw [h] at hn
    have hnorm : ‖(1 : ℂ) / 2‖ = (2 : ℝ)⁻¹ := by norm_num
    rw [hnorm] at hn
    have heq : (2 : ℝ) ^ (-1 : ℝ) = (2 : ℝ) ^ (-s).re := by
      rw [Real.rpow_neg (by norm_num), Real.rpow_one]; exact hn
    have hle1 : (-1 : ℝ) ≤ (-s).re := (Real.rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).mp heq.le
    have hle2 : (-s).re ≤ (-1 : ℝ) := (Real.rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).mp heq.ge
    simp only [Complex.neg_re] at hle1 hle2
    linarith

/-- **Every cusp line's pencil at `2` has its roots on the circle.** For a real eigenvector `ψ ≠ 0` of `S₂(167)`
with eigenvalue `λ ≠ 3`, every root of `1 − λu + 2u²` satisfies `2‖u‖² = 1` — the sharp Ramanujan bound
(`BrandtUnitary.S2_eigenvalue_abs_bound`, computation-grade) fed to `RuellePencil.pencil_root_on_circle`. -/
theorem cusp_pencil_on_circle_167 (ψ : Fin 15 → ℝ) (hψ : ψ ≠ 0) (lam : ℝ)
    (h : RiemannHypothesis.BrandtTowerWitness.S2_167 *ᵥ ψ = lam • ψ) (h3 : lam ≠ 3)
    (u : ℂ) (hroot : 1 - (lam : ℂ) * u + (2 : ℂ) * u ^ 2 = 0) :
    (2 : ℝ) * Complex.normSq u = 1 := by
  have hb := RHClose.BrandtUnitary.S2_eigenvalue_abs_bound ψ hψ lam h h3
  have hsq : lam ^ 2 ≤ 4 * (2 : ℝ) := by
    have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    nlinarith [sq_abs lam, Real.sqrt_nonneg (2 : ℝ), abs_nonneg lam, hb]
  have hroot' : 1 - (lam : ℂ) * u + ((2 : ℝ) : ℂ) * u ^ 2 = 0 := by push_cast; exact hroot
  exact RHClose.RuellePencil.pencil_root_on_circle (by norm_num : (0 : ℝ) < 2) hsq hroot'

/-- Under `u = 2^{−s}`, every cusp root at `2` has `Re s = ½` (`RuellePencil.circle_iff_re_eq_half`). -/
theorem cusp_pencil_critical_line_167 (ψ : Fin 15 → ℝ) (hψ : ψ ≠ 0) (lam : ℝ)
    (h : RiemannHypothesis.BrandtTowerWitness.S2_167 *ᵥ ψ = lam • ψ) (h3 : lam ≠ 3)
    (s : ℂ) (hroot : 1 - (lam : ℂ) * (2 : ℂ) ^ (-s) + (2 : ℂ) * ((2 : ℂ) ^ (-s)) ^ 2 = 0) :
    s.re = 1 / 2 := by
  set u : ℂ := (2 : ℂ) ^ (-s) with hu
  have hcirc : (2 : ℝ) * Complex.normSq u = 1 := cusp_pencil_on_circle_167 ψ hψ lam h h3 u hroot
  have hns2 : ‖u‖ ^ 2 = 1 / 2 := by
    rw [Complex.normSq_eq_norm_sq] at hcirc
    linarith
  have hu_nonneg : 0 ≤ ‖u‖ := norm_nonneg u
  have h1 : ‖u‖ = Real.sqrt (1 / 2) := by rw [← hns2, Real.sqrt_sq hu_nonneg]
  have h2 : ‖u‖ = 1 / Real.sqrt 2 := by
    rw [h1, show (1 : ℝ) / 2 = (2 : ℝ)⁻¹ by norm_num, Real.sqrt_inv, one_div]
  exact (RHClose.RuellePencil.circle_iff_re_eq_half (by norm_num : (1 : ℝ) < 2) s).mp h2

end

end RHClose.PhotonLine
