-- VENDORED from intake/raw/plans_2026-11-01/paths/Casimir.lean@90aab53f (whole file; commit 90aab53f, Casimir floor, rh_iff_casimir_floor): the module laid out at Gate A as Plans.Nov01.PathsCasimir, minus the
-- declarations frozen in [], namespaces {'ConnesVS': 'RH.ConnesVS', 'Doubling': 'RH.Doubling'} applied, node theorems renamed `_vendored`.
-- Generator: scripts/pipeline/vendor.py unit42. Do not edit; regenerate.
import Vendor.Nov01.Ramanujan167
import Vendor.Nov01.Cert41
import Vendor.Nov01.Cert83
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Definitions.Def_RH_Thesis_GraphCasimir

/-!
# Door 8, the Casimir path (2026-11-01)
Tom: "lets start looking for solutions for RH", "I want you to carve new proofpaths and explore it", "not sage".

`C(s) = s(1 − s)` (the sealed `RH.Thesis.GraphCasimir.casimir`). The photon sits at `C = 0`; the critical line is the floor
`C ∈ ℝ, C ≥ ¼` (`casimir_floor_iff`). Mathlib's `RiemannHypothesis` is "every nontrivial zero is on the floor"
(`rh_iff_casimir_floor_vendored`; the sealed `rh_iff_casimir_ge_quarter` is the same for the thesis's RH). The sealed Ramanujan
certificates put every photon-free Ihara root `2^{-s}` of B₂(167) and B₂(41) on the floor (`casimir_floor_167`,
`casimir_floor_41_vendored`). The floor is closed, so `CasimirTransfer` (every zero a Casimir limit of floor points) gives RH
(`rh_of_casimirTransfer`). The transfer is RH-strength: lifting `u = 2^{-s}` (period `2πi/log 2`) gives floor points at
every height, but not the real part; the content left is a trace-formula reason for the convergence.
-/

namespace RH.Paths.Casimir

open Complex Filter Matrix

open RH.Thesis.GraphCasimir (casimir)

theorem casimir_re (s : ℂ) : (casimir s).re = s.re - s.re ^ 2 + s.im ^ 2 := by
  simp [casimir, Complex.mul_re]; ring

theorem casimir_im (s : ℂ) : (casimir s).im = s.im * (1 - 2 * s.re) := by
  simp [casimir, Complex.mul_im]; ring

theorem casimir_floor_iff (s : ℂ) : ((casimir s).im = 0 ∧ 1 / 4 ≤ (casimir s).re) ↔ s.re = 1 / 2 := by
  rw [casimir_re, casimir_im]
  constructor
  · rintro ⟨him, hre⟩
    rcases mul_eq_zero.mp him with h | h
    · rw [h] at hre; nlinarith [sq_nonneg (s.re - 1 / 2)]
    · linarith
  · intro h
    refine ⟨by rw [h]; ring, by rw [h]; nlinarith [sq_nonneg s.im]⟩

theorem rh_iff_casimir_floor_vendored : RiemannHypothesis ↔
    ∀ s : ℂ, riemannZeta s = 0 → (¬∃ n : ℕ, s = -2 * (n + 1)) → s ≠ 1 →
      (casimir s).im = 0 ∧ 1 / 4 ≤ (casimir s).re := by
  unfold RiemannHypothesis
  simp only [casimir_floor_iff]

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


/-- **The graph Casimir floor at 167.** Every Ihara root `u = 2^{-s}` of a photon-free eigenvalue of `B₂(167)` has
`C(s)` real and `≥ ¼` (from the sealed Ramanujan certificate). -/
theorem casimir_floor_167 (v : Fin 15 → ℝ) (lam : ℝ)
    (hv : RH.Thesis.Ramanujan167.brandt167.map (Int.cast : ℤ → ℝ) *ᵥ v = lam • v)
    (hperp : (fun i => (RH.Thesis.Ramanujan167.mass167 i : ℝ)) ⬝ᵥ v = 0) (hne : v ≠ 0) (s : ℂ)
    (hs : 2 * ((2 : ℂ) ^ (-s)) ^ 2 - lam * (2 : ℂ) ^ (-s) + 1 = 0) :
    (casimir s).im = 0 ∧ 1 / 4 ≤ (casimir s).re :=
  (casimir_floor_iff s).mpr (re_half_of_normSq s
    (RH.Thesis.Ramanujan167.brandt167_ihara_rh_vendored v lam hv hperp hne _ hs))

/-- The graph Casimir floor at 41. -/
theorem casimir_floor_41_vendored (v : Fin 4 → ℝ) (lam : ℝ)
    (hv : RH.Thesis.Cert41.brandt.map (Int.cast : ℤ → ℝ) *ᵥ v = lam • v)
    (hperp : (fun i => (RH.Thesis.Cert41.mass i : ℝ)) ⬝ᵥ v = 0) (hne : v ≠ 0) (s : ℂ)
    (hs : 2 * ((2 : ℂ) ^ (-s)) ^ 2 - lam * (2 : ℂ) ^ (-s) + 1 = 0) :
    (casimir s).im = 0 ∧ 1 / 4 ≤ (casimir s).re :=
  (casimir_floor_iff s).mpr (re_half_of_normSq s
    (RH.Thesis.Cert41.brandt_ihara_rh_vendored v lam hv hperp hne _ hs))

/-- **The carved path, open hypothesis.** Every nontrivial zero is a Casimir-coordinate limit of floor points
(for instance graph Ihara roots across a tower of levels). -/
def CasimirTransfer : Prop :=
  ∀ s : ℂ, riemannZeta s = 0 → (¬∃ n : ℕ, s = -2 * (n + 1)) → s ≠ 1 →
    ∃ t : ℕ → ℂ, (∀ k, (casimir (t k)).im = 0 ∧ 1 / 4 ≤ (casimir (t k)).re) ∧
      Tendsto (fun k => casimir (t k)) atTop (nhds (casimir s))

/-- The floor is closed, so a Casimir transfer gives RH. -/
theorem rh_of_casimirTransfer (h : CasimirTransfer) : RiemannHypothesis := by
  rw [rh_iff_casimir_floor_vendored]
  intro s hz htriv hne
  obtain ⟨t, hfloor, hlim⟩ := h s hz htriv hne
  have hre : Tendsto (fun k => (casimir (t k)).re) atTop (nhds (casimir s).re) :=
    (Complex.continuous_re.tendsto _).comp hlim
  have him : Tendsto (fun k => (casimir (t k)).im) atTop (nhds (casimir s).im) :=
    (Complex.continuous_im.tendsto _).comp hlim
  refine ⟨?_, ge_of_tendsto hre (Eventually.of_forall fun k => (hfloor k).2)⟩
  have h0 : (fun k => (casimir (t k)).im) = fun _ => (0 : ℝ) := funext fun k => (hfloor k).1
  rw [h0] at him
  exact (tendsto_nhds_unique tendsto_const_nhds him).symm_vendored

end RH.Paths.Casimir
