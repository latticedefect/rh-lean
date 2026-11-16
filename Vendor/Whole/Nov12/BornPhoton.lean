-- VENDORED from intake/raw/plans_2026-11-12/born_photon/BornPhoton.lean@c72f4546 (whole file, sealed as it is; source sha256 ee1199cbe95a4a39231248e0cc1dd0d00b6eebcc9a37a6177e7e67550aab2856): only the import lines are mapped to the
-- build's modules.
-- Generator: scripts/seal_whole.py. Do not edit; regenerate.
-- rh-lean's own. Builds on the intake module `BornFloor` (the thesis's `BrandtLevel`, `satakeAngle`, `bornWitness`,
-- copied unchanged there) and the sealed `RH.Thesis` definitions.
import Vendor.Whole.Nov11.BornFloor
import Theorems.Thm_RH_Thesis_Base_window_hasCompactSupport

/-!
# The Born witness with the photon at its exact angle

The thesis's Born witness puts each Hecke-2 eigenvalue `t` at the Satake angle `arccos(t/(2√q))` and adds `2 ĝ(θ)²`.
For the photon `t = q + 1` the argument is `cosh(½ log q) > 1` (`satakeU_photon`), outside the range of `arccos`, which
Mathlib clamps to `0`: so the photon lands at frequency `0` and contributes `2 ĝ(0)² = 2 (∫ g)²`, the floor of
`RH.BornFloor.bornWitness_photon_floor`. That is an artefact of the clamp, not of the Brandt data.

The exact angle of an eigenvalue above the Ramanujan bound is imaginary: `t/(2√q) = cosh φ`, `φ = log(u + √(u² − 1))`.
In units of `log q` (the thesis's own runs 376, 377 rescale by `log 2`, the Hecke prime) the photon's is
`φ / log q = 1/2` (`imFreq_photon`), and its term is `(∫ g(w) cosh(w/2) dw)²` (`termExact_photon`). For an even window
that is `M₀(g)²`, the pole moment (`integral_cosh_eq_poleMoment`), so in the fixed witness `bornWitnessExact` the photon
contributes `2 M₀(g)²`, exactly the pole term of `weilForm` (`bornWitnessExact_photon`, `weilForm_pole_split`), and `0` on
pole-free windows (`bornWitnessExact_photon_poleFree`). This is the photon identity of the sealed DAG
(`RH.CascadeBridge.photon_carries_zeta`: the photon's eigenvalues `σ₁(n)` carry `ζ(s) ζ(s − 1)`;
`RH.Hammer.WeilCohnElkies.photon_reads_pole`: the photon kernel reads `π M₀²`) applied to the Born witness.
-/

set_option autoImplicit false
noncomputable section

namespace RH.BornPhoton

open RH.Thesis RH.BornFloor MeasureTheory

/-- The Satake parameter `u = t/(2√q)`. -/
def satakeU (q t : ℝ) : ℝ := t / (2 * Real.sqrt q)

/-- **The photon's parameter is `cosh(½ log q)`**: `(q + 1)/(2√q) = cosh(½ log q)`. Proof path: the photon lies above the
Ramanujan bound, so `arccos` clamps it. -/
theorem satakeU_photon {q : ℝ} (hq : 0 < q) : satakeU q (q + 1) = Real.cosh (Real.log q / 2) := by
  have hs := Real.sqrt_pos.mpr hq
  have h2 := Real.sq_sqrt hq.le
  unfold satakeU
  rw [← Real.log_sqrt hq.le, Real.cosh_eq, Real.exp_neg, Real.exp_log hs]
  field_simp
  nlinarith [h2]

/-- The imaginary frequency of an eigenvalue above the bound, in units of `log q`: `log(u + √(u² − 1)) / log q`. -/
def imFreq (q t : ℝ) : ℝ := Real.log (satakeU q t + Real.sqrt (satakeU q t ^ 2 - 1)) / Real.log q

/-- One eigenvalue's term at its exact angle: `ĝ(arccos u / log q)²` within the Ramanujan bound `u ≤ 1`,
`(∫ g(w) cosh(φ w) dw)²` with `φ = imFreq q t` above it. -/
def termExact (q t : ℝ) (g : ℝ → ℝ) : ℝ :=
  if satakeU q t ≤ 1 then cosTransform g (Real.arccos (satakeU q t) / Real.log q) ^ 2
  else (∫ w, g w * Real.cosh (imFreq q t * w)) ^ 2

/-- **The fixed Born witness**: every Hecke-2 eigenvalue at its exact Satake angle, frequencies in units of `log q`. -/
def bornWitnessExact (bl : BrandtLevel) (g : ℝ → ℝ) : ℝ :=
  2 * ∑ i, termExact (bl.qp1 - 1) ((bl.Tm_hermitian 2).eigenvalues i) g

/-- **The photon's frequency is `1/2`.** -/
theorem imFreq_photon {q : ℝ} (hq : 1 < q) : imFreq q (q + 1) = 1 / 2 := by
  have hl : 0 < Real.log q := Real.log_pos hq
  have hl2 : 0 < Real.log q / 2 := by linarith
  unfold imFreq
  rw [satakeU_photon (by linarith)]
  have hsh : Real.cosh (Real.log q / 2) ^ 2 - 1 = Real.sinh (Real.log q / 2) ^ 2 := by
    rw [Real.cosh_sq]; ring
  rw [hsh, Real.sqrt_sq (Real.sinh_pos_iff.mpr hl2).le, Real.cosh_add_sinh, Real.log_exp]
  field_simp

/-- **The photon's term at its exact angle** is `(∫ g(w) cosh(w/2) dw)²`. -/
theorem termExact_photon {q t : ℝ} (hq : 1 < q) (ht : t = q + 1) (g : ℝ → ℝ) :
    termExact q t g = (∫ w, g w * Real.cosh (w / 2)) ^ 2 := by
  subst ht
  have hl : Real.log q / 2 ≠ 0 := by have := Real.log_pos hq; linarith
  have hu : ¬ satakeU q (q + 1) ≤ 1 := by
    rw [satakeU_photon (by linarith), not_le]
    exact Real.one_lt_cosh.mpr hl
  unfold termExact
  rw [if_neg hu, imFreq_photon hq]
  congr 2
  funext w
  ring_nf

/-- For an even `g` with `g(w) e^{−w/2}` integrable, `∫ g(w) cosh(w/2) dw = M₀(g)`, the pole moment. -/
theorem integral_cosh_eq_poleMoment {g : ℝ → ℝ} (hev : ∀ w, g (-w) = g w)
    (hi : Integrable (fun w => g w * Real.exp (-w / 2))) :
    ∫ w, g w * Real.cosh (w / 2) = poleMoment g := by
  have hflip : ∫ w, g w * Real.exp (w / 2) = ∫ w, g w * Real.exp (-w / 2) := by
    have := integral_neg_eq_self (fun w => g w * Real.exp (-w / 2)) volume
    simp only [hev, neg_neg] at this
    rw [← this]
  have hi' : Integrable (fun w => g w * Real.exp (w / 2)) := by
    refine hi.comp_neg.congr (Filter.Eventually.of_forall fun w => ?_)
    simp only [hev, neg_neg]
  have hpt : (fun w => g w * Real.cosh (w / 2))
      = fun w => (g w * Real.exp (w / 2) + g w * Real.exp (-w / 2)) / 2 := by
    funext w; rw [Real.cosh_eq]; ring_nf
  unfold poleMoment
  rw [hpt, integral_div, integral_add hi' hi, hflip]
  ring

/-- A window's `g(w) e^{−w/2}` is integrable (continuous with compact support). -/
theorem window_integrable_exp {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) :
    Integrable (fun w => g w * Real.exp (-w / 2)) := by
  have hc : HasCompactSupport g := RH.Thesis.Base.window_hasCompactSupport hg
  have hcont : Continuous (fun w => g w * Real.exp (-w / 2)) :=
    hg.smooth.continuous.mul (Real.continuous_exp.comp (continuous_neg.div_const 2))
  exact hcont.integrable_of_hasCompactSupport (hc.mul_right)

/-- The pole term of the Weil form: `weilForm x g = 2 M₀(g)² + ((1/π)∫ ĝ² k − 2 Σ Λ(n) n^{−1/2} A_g(log n))`. -/
theorem weilForm_pole_split (x : ℝ) (g : ℝ → ℝ) :
    weilForm x g = 2 * poleMoment g ^ 2
      + ((1 / Real.pi) * (∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ ^ 2 * archKernel τ) - 2 * primeComb x g) := by
  unfold weilForm; ring

/-- **The fixed Born witness has no photon floor: its photon term is the Weil form's pole term.** For a level with
scale `q = qp1 − 1 > 1` and a window `g`, the photon eigenvalue's term of `bornWitnessExact` is `2 M₀(g)²`, the first
term of `weilForm_pole_split`. Proof path: the Born–Brandt route's photon matches `ζ`'s pole exactly; what is left to
match is the cusp part. -/
theorem bornWitnessExact_photon (bl : BrandtLevel) (hq : 2 < bl.qp1) {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) :
    ∃ i, (bl.Tm_hermitian 2).eigenvalues i = bl.qp1 ∧
      2 * termExact (bl.qp1 - 1) ((bl.Tm_hermitian 2).eigenvalues i) g = 2 * poleMoment g ^ 2 := by
  obtain ⟨i, hi⟩ := photon_eigenvalue bl
  refine ⟨i, hi, ?_⟩
  rw [termExact_photon (q := bl.qp1 - 1) (by linarith) (by rw [hi]; ring),
    integral_cosh_eq_poleMoment hg.even (window_integrable_exp hg)]

/-- **On a pole-free window the photon contributes nothing.** -/
theorem bornWitnessExact_photon_poleFree (bl : BrandtLevel) (hq : 2 < bl.qp1) {x : ℝ} {g : ℝ → ℝ}
    (hg : IsWindow x g) (hM : poleMoment g = 0) :
    ∃ i, (bl.Tm_hermitian 2).eigenvalues i = bl.qp1 ∧
      termExact (bl.qp1 - 1) ((bl.Tm_hermitian 2).eigenvalues i) g = 0 := by
  obtain ⟨i, hi, h⟩ := bornWitnessExact_photon bl hq hg
  refine ⟨i, hi, ?_⟩
  rw [hM] at h
  linarith

/-- **Where the old floor came from**: the thesis's angle of the photon is `arccos(cosh(½ log q)) = 0`. -/
theorem old_photon_angle {q : ℝ} (hq : 1 < q) : satakeAngle q (q + 1) = 0 := by
  have := satakeAngle_photon (qp1 := q + 1) (by linarith)
  simpa using this

end RH.BornPhoton

#print axioms RH.BornPhoton.satakeU_photon
#print axioms RH.BornPhoton.imFreq_photon
#print axioms RH.BornPhoton.termExact_photon
#print axioms RH.BornPhoton.integral_cosh_eq_poleMoment
#print axioms RH.BornPhoton.window_integrable_exp
#print axioms RH.BornPhoton.weilForm_pole_split
#print axioms RH.BornPhoton.bornWitnessExact_photon
#print axioms RH.BornPhoton.bornWitnessExact_photon_poleFree
#print axioms RH.BornPhoton.old_photon_angle
