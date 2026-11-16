-- VENDORED from intake/raw/plans_2026-11-11/born_floor/BornFloor.lean@f64113f7 (whole file, sealed as it is; source sha256 b71008260b435f90ae5a800b6b039338b276fe351aee5bb792c9055286f0c2ee): only the import lines are mapped to the
-- build's modules.
-- Generator: scripts/seal_whole.py. Do not edit; regenerate.
-- `BrandtLevel`, `satakeAngle`, `finiteZeroSide`, `bornWitness` are copied from the thesis files
-- `intake/raw/thesis_rh/lean_rh_final/RiemannHypothesis/BrandtTowerWitness.lean` (l.182–195, the structure) and
-- `intake/raw/thesis_rh/lean_rh_final/RiemannHypothesis/FiniteBornPositivity.lean` (l.144, 173–174, 189–191), unchanged
-- except the namespace; `cosTransform`, `weilForm`, `IsWindow` are the sealed `RH.Thesis` definitions, whose text is the
-- thesis's `RiemannHypothesis/WeilForm.lean` definitions. Everything else is rh-lean's own.
import Mathlib
import Definitions.Def_RH_Thesis_WeilForm

/-!
# The photon floor of the Born witness

The thesis's Born witness of a Brandt level is `bornWitness bl g = 2 Σᵢ ĝ(θᵢ)²`, the `θᵢ` the Satake angles
`arccos(tᵢ / (2√q))` of the Hecke-2 eigenvalues `tᵢ` at scale `q = qp1 − 1`. The photon is an eigenvector with eigenvalue
`qp1` (the field `ward`), and for `qp1 > 1` its Satake angle is `0` (`satakeAngle_photon`), so

* `bornWitness_photon_floor`: `2 (∫ g)² ≤ bornWitness bl g` for every level with `qp1 > 1`;
* `bornWitness_degenerate`: for `qp1 ≤ 1` every angle is `π/2` and `bornWitness bl g = 2 · dim · ĝ(π/2)²`;
* **`born_tower_floor`**, **`weilForm_ge_of_born_tower`**: if the Born witnesses of a tower of levels with `qp1 > 1`
  converge to `weilForm x g`, then `2 (∫ g)² ≤ weilForm x g`. The thesis's `scaffold_born_tower_transfer` asks for such
  a tower at every window of every level `x ≥ bathtubThreshold`; along levels with `qp1 > 1` (every Brandt level, where
  `qp1 = ℓ + 1`) it forces this inequality at every such window.
-/

set_option autoImplicit false
noncomputable section

namespace RH.BornFloor

open Matrix Filter Topology RH.Thesis

/-! ## The thesis's objects -/

/-- The thesis's Brandt level: a Hermitian Hecke family with the photon eigenvector of `Tm 2` at eigenvalue `qp1`. -/
structure BrandtLevel where
  dim : ℕ
  p : ℕ
  Tm : ℕ → Matrix (Fin dim) (Fin dim) ℝ
  Tm_hermitian : ∀ m, (Tm m).IsHermitian
  qp1 : ℝ
  photonVec : Fin dim → ℝ
  photonVec_ne_zero : photonVec ≠ 0
  ward : Tm 2 *ᵥ photonVec = qp1 • photonVec

/-- The Satake angle `arccos(t / (2√q))`. -/
def satakeAngle (q t : ℝ) : ℝ := Real.arccos (t / (2 * Real.sqrt q))

/-- `2 Σᵢ ĝ(θᵢ)²` over a finite family of angles. -/
def finiteZeroSide (g : ℝ → ℝ) {k : ℕ} (θ : Fin k → ℝ) : ℝ :=
  2 * ∑ i, cosTransform g (θ i) ^ 2

/-- The Born witness: `finiteZeroSide` over the Satake angles of the Hecke-2 eigenvalues at scale `qp1 − 1`. -/
def bornWitness (bl : BrandtLevel) (g : ℝ → ℝ) : ℝ :=
  finiteZeroSide g (fun i : Fin bl.dim => satakeAngle (bl.qp1 - 1) ((bl.Tm_hermitian 2).eigenvalues i))

/-! ## The photon's angle -/

/-- `ĝ(0) = ∫ g`. -/
theorem cosTransform_zero (g : ℝ → ℝ) : cosTransform g 0 = ∫ w, g w := by
  simp [cosTransform]

/-- The photon eigenvalue `qp1` is one of the Hecke-2 eigenvalues. Proof path: the photon enters the Born witness. -/
theorem photon_eigenvalue (bl : BrandtLevel) : ∃ i, (bl.Tm_hermitian 2).eigenvalues i = bl.qp1 := by
  have hmem : bl.qp1 ∈ spectrum ℝ (bl.Tm 2) := by
    rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not,
      ← Matrix.exists_mulVec_eq_zero_iff]
    refine ⟨bl.photonVec, bl.photonVec_ne_zero, ?_⟩
    rw [Matrix.sub_mulVec, bl.ward, Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec, Matrix.one_mulVec,
      sub_self]
  rw [(bl.Tm_hermitian 2).spectrum_real_eq_range_eigenvalues] at hmem
  obtain ⟨i, hi⟩ := hmem
  exact ⟨i, hi⟩

/-- For `qp1 > 1` the photon's Satake angle is `0`: `qp1 ≥ 2√(qp1 − 1)`. Proof path: the photon contributes `ĝ(0)²`. -/
theorem satakeAngle_photon {qp1 : ℝ} (h : 1 < qp1) : satakeAngle (qp1 - 1) qp1 = 0 := by
  unfold satakeAngle
  rw [Real.arccos_eq_zero]
  have hq : 0 < qp1 - 1 := by linarith
  have hs : 0 < Real.sqrt (qp1 - 1) := Real.sqrt_pos.mpr hq
  have hsq : Real.sqrt (qp1 - 1) ^ 2 = qp1 - 1 := Real.sq_sqrt hq.le
  rw [le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg (Real.sqrt (qp1 - 1) - 1)]

/-! ## The floor -/

/-- **The photon floor.** For a level with `qp1 > 1`, `2 (∫ g)² ≤ bornWitness bl g`. Proof path: the Born witness can
never fall below the photon's term. -/
theorem bornWitness_photon_floor (bl : BrandtLevel) (h : 1 < bl.qp1) (g : ℝ → ℝ) :
    2 * (∫ w, g w) ^ 2 ≤ bornWitness bl g := by
  obtain ⟨i, hi⟩ := photon_eigenvalue bl
  have hθ : satakeAngle (bl.qp1 - 1) ((bl.Tm_hermitian 2).eigenvalues i) = 0 := by
    rw [hi]
    exact satakeAngle_photon h
  have hle := Finset.single_le_sum
    (f := fun j => cosTransform g (satakeAngle (bl.qp1 - 1) ((bl.Tm_hermitian 2).eigenvalues j)) ^ 2)
    (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  simp only [hθ, cosTransform_zero] at hle
  unfold bornWitness finiteZeroSide
  linarith

/-- For `qp1 ≤ 1` the scale `√(qp1 − 1)` is `0`, every angle is `arccos 0 = π/2`, and
`bornWitness bl g = 2 · dim · ĝ(π/2)²`. Proof path: the levels the floor does not cover. -/
theorem bornWitness_degenerate (bl : BrandtLevel) (h : bl.qp1 ≤ 1) (g : ℝ → ℝ) :
    bornWitness bl g = 2 * bl.dim * cosTransform g (Real.pi / 2) ^ 2 := by
  have hs : Real.sqrt (bl.qp1 - 1) = 0 := Real.sqrt_eq_zero'.mpr (by linarith)
  simp only [bornWitness, finiteZeroSide, satakeAngle, hs, mul_zero, div_zero, Real.arccos_zero,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- **A Born tower cannot converge below the floor.** If the Born witnesses of levels with `qp1 > 1` converge to `L`,
then `2 (∫ g)² ≤ L`. Proof path: the limit keeps the floor. -/
theorem born_tower_floor {bl : ℕ → BrandtLevel} (hq : ∀ᶠ N in atTop, 1 < (bl N).qp1) {g : ℝ → ℝ} {L : ℝ}
    (h : Tendsto (fun N => bornWitness (bl N) g) atTop (𝓝 L)) : 2 * (∫ w, g w) ^ 2 ≤ L :=
  ge_of_tendsto h (hq.mono fun N hN => bornWitness_photon_floor (bl N) hN g)

/-- **What the Born transfer forces.** If, at a window `g` of level `x`, the Born witnesses of a tower of levels with
`qp1 > 1` converge to `weilForm x g` (the conclusion of the thesis's `scaffold_born_tower_transfer`, along such levels),
then `2 (∫ g)² ≤ weilForm x g`. Proof path: a necessary condition for the Born route's one open input. -/
theorem weilForm_ge_of_born_tower {x : ℝ} {g : ℝ → ℝ} {bl : ℕ → BrandtLevel} (hq : ∀ N, 1 < (bl N).qp1)
    (h : Tendsto (fun N => bornWitness (bl N) g) atTop (𝓝 (weilForm x g))) :
    2 * (∫ w, g w) ^ 2 ≤ weilForm x g :=
  born_tower_floor (Eventually.of_forall hq) h

end RH.BornFloor

#print axioms RH.BornFloor.cosTransform_zero
#print axioms RH.BornFloor.photon_eigenvalue
#print axioms RH.BornFloor.satakeAngle_photon
#print axioms RH.BornFloor.bornWitness_photon_floor
#print axioms RH.BornFloor.bornWitness_degenerate
#print axioms RH.BornFloor.born_tower_floor
#print axioms RH.BornFloor.weilForm_ge_of_born_tower
