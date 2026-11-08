-- VENDORED from intake/raw/plans_2026-11-01/span/Span.lean@84795f27 (whole file; commit 84795f27, scaffold_Tm167 and free_representation_iff): the module laid out at Gate A as Plans.Nov01.Span, minus the
-- declarations frozen in ['Def_RH_DoorsMisc_Span'], namespaces {'ConnesVS': 'RH.ConnesVS', 'Doubling': 'RH.Doubling'} applied, node theorems renamed `_vendored`.
-- Generator: scripts/pipeline/vendor.py unit42. Do not edit; regenerate.
import Mathlib
import Vendor.Nov01.RicciBrandt.BrandtData
import Definitions.Def_RH_Thesis_DelignePSD167
import Definitions.Def_RH_DoorsMisc_Span

/-
# Span.lean — what the span audit could prove (2026-11-01)

Audit: `SPAN_AUDIT.md` (this folder). Nothing here proves RH or any RH-strength statement.

* Part A. `scaffold_Tm167_vendored`, an `ax-iom` of the thesis file
  `intake/raw/thesis_rh/lean_rh_final/RiemannHypothesis/BrandtTowerWitness.lean` (l.360), is a theorem:
  its statement only asks for SOME Hermitian family `Tm` with `Tm 2 = S2_167`, and the constant family works.
  Ported by copy-and-fix from that file (`sqrtW167`, `S2_167`, `B167R_eichler_entry_vendored`, `S2_167_isHermitian_vendored`)
  onto the sealed `RH.Thesis.BrandtData` / `RH.Thesis.DelignePSD167` definitions. No RH content: the content of the
  scaffold chain is `scaffold_stable_tower_law`, which is RH-strength (see the audit).
* Part B. Three verdict certificates: abstract lemmas that turn "RH-STRENGTH because the free data encode the answer"
  and "FALSE because the constant is too large" into Lean statements.
  - `free_scale_match_iff_vendored`: if each rung carries a nonnegative, degree-2 homogeneous form that is not identically zero,
    then "some choice of vectors makes form − target → 0" is EQUIVALENT to "lim target ≥ 0". This is the shape of
    `GoldenPrimeWaveDirichletMatch` / `ResidualMatch` / `Closure` and of `TowerLimitIdentity`: the Hecke data drop out.
  - `free_representation_iff_vendored`: "W = ‖A‖² − ‖K A‖² with ‖K‖ ≤ c < 1 for some free A, K" is EQUIVALENT to `W ≥ 0`.
    This is the shape of `zeta_ne_zero_of_golden_fold` / `photon_double` / `rh_of_photon_payment`.
  - `tolerant_gap_vendored`: the fields of `TolerantBrandtWindowTransfer` (Ramanujan at `q = 2`, retention `3/4`, budget) force
    `E ≥ (3/4)(3 − 2√2)·Var` with `(3/4)(3 − 2√2) > 1/8`: a gap strictly above the sharp `1/8`.
-/
namespace RH.Span

open Matrix Filter Topology

/-! ## Part A. `scaffold_Tm167_vendored` is a theorem -/

section Scaffold

open RH.Thesis




theorem sqrtW167_pos_vendored (i : Fin 15) : 0 < sqrtW167 i :=
  Real.sqrt_pos.mpr (by exact_mod_cast BrandtData.eichlerWeights_pos i)

theorem sqrtW167_sq_vendored (i : Fin 15) :
    sqrtW167 i * sqrtW167 i = (BrandtData.eichlerWeights i : ℝ) :=
  Real.mul_self_sqrt (by exact_mod_cast (BrandtData.eichlerWeights_pos i).le)




theorem S2_167_apply_vendored (i j : Fin 15) :
    S2_167 i j = (sqrtW167 i)⁻¹ * DelignePSD167.B167R i j * sqrtW167 j := by
  simp [S2_167, Matrix.mul_diagonal, Matrix.diagonal_mul]

/-- The `ℝ`-cast Eichler relation, entrywise: `B i j · w j = w i · B j i`. -/
theorem B167R_eichler_entry_vendored (i j : Fin 15) :
    DelignePSD167.B167R i j * (BrandtData.eichlerWeights j : ℝ) =
      (BrandtData.eichlerWeights i : ℝ) * DelignePSD167.B167R j i := by
  have h : BrandtData.B167 i j * BrandtData.eichlerWeights j =
      BrandtData.eichlerWeights i * BrandtData.B167 j i := by
    have h1 := congrFun (congrFun BrandtData.B167_eichler_relation i) j
    unfold BrandtData.D167 at h1
    rwa [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.transpose_apply] at h1
  have hcast : ((BrandtData.B167 i j * BrandtData.eichlerWeights j : ℤ) : ℝ)
      = ((BrandtData.eichlerWeights i * BrandtData.B167 j i : ℤ) : ℝ) := by
    exact_mod_cast h
  push_cast at hcast
  unfold DelignePSD167.B167R
  simpa [Matrix.map_apply] using hcast

/-- `S₂` is Hermitian (thesis `S2_167_isHermitian_vendored`). -/
theorem S2_167_isHermitian_vendored : S2_167.IsHermitian := by
  unfold Matrix.IsHermitian
  rw [Matrix.conjTranspose_eq_transpose_of_trivial]
  ext i j
  rw [Matrix.transpose_apply, S2_167_apply_vendored, S2_167_apply_vendored]
  have he := B167R_eichler_entry_vendored i j
  have hsi : sqrtW167 i ^ 2 = (BrandtData.eichlerWeights i : ℝ) := by
    rw [sq]; exact sqrtW167_sq_vendored i
  have hsj : sqrtW167 j ^ 2 = (BrandtData.eichlerWeights j : ℝ) := by
    rw [sq]; exact sqrtW167_sq_vendored j
  have hpi := (sqrtW167_pos_vendored i).ne'
  have hpj := (sqrtW167_pos_vendored j).ne'
  field_simp
  rw [hsi, hsj]
  linarith [he]

/-- **The thesis ax-iom `scaffold_Tm167_vendored`, proved.** Verbatim statement (namespaces adapted): there is a family of
Hermitian `15 × 15` real matrices whose `m = 2` member is `S2_167`. The constant family is a witness; the ax-iom carried
no numeric content beyond `m = 2` (as its own docstring says), and none is needed. -/
theorem scaffold_Tm167_vendored :
    ∃ Tm : ℕ → Matrix (Fin 15) (Fin 15) ℝ, (∀ m, (Tm m).IsHermitian) ∧ Tm 2 = S2_167 :=
  ⟨fun _ => S2_167, fun _ => S2_167_isHermitian_vendored, rfl⟩

end Scaffold

/-! ## Part B. Verdict certificates -/

section Verdicts

/-- **Free scale makes a "graph-to-analytic match" equivalent to the sign of the analytic limit.**
At each rung `k` a form `Q k` on a real vector space is nonnegative, homogeneous of degree 2 and not identically zero.
For any target sequence `r k → R`: some choice of vectors with `Q k (v k) − r k → 0` exists iff `0 ≤ R`.
Instances: `GoldenPrimeWaveDirichletMatch` (`Q k = primePowerWaveEnergy`, `r k = goldenPolyaLevelResidual`,
`R = energy − Var/8`), `GoldenPrimeWaveResidualMatch`/`Closure` (`Q k = primeWaveGram`), `TowerLimitIdentity`
(`Q k = id` on `ℝ`). So each is equivalent to `SharpGap`/Weil positivity, i.e. RH, and the Hecke data play no role. -/
theorem free_scale_match_iff_vendored {V : ℕ → Type*} [∀ k, AddCommGroup (V k)] [∀ k, Module ℝ (V k)]
    (Q : ∀ k, V k → ℝ) (hQ : ∀ k v, 0 ≤ Q k v) (hhom : ∀ k (t : ℝ) v, Q k (t • v) = t ^ 2 * Q k v)
    (hnz : ∀ k, ∃ w, Q k w ≠ 0) (r : ℕ → ℝ) (R : ℝ) (hr : Tendsto r atTop (𝓝 R)) :
    (∃ v : ∀ k, V k, Tendsto (fun k => Q k (v k) - r k) atTop (𝓝 0)) ↔ 0 ≤ R := by
  constructor
  · rintro ⟨v, hv⟩
    have hlim : Tendsto (fun k => Q k (v k)) atTop (𝓝 R) := by
      have := hv.add hr
      simpa using this
    exact ge_of_tendsto hlim (Eventually.of_forall fun k => hQ k (v k))
  · intro hR
    choose w hw using hnz
    have hpos : ∀ k, 0 < Q k (w k) := fun k => lt_of_le_of_ne (hQ k (w k)) (Ne.symm_vendored (hw k))
    refine ⟨fun k => Real.sqrt (R / Q k (w k)) • w k, ?_⟩
    have hval : ∀ k, Q k (Real.sqrt (R / Q k (w k)) • w k) = R := by
      intro k
      rw [hhom, Real.sq_sqrt (div_nonneg hR (hpos k).le)]
      field_simp [(hpos k).ne']
    simp only [hval]
    have := (tendsto_const_nhds (x := R)).sub hr
    simpa using this

/-- **A free "isometry minus contraction" representation is exactly nonnegativity.** For any `W : X → ℝ` and any
`0 ≤ c ≤ 1`: `W = ‖A‖² − ‖K ∘ A‖²` for some maps `A : X → ℝ`, `K : ℝ → ℝ` with `‖K v‖ ≤ c‖v‖` iff `W ≥ 0`.
Instances: `zeta_ne_zero_of_golden_fold` (`c = φ⁻¹`), and with `K v = ⟨u, v⟩`, `‖u‖ ≤ 1`, `photon_double`.
So these doors are Weil positivity (RH) rewritten; the golden constant adds nothing. -/
theorem free_representation_iff_vendored {X : Type*} (W : X → ℝ) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    (∃ (A : X → ℝ) (K : ℝ → ℝ), (∀ v, ‖K v‖ ≤ c * ‖v‖) ∧ ∀ x, W x = ‖A x‖ ^ 2 - ‖K (A x)‖ ^ 2) ↔
      ∀ x, 0 ≤ W x := by
  constructor
  · rintro ⟨A, K, hK, hW⟩ x
    rw [hW x]
    have h1 : ‖K (A x)‖ ≤ ‖A x‖ :=
      (hK (A x)).trans (by nlinarith [norm_nonneg (A x)])
    nlinarith [norm_nonneg (K (A x))]
  · intro hW
    refine ⟨fun x => Real.sqrt (W x), fun _ => 0, fun v => ?_, fun x => ?_⟩
    · simp only [norm_zero]; positivity
    · simp [Real.sq_sqrt (hW x)]

/-- `3 − 2√2 > 1/6`. -/
theorem three_sub_two_sqrt_two_gt_vendored : (1 / 6 : ℝ) < 3 - 2 * Real.sqrt 2 := by
  have h2 : Real.sqrt 2 < 17 / 12 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  linarith

/-- **The tolerant Brandt window transfer overshoots the sharp gap.** With the sharp Ramanujan consequence
`(3 − 2√2)·N ≤ L` (thesis `sharp_eichlerNormSq_le_two_laplacian`, from the structure's own `ramanujan` field), the
retention `(3/4)·Var ≤ N` and the budget `L ≤ E` give `E ≥ (3/4)(3 − 2√2)·Var`, and `(3/4)(3 − 2√2) > 1/8`.
Hence `TolerantBrandtWindowTransfer` implies a Pólya gap strictly above `1/8`; it is false as soon as one admissible
window has `E/Var < (3/4)(3 − 2√2) ≈ 0.1287` (the thesis measures `E/Var = 0.125`, receipt 369). -/
theorem tolerant_gap_vendored {L N V E : ℝ} (hram : (3 - 2 * Real.sqrt 2) * N ≤ L)
    (hret : (3 / 4 : ℝ) * V ≤ N) (hbud : L ≤ E) :
    (3 / 4 : ℝ) * (3 - 2 * Real.sqrt 2) * V ≤ E ∧ (1 / 8 : ℝ) < (3 / 4) * (3 - 2 * Real.sqrt 2) := by
  have hg := three_sub_two_sqrt_two_gt_vendored
  refine ⟨?_, by linarith⟩
  have hpos : 0 ≤ 3 - 2 * Real.sqrt 2 := by linarith
  nlinarith [mul_le_mul_of_nonneg_left hret hpos]

/-- Corollary in the form used by the audit: if some window has `E < (3/4)(3 − 2√2)·V`, the three
tolerant fields cannot hold for it. -/
theorem not_tolerant_of_window_vendored {L N V E : ℝ}
    (hsmall : E < (3 / 4 : ℝ) * (3 - 2 * Real.sqrt 2) * V) :
    ¬ ((3 - 2 * Real.sqrt 2) * N ≤ L ∧ (3 / 4 : ℝ) * V ≤ N ∧ L ≤ E) := by
  rintro ⟨h1, h2, h3⟩
  exact absurd (tolerant_gap_vendored h1 h2 h3).1 (not_le.mpr hsmall)

end Verdicts

end RH.Span
