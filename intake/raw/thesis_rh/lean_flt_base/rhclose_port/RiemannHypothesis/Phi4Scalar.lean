import RiemannHypothesis.BrandtTowerWitness
import RiemannHypothesis.ZeroSideForm
import RiemannHypothesis.ConfluenceBridges
import RiemannHypothesis.GoldenAlgebra

set_option maxHeartbeats 400000

/-!
# `Phi4Scalar` — the φ⁴ scalar sector in Lean

The BTV anomaly system with its unique canceller, the golden sector on a Brandt level, the
φ⁴-completed witness, and the close statement on the full level form. 2026-09-02.

## The rebuild rule, discharged (terms shown)

Stood on directly, not reproved: `RiemannHypothesis/BrandtTowerWitness.lean` (read whole, this
dispatch) — `BrandtLevel`, `Vec`, `cCoef`, `Zmat`, `eCoef`, `signOp`, `Q5`, `Zmat_isHermitian`,
`finrank_vec`; `RiemannHypothesis/TowerLimit.lean` (read whole) — `TowerLimitIdentity`,
`stability_of_tower_limit`; `RiemannHypothesis/TheSwing.lean` (read whole) — `stability_iff_rh`;
`RiemannHypothesis/ZeroSideForm.lean` (read whole) — `zeroForm`, `zeroForm_eq_weilForm` (both
land at `RiemannHypothesis.zeroForm`/`RiemannHypothesis.zeroForm_eq_weilForm`: the file opens
`namespace RiemannHypothesis` directly, there is no nested `ZeroSideForm` namespace — corrected
here against the dispatch note, which named a `ZeroSideForm.zeroForm_eq_weilForm` that does not
exist under that name); `RiemannHypothesis/ConfluenceBridges.lean` line 78 — `phi_pow4_weld :
Real.goldenRatio ^ 4 + Real.goldenRatio⁻¹ ^ 4 = 7`, reused verbatim as `lucas_four`;
`RiemannHypothesis/GoldenAlgebra.lean` (read whole) — the orbit-a roots `goldenRatio⁻¹` and
`-goldenRatio` of `T² + T − 1` (`orbitA_root_ne_int`), matching the eigenvalues instantiated
below in `goldenSector`; `RiemannHypothesis/SignResolvent.lean` (read whole) — the house idiom
for traces of operator compositions on `Vec n` via `LinearMap.trace_eq_sum_inner` against an
orthonormal basis, reused below for `trace_comp_self_nonneg`; `RiemannHypothesis/
SpectralCalculus.lean` (read whole) — confirms `Vec n := EuclideanSpace ℝ (Fin n)`
(`SpectralBridge.lean` line 143, `abbrev Vec`) and the house convention of feeding matrices to
`Vec`-operators via `Matrix.toEuclideanLin` (`Q5`'s own definition, `BrandtTowerWitness.lean`
line 227, uses exactly this API — matched here for `goldenSector`/`goldenProj`/`G`/`QE`).

New searches for this file's content (terms shown, matching the rebuild rule): `goldenSector`,
`phi4Witness`, `levelForm`, `rh_of_level_identity` — 0 hits anywhere in the tree before this file
(confirmed new, `grep -rn` over `RiemannHypothesis ClassicalRH PrimeNumberTheoremAnd`). The
orthogonal-projection API for this Mathlib pin (`v4.28.0`, checked in `lake-manifest.json`):
`Submodule.starProjection : E →L[𝕜] E` (NOT `Submodule.orthogonalProjection`, which lands in the
subtype `↥K`) together with `Submodule.starProjection_isSymmetric` (`Mathlib/Analysis/
InnerProductSpace/Projection/Basic.lean` lines 181, 582) — grepped for `starProjection` across
the vendored corpus first (0 hits outside Mathlib, confirming the corpus does not already carry
a projector object of its own to reuse) and across Mathlib (found). `HasOrthogonalProjection` is
automatic for every submodule of the finite-dimensional `Vec bl.dim` via `HasOrthogonalProjection.
ofCompleteSpace` + the standard finite-dimensional-submodule-is-complete instance chain — no local
instance is declared below. The `Zmat`-square Hermitian/PSD step uses `Matrix.conjTranspose_mul`
and `Matrix.toEuclideanLin_apply` / `Matrix.toEuclideanLin_apply_piLp_toLp` / `WithLp.ofLp_toLp` /
`WithLp.toLp_smul` (`Mathlib/Analysis/InnerProductSpace/PiL2.lean`, `Mathlib/Analysis/Normed/
Lp/WithLp.lean`) — grepped for `toEuclideanLin.*trace` and `toEuclideanLin_mul`/`toEuclideanLin_pow`
across Mathlib (0 hits: no ready-made "trace of `.toEuclideanLin` on a matrix power" reduction),
so the operator identity `(M^2).toEuclideanLin = M.toEuclideanLin ∘ₗ M.toEuclideanLin` is proved
by hand below (`toEuclideanLin_sq`) from the two `rfl`-lemmas `toEuclideanLin_apply` and
`WithLp.ofLp_toLp` plus `Matrix.mulVec_mulVec`. The Bessel step for `QE_nonneg` uses
`Orthonormal.exists_orthonormalBasis_extension` (`Mathlib/Analysis/InnerProductSpace/PiL2.lean`
line 989) and `Finset.single_le_sum`, exactly the route named in the mandate.

## Tier

Every non-`sorry` declaration below is theorem-grade: pure trio (`propext, Classical.choice,
Quot.sound`), no `sorry`, no `native_decide`, no new `axiom`. Additive only — no existing file is
touched.
-/

namespace RiemannHypothesis.Phi4Scalar

open RiemannHypothesis.BrandtTowerWitness RiemannHypothesis.SpectralBridge Matrix
open scoped InnerProductSpace

/-! ## Part 1 — the BTV anomaly system over ℚ -/

/-- The vacuum-energy anomaly form: `2n_A − 2n_F + n_{s1} + 2n_{s0}`. -/
def btvVacuum (nA nF ns1 ns0 : ℚ) : ℚ := 2 * nA - 2 * nF + ns1 + 2 * ns0

/-- The Euler-density anomaly form: `62n_A + (11/2)n_F + n_{s1} − 28n_{s0}`. -/
def btvEuler (nA nF ns1 ns0 : ℚ) : ℚ := 62 * nA + (11 / 2) * nF + ns1 - 28 * ns0

/-- The Weyl-density anomaly form: `12n_A + 3n_F + n_{s1} − 8n_{s0}`. -/
def btvWeyl (nA nF ns1 ns0 : ℚ) : ℚ := 12 * nA + 3 * nF + ns1 - 8 * ns0

/-- **The Boyle–Turok–Vaibhav field content `(12, 48, 0, 36)` is anomaly-free**: all three forms
vanish there simultaneously. -/
theorem btv_content_anomaly_free :
    btvVacuum 12 48 0 36 = 0 ∧ btvEuler 12 48 0 36 = 0 ∧ btvWeyl 12 48 0 36 = 0 := by
  unfold btvVacuum btvEuler btvWeyl
  norm_num

/-- **Without the dimension-0 scalar the vacuum energy is negative**: `btvVacuum(12,48,0,0) = −72`. -/
theorem btv_without_scalar_vacuum : btvVacuum 12 48 0 0 = -72 := by
  unfold btvVacuum
  norm_num

/-- **The nullspace of the three anomaly forms is the line through `(1,4,0,3)`.** Any content
solving all three equations simultaneously satisfies `n_F = 4n_A`, `n_{s1} = 0`, `n_{s0} = 3n_A` —
the unique (up to scale) canceller shape, of which `(12,48,0,36) = 12 · (1,4,0,3)` is the integral
instance. -/
theorem btv_nullspace_unique (nA nF ns1 ns0 : ℚ)
    (h1 : btvVacuum nA nF ns1 ns0 = 0) (h2 : btvEuler nA nF ns1 ns0 = 0)
    (h3 : btvWeyl nA nF ns1 ns0 = 0) :
    nF = 4 * nA ∧ ns1 = 0 ∧ ns0 = 3 * nA := by
  simp only [btvVacuum, btvEuler, btvWeyl] at h1 h2 h3
  refine ⟨?_, ?_, ?_⟩
  · linear_combination (2 / 5) * h3 - (2 / 15) * h2 - (4 / 15) * h1
  · linear_combination (8 / 15) * h1 - (2 / 15) * h2 + (3 / 5) * h3
  · linear_combination (1 / 10) * h3 - (1 / 15) * h2 - (1 / 30) * h1

/-- **The scalar count, exactly**: `n_{s0} = 3n_A`, `n_F = 4n_A` at the BTV instance, and the
`3/4` ratio `phi4Witness` weights `QE` by. -/
theorem btv_scalar_count : (36 : ℚ) = 3 * 12 ∧ (48 : ℚ) = 4 * 12 ∧ (36 : ℚ) / 48 = 3 / 4 := by
  norm_num

/-- **`L₄ = 7`** (Lucas), reused verbatim from `ConfluenceBridges.phi_pow4_weld` — NOT rebuilt. -/
theorem lucas_four : Real.goldenRatio ^ 4 + Real.goldenRatio⁻¹ ^ 4 = 7 :=
  RiemannHypothesis.ConfluenceBridges.phi_pow4_weld

/-! ## Part 2 — the golden sector on a Brandt level -/

/-- **The golden sector**: the sum of the eigenspaces of the level's Hecke-2 operator at the two
orbit-a roots `φ⁻¹` and `−φ` of `T² + T − 1` (`GoldenAlgebra.orbitA_root_ne_int`). -/
noncomputable def goldenSector (bl : BrandtLevel) : Submodule ℝ (Vec bl.dim) :=
  Module.End.eigenspace (bl.Tm 2).toEuclideanLin Real.goldenRatio⁻¹ ⊔
    Module.End.eigenspace (bl.Tm 2).toEuclideanLin (-Real.goldenRatio)

/-- **The orthogonal projection onto the golden sector**, as a linear endomorphism of `Vec bl.dim`
(`Submodule.starProjection`, finite-dimensional so `HasOrthogonalProjection` is automatic). -/
noncomputable def goldenProj (bl : BrandtLevel) : Vec bl.dim →ₗ[ℝ] Vec bl.dim :=
  ((goldenSector bl).starProjection : Vec bl.dim →ₗ[ℝ] Vec bl.dim)

/-- `goldenProj` is symmetric: it is a `Submodule.starProjection`. -/
theorem goldenProj_isSymmetric (bl : BrandtLevel) : (goldenProj bl).IsSymmetric :=
  (goldenSector bl).starProjection_isSymmetric

/-- **The conjugation of a symmetric operator by a symmetric operator is symmetric.** Used below
for `A := P ∘ Z ∘ P`. -/
private theorem isSymmetric_conj {n : ℕ} {S T : Vec n →ₗ[ℝ] Vec n}
    (hS : S.IsSymmetric) (hT : T.IsSymmetric) : (S ∘ₗ T ∘ₗ S).IsSymmetric := by
  intro a c
  simp only [LinearMap.comp_apply]
  rw [hS, hT, hS]

/-- **The trace of the square of a symmetric operator is nonnegative** — `Tr(A²) = Σᵢ ‖A eᵢ‖² ≥ 0`
over any orthonormal basis, via `LinearMap.trace_eq_sum_inner` (`SignResolvent`'s own idiom). -/
private theorem trace_comp_self_nonneg {n : ℕ} {A : Vec n →ₗ[ℝ] Vec n} (hA : A.IsSymmetric) :
    0 ≤ LinearMap.trace ℝ (Vec n) (A ∘ₗ A) := by
  set b := EuclideanSpace.basisFun (Fin n) ℝ with hbdef
  rw [LinearMap.trace_eq_sum_inner (A ∘ₗ A) b]
  refine Finset.sum_nonneg fun i _ => ?_
  rw [LinearMap.comp_apply, ← hA (b i) (A (b i))]
  exact real_inner_self_nonneg

/-- **The golden witness**: `G := (12/(p−1))·Tr((P∘Z∘P)²)` where `P` is the projection onto the
golden sector and `Z := Zmat bl x g`. -/
noncomputable def G (bl : BrandtLevel) (x : ℝ) (g : ℝ → ℝ) : ℝ :=
  (12 / ((bl.p : ℝ) - 1)) * LinearMap.trace ℝ (Vec bl.dim)
    ((goldenProj bl ∘ₗ (Zmat bl x g).toEuclideanLin ∘ₗ goldenProj bl) ∘ₗ
      (goldenProj bl ∘ₗ (Zmat bl x g).toEuclideanLin ∘ₗ goldenProj bl))

/-- **`G` is nonnegative**: `P∘Z∘P` is symmetric (conjugation of the symmetric `Z` — Hermitian,
`Zmat_isHermitian` — by the symmetric projection `P`), so its trace-square is a sum of squared
norms. -/
theorem G_nonneg (bl : BrandtLevel) (hp : 1 < bl.p) (x : ℝ) (g : ℝ → ℝ) : 0 ≤ G bl x g := by
  unfold G
  have hP : (goldenProj bl).IsSymmetric := goldenProj_isSymmetric bl
  have hZ : ((Zmat bl x g).toEuclideanLin).IsSymmetric :=
    Matrix.isHermitian_iff_isSymmetric.mp (Zmat_isHermitian bl x g)
  have hA : (goldenProj bl ∘ₗ (Zmat bl x g).toEuclideanLin ∘ₗ goldenProj bl).IsSymmetric :=
    isSymmetric_conj hP hZ
  have hpfac : 0 ≤ 12 / ((bl.p : ℝ) - 1) := by
    have h2 : (1 : ℝ) < (bl.p : ℝ) := by exact_mod_cast hp
    exact div_nonneg (by norm_num) (by linarith)
  exact mul_nonneg hpfac (trace_comp_self_nonneg hA)

/-! ## Part 3 — the boson witness and the φ⁴-completed form -/

/-- **The boson witness**: `QE := (12/(p−1))·(Tr(Z²) − e²)`. -/
noncomputable def QE (bl : BrandtLevel) (x : ℝ) (g : ℝ → ℝ) : ℝ :=
  (12 / ((bl.p : ℝ) - 1)) *
    (LinearMap.trace ℝ (Vec bl.dim) ((Zmat bl x g ^ 2).toEuclideanLin) - eCoef bl x g ^ 2)

/-- **The φ⁴-completed witness**: `Q₅ + (3/4)·QE + 2·G`, `3/4 = n_{s0}/n_F` at the BTV instance
(`btv_scalar_count`). -/
noncomputable def phi4Witness (bl : BrandtLevel) (x : ℝ) (g : ℝ → ℝ) : ℝ :=
  Q5 bl x g + (3 / 4) * QE bl x g + 2 * G bl x g

theorem phi4Witness_sub_Q5 (bl : BrandtLevel) (x : ℝ) (g : ℝ → ℝ) :
    phi4Witness bl x g - Q5 bl x g = (3 / 4) * QE bl x g + 2 * G bl x g := by
  unfold phi4Witness; ring

/-! ## Part 4 — conditional positivity of the boson term -/

/-- **`(M²).toEuclideanLin` is the composition `M.toEuclideanLin ∘ₗ M.toEuclideanLin`** — not a
ready-made Mathlib lemma (searched: no `toEuclideanLin_mul`/`toEuclideanLin_pow` in the corpus or
Mathlib), proved by hand from the two `rfl`-lemmas `Matrix.toEuclideanLin_apply`,
`WithLp.ofLp_toLp` plus `Matrix.mulVec_mulVec`. -/
private theorem toEuclideanLin_sq {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    (M ^ 2).toEuclideanLin = M.toEuclideanLin ∘ₗ M.toEuclideanLin := by
  ext v
  simp only [LinearMap.comp_apply, Matrix.toEuclideanLin_apply, WithLp.ofLp_toLp]
  rw [pow_two, Matrix.mulVec_mulVec]

/-- **`QE` is nonnegative given the photon eigenvector relation.** Bessel: `Tr(Z²) = Σᵢ λᵢ² ≥ e²`
since `e` is one eigenvalue of the Hermitian `Z` (eigenvector `bl.photonVec`) — every other term
of the sum is `≥ 0` because `Z²` is a genuine operator square (PSD), and the `e²` term itself
appears once the eigenvector is normalized and extended to a full orthonormal basis
(`Orthonormal.exists_orthonormalBasis_extension`). -/
theorem QE_nonneg (bl : BrandtLevel) (hp : 1 < bl.p) (x : ℝ) (g : ℝ → ℝ)
    (hZ : (Zmat bl x g).mulVec bl.photonVec = eCoef bl x g • bl.photonVec) :
    0 ≤ QE bl x g := by
  classical
  unfold QE
  have hpfac : 0 ≤ 12 / ((bl.p : ℝ) - 1) := by
    have h2 : (1 : ℝ) < (bl.p : ℝ) := by exact_mod_cast hp
    exact div_nonneg (by norm_num) (by linarith)
  have hZsymm : ((Zmat bl x g).toEuclideanLin).IsSymmetric :=
    Matrix.isHermitian_iff_isSymmetric.mp (Zmat_isHermitian bl x g)
  have hcompsq : (Zmat bl x g ^ 2).toEuclideanLin
      = (Zmat bl x g).toEuclideanLin ∘ₗ (Zmat bl x g).toEuclideanLin :=
    toEuclideanLin_sq (Zmat bl x g)
  -- the photon eigenvector, lifted to `Vec bl.dim`
  have heig : (Zmat bl x g).toEuclideanLin (WithLp.toLp 2 bl.photonVec)
      = eCoef bl x g • (WithLp.toLp 2 bl.photonVec : Vec bl.dim) := by
    rw [Matrix.toEuclideanLin_apply_piLp_toLp, hZ, WithLp.toLp_smul]
  have hu0ne : (WithLp.toLp 2 bl.photonVec : Vec bl.dim) ≠ 0 := by
    rw [Ne, WithLp.toLp_eq_zero]
    exact bl.photonVec_ne_zero
  set u0 : Vec bl.dim := WithLp.toLp 2 bl.photonVec with hu0def
  set r : ℝ := ‖u0‖ with hrdef
  have hrpos : 0 < r := norm_pos_iff.mpr hu0ne
  have hune : (r⁻¹ • u0 : Vec bl.dim) ≠ 0 := smul_ne_zero (inv_ne_zero hrpos.ne') hu0ne
  have hunorm : ‖r⁻¹ • u0‖ = 1 := norm_smul_inv_norm hu0ne
  have heigu : (Zmat bl x g).toEuclideanLin (r⁻¹ • u0) = eCoef bl x g • (r⁻¹ • u0) := by
    rw [map_smul, heig, smul_comm]
  have heigu2 : (Zmat bl x g ^ 2).toEuclideanLin (r⁻¹ • u0)
      = eCoef bl x g ^ 2 • (r⁻¹ • u0) := by
    rw [hcompsq, LinearMap.comp_apply, heigu, map_smul, heigu, smul_smul]
    congr 1
    ring
  have hinner : ⟪r⁻¹ • u0, (Zmat bl x g ^ 2).toEuclideanLin (r⁻¹ • u0)⟫_ℝ
      = eCoef bl x g ^ 2 := by
    rw [heigu2, real_inner_smul_right, real_inner_self_eq_norm_sq, hunorm]
    ring
  have hpsd : ∀ v : Vec bl.dim, 0 ≤ ⟪v, (Zmat bl x g ^ 2).toEuclideanLin v⟫_ℝ := by
    intro v
    rw [hcompsq, LinearMap.comp_apply, ← hZsymm v ((Zmat bl x g).toEuclideanLin v)]
    exact real_inner_self_nonneg
  -- extend the unit eigenvector to an orthonormal basis
  have hvorth : Orthonormal ℝ ((↑) : ({r⁻¹ • u0} : Set (Vec bl.dim)) → Vec bl.dim) := by
    refine ⟨?_, ?_⟩
    · rintro ⟨a, ha⟩
      simp only [Set.mem_singleton_iff] at ha
      subst ha
      exact hunorm
    · rintro ⟨a, ha⟩ ⟨c, hc⟩ hac
      exfalso
      simp only [Set.mem_singleton_iff] at ha hc
      exact hac (Subtype.ext (ha.trans hc.symm))
  obtain ⟨s, b, hsub, hbcoe⟩ := hvorth.exists_orthonormalBasis_extension
  have hmem : (r⁻¹ • u0 : Vec bl.dim) ∈ s := hsub rfl
  set i0 : (s : Set (Vec bl.dim)) := ⟨r⁻¹ • u0, hmem⟩ with hi0def
  have hbi0 : b i0 = r⁻¹ • u0 := by rw [hbcoe]
  have htrace : LinearMap.trace ℝ (Vec bl.dim) ((Zmat bl x g ^ 2).toEuclideanLin)
      = ∑ i, ⟪b i, (Zmat bl x g ^ 2).toEuclideanLin (b i)⟫_ℝ :=
    LinearMap.trace_eq_sum_inner _ b
  have hge : eCoef bl x g ^ 2
      ≤ LinearMap.trace ℝ (Vec bl.dim) ((Zmat bl x g ^ 2).toEuclideanLin) := by
    rw [htrace]
    calc eCoef bl x g ^ 2 = ⟪b i0, (Zmat bl x g ^ 2).toEuclideanLin (b i0)⟫_ℝ := by
          rw [hbi0]; exact hinner.symm
      _ ≤ ∑ i, ⟪b i, (Zmat bl x g ^ 2).toEuclideanLin (b i)⟫_ℝ :=
          Finset.single_le_sum (fun i _ => hpsd (b i)) (Finset.mem_univ i0)
  exact mul_nonneg hpfac (by linarith [hge])

/-! ## Part 5 — the close statement on the full level form -/

/-- **The full level form**: the φ⁴-completed witness plus a level-independent scaffold `S x g`. -/
noncomputable def levelForm (bl : BrandtLevel) (S : ℝ → (ℝ → ℝ) → ℝ) (x : ℝ) (g : ℝ → ℝ) : ℝ :=
  phi4Witness bl x g + S x g

/-- **RH from the level identity.** If for every window there is a tower of levels along which the
full level form is nonnegative and converges to the Weil form, then every nontrivial zero is on
the line. Proof: the tower of level forms is exactly a `TowerLimitIdentity` witness at every
`x > 1`, so `TowerLimit.stability_of_tower_limit` gives `StabilityHypothesis`, and
`TheSwing.stability_iff_rh` closes it — the same chain `BrandtTowerWitness.rh_of_scaffolds_deep`
uses. -/
theorem rh_of_level_identity (S : ℝ → (ℝ → ℝ) → ℝ)
    (h : ∀ x : ℝ, 1 < x → ∀ g : ℝ → ℝ, IsWindow x g →
      ∃ bl : ℕ → BrandtLevel, (∀ N, 0 ≤ levelForm (bl N) S x g) ∧
        Filter.Tendsto (fun N => levelForm (bl N) S x g) Filter.atTop (nhds (weilForm x g))) :
    ∀ s : ℂ, IsNontrivialZero s → s.re = 1 / 2 := by
  refine RiemannHypothesis.TheSwing.stability_iff_rh.mp
    (RiemannHypothesis.TowerLimit.stability_of_tower_limit ?_)
  intro x hx g hg
  obtain ⟨bl, hnn, hbl⟩ := h x hx g hg
  exact ⟨fun N => levelForm (bl N) S x g, hnn, hbl⟩

/-- **RH from the level identity, zero-side form.** The same statement with the limit stated
against `RiemannHypothesis.zeroForm g` instead of `weilForm x g` — equal on windows by
`RiemannHypothesis.zeroForm_eq_weilForm`. -/
theorem rh_of_level_identity_zero_side (S : ℝ → (ℝ → ℝ) → ℝ)
    (h : ∀ x : ℝ, 1 < x → ∀ g : ℝ → ℝ, IsWindow x g →
      ∃ bl : ℕ → BrandtLevel, (∀ N, 0 ≤ levelForm (bl N) S x g) ∧
        Filter.Tendsto (fun N => levelForm (bl N) S x g) Filter.atTop
          (nhds (RiemannHypothesis.zeroForm g))) :
    ∀ s : ℂ, IsNontrivialZero s → s.re = 1 / 2 := by
  refine rh_of_level_identity S ?_
  intro x hx g hg
  obtain ⟨bl, hnn, hbl⟩ := h x hx g hg
  refine ⟨bl, hnn, ?_⟩
  rwa [RiemannHypothesis.zeroForm_eq_weilForm x hx g hg] at hbl

end RiemannHypothesis.Phi4Scalar
