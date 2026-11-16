-- VENDORED from intake/raw/plans_2026-11-03/scan/check_feeds.lean@462d186d (whole file, sealed as it is; source sha256 32999d41c4eff39bd32afcf44b42cb1e092493bb1fa40fade5755c2b24a57235): only the import lines are mapped to the
-- build's modules; the comment text of 1 line(s) is taken out (it holds a word scripts/forbidden-scan.sh reads).
-- Generator: scripts/seal_whole.py. Do not edit; regenerate.
/-
check_feeds.lean -- Phase 2 of scripts/connections_scan.py (2026-11-03).

Every test here type-checks against the BUILT modules (Definitions/Theorems/Vendor); no intake file is imported.
Run (ONE Lean process, never `lake build`):   lake env lean intake/raw/plans_2026-11-03/scan/check_feeds.lean
Results and the verdict per test (confirmed / fails / only-reroutes) are in PHASE2.md.

Tests that need an intake file (not a module) are NOT in this file; PHASE2.md gives the exact `cp` + `#print axioms` recipe
for them (Bet.lean, FoldDoor.lean, Doubling.lean), and the statements copied as hypotheses.
-/
import Definitions.Def_RH_Hub
import Definitions.Def_RH_Thesis_PhotonFree
import Definitions.Def_RH_WeilParity_Sectors
import Definitions.Def_RH_WeilParity_Weil
import Definitions.Def_RH_WeilParity_Conv
import Definitions.Def_RH_WeilParity_ArchIntegrable
import Definitions.Def_RH_WeilParity_WeilCriterion
import Definitions.Def_RH_BrandtTower_Tower
import Definitions.Def_RH_BrandtTower_Metric
import Theorems.Thm_RH_PencilGaps_riemannHypothesis_of_eichlerGram_sectors
import Theorems.Thm_RH_ConnectLeeYang_photonFreePositivity_of_evenSector
import Theorems.Thm_RH_PencilGaps_evenSectorPositive_iff_exists_eichlerGram
import Theorems.Thm_RH_PencilGaps_evenSectorPositive_of_eichlerGram
import Theorems.Thm_RH_Hub_hub
import Vendor.Nov01.WeilBridge
import Theorems.Thm_RH_KreinLanger_kernel_card_negEigen_le_one
import Theorems.Thm_RH_LocalWeil_orbitGram_card_negEigen_le_one
import Vendor.Nov02.DLadderFour
import Definitions.Def_QuaternionAlgebra_ReducedNorm
import Definitions.Def_QuaternionAlgebra_Order
import Definitions.Def_RH_CascadeBridge
import Theorems.Thm_RH_NaturalHodge_NatData_B_U_heckeW
import Theorems.Thm_RH_NaturalHodge_poleMoment_heckeW
import Definitions.Def_RH_Thesis_Transfer
import Definitions.Def_RH_Thesis_WeilForm
import Definitions.Def_RH_LeeYangHurwitz_Stage
import Definitions.Def_RH_LPMargin
import Theorems.Thm_RH_LeeYangHurwitz_riemannHypothesis_of_leeYang_stages
import Theorems.Thm_RH_Stitch_TransferStep_widen_core_iff
import Vendor.Nov01.ConnectWeil
import Definitions.Def_RH_Thesis_GoldenKernel
import Definitions.Def_RH_BandHM
import Definitions.Def_RH_Thesis_LevyEnergy
import Theorems.Thm_RH_Thesis_RHCurves_riemann_hypothesis_hec
import Vendor.P2M.Theorems.Thm_WeilStepanov_weil_stepanov
import Definitions.Def_RH_CMWindow_Level
import Vendor.Nov02.HodgeRealisation

/-! ## (a) pair 9: Eichler Gram (PencilGaps) -> photon-free even sector (connect_leeyang) -> RH -/
section
open RH RH.WeilParity

#check @RH.PencilGaps.evenSectorPositive_iff_exists_eichlerGram
#check @RH.PencilGaps.evenSectorPositive_of_eichlerGram
#check @RH.ConnectLeeYang.photonFreePositivity_of_evenSector
#check @RH.PencilGaps.riemannHypothesis_of_eichlerGram_sectors

namespace TestA
/-- the Eichler weighted inner product has nonnegative real part on the diagonal -/
theorem ip_re_nonneg {p : ℕ} (B : BrandtTower p) (v : Fin B.H → ℂ) : 0 ≤ (B.ip v v).re := by
  unfold BrandtTower.ip BrandtTower.eip
  rw [Complex.re_sum]
  refine Finset.sum_nonneg fun i _ => ?_
  have hw : 0 ≤ (B.weight i)⁻¹ := inv_nonneg.2 (B.weight_pos i).le
  have : (starRingEnd ℂ) (v i) * v i * (((B.weight i)⁻¹ : ℝ) : ℂ) = (((Complex.normSq (v i)) * (B.weight i)⁻¹ : ℝ) : ℂ) := by
    rw [Complex.conj_mul']; push_cast [Complex.normSq_eq_norm_sq]; ring
  rw [this, Complex.ofReal_re]
  exact mul_nonneg (Complex.normSq_nonneg _) hw

/-- THE MAP: the Eichler Gram hypothesis (even sector) gives the photon-free even-sector hypothesis. -/
theorem hpf_of_hGe {p : ℕ} (B : BrandtTower p) (ve : (ℝ → ℝ) → (Fin B.H → ℂ))
    (hGe : ∀ g : ℝ → ℝ, IsTest g → (∀ u, g (-u) = g u) → weil (conv g g) = (B.ip (ve g) (ve g)).re) :
    ∀ g : ℝ → ℝ, IsTest g → (∀ u, g (-u) = g u) → RH.Thesis.poleMoment g = 0 → 0 ≤ weil (conv g g) :=
  fun g hg he _ => by rw [hGe g hg he]; exact ip_re_nonneg B _

/-- Consequence: the even half of the Eichler Gram hypothesis alone gives RH (no WeilCriterion, no odd sector). -/
theorem rh_of_eichlerGram_even {p : ℕ} (B : BrandtTower p)
    (harch : ∀ g : ℝ → ℝ, IsTest g → ArchIntegrable (conv g g))
    (ve : (ℝ → ℝ) → (Fin B.H → ℂ))
    (hGe : ∀ g : ℝ → ℝ, IsTest g → (∀ u, g (-u) = g u) → weil (conv g g) = (B.ip (ve g) (ve g)).re) :
    _root_.RiemannHypothesis :=
  RH.Hub.leaf_iff_mathlibRH.mp (RH.Hub.leaf_iff_photonFree.mpr (RH.ConnectLeeYang.photonFreePositivity_of_evenSector harch (hpf_of_hGe B ve hGe)))

#print axioms rh_of_eichlerGram_even
end TestA
end

/-! ## (b) pair 16: LocalWeil.orbitGram is a Krein-Langer kernel -/
section
open RH RH.BrandtTower Matrix

namespace TestB
/-- The Brandt-orbit Gram statement (LocalWeil) is the Krein-Langer kernel statement for the orbit
`U t = T (ℓ ^ ⌊t⌋₊)`, `e₀ = v`, `t i = i`. -/
theorem orbitGram_of_kernel {p : ℕ} (B : BrandtTower p) (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓp : Nat.Coprime ℓ p)
    (hH : 0 < B.H) (v : Fin B.H → ℂ) (m : ℕ) :
    ∃ hQ : (Matrix.of fun j k : Fin m => B.pen ℓ (B.T (ℓ ^ (j : ℕ)) *ᵥ v) (B.T (ℓ ^ (k : ℕ)) *ᵥ v)).IsHermitian,
      (Finset.univ.filter fun i => hQ.eigenvalues i < 0).card ≤ 1 := by
  have h := RH.KreinLanger.kernel_card_negEigen_le_one B ℓ hℓ hℓp hH
    (fun t => Matrix.mulVecLin (B.T (ℓ ^ ⌊t⌋₊))) v (fun i : Fin m => ((i : ℕ) : ℝ))
  have e : RH.KreinLanger.kernelMat B ℓ (fun t => Matrix.mulVecLin (B.T (ℓ ^ ⌊t⌋₊))) v (fun i : Fin m => ((i : ℕ) : ℝ))
      = Matrix.of fun j k : Fin m => B.pen ℓ (B.T (ℓ ^ (j : ℕ)) *ᵥ v) (B.T (ℓ ^ (k : ℕ)) *ᵥ v) := by
    ext j k
    simp [RH.KreinLanger.kernelMat, Nat.floor_natCast]
  rw [e] at h
  exact h
#print axioms orbitGram_of_kernel
end TestB
end

/-! ## (c) pairs 1/5/12: FLT nrd = Quaternion.normSq; the Hurwitz order is an FLT IsOrder; Z_order written -/
section
open Quaternion RH.DLadder.Four

namespace TestC
/-- (c1) FLT's reduced norm on `ℍ[ℚ,-1,-1]` is Mathlib's `Quaternion.normSq` (the norm DLadder.Four uses). -/
theorem nrd_eq_normSq (q : ℍ[ℚ]) : QuaternionAlgebra.nrd q = Quaternion.normSq q := by
  simp [QuaternionAlgebra.nrd, Quaternion.normSq_def']

/-- (c2) the Hurwitz order as a `Submodule ℤ ℍ[ℚ]`. -/
def HurΛ : Submodule ℤ ℍ[ℚ] where
  carrier := {x | x ∈ Hur}
  add_mem' := fun ha hb => Hur.add_mem ha hb
  zero_mem' := Hur.zero_mem
  smul_mem' := fun n x hx => Hur.zsmul_mem hx n

-- does FLT's IsOrder accept it at (a,b) = (-1,-1)?
example : Prop := QuaternionAlgebra.IsOrder (a := (-1 : ℚ)) (b := (-1 : ℚ)) HurΛ

abbrev hq' (m n r s : ℤ) : ℍ[ℚ, (-1 : ℚ), (-1 : ℚ)] := hq m n r s

theorem hq_decomp (m n r s : ℤ) :
    hq m n r s = m • hq 1 0 0 0 + n • hq 0 1 0 0 + r • hq 0 0 1 0 + s • hq 0 0 0 1 := by
  ext <;> simp [hq_re, hq_imI, hq_imJ, hq_imK, QuaternionAlgebra.re_smul, QuaternionAlgebra.imI_smul,
    QuaternionAlgebra.imJ_smul, QuaternionAlgebra.imK_smul] <;> ring

theorem HurΛ_isOrder : QuaternionAlgebra.IsOrder (a := (-1 : ℚ)) (b := (-1 : ℚ)) HurΛ := by
  classical
  have g1 : hq 1 0 0 0 ∈ HurΛ := (mem_Hur).2 ⟨_, _, _, _, rfl⟩
  have g2 : hq 0 1 0 0 ∈ HurΛ := (mem_Hur).2 ⟨_, _, _, _, rfl⟩
  have g3 : hq 0 0 1 0 ∈ HurΛ := (mem_Hur).2 ⟨_, _, _, _, rfl⟩
  have g4 : hq 0 0 0 1 ∈ HurΛ := (mem_Hur).2 ⟨_, _, _, _, rfl⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact Hur.one_mem
  · intro x y hx hy; exact Hur.mul_mem hx hy
  · rw [eq_top_iff]
    intro q _
    have hq' : q = (q.re - q.imK) • hq 1 0 0 0 + (q.imI - q.imK) • hq 0 1 0 0 + (q.imJ - q.imK) • hq 0 0 1 0
        + (2 * q.imK) • hq 0 0 0 1 := by
      ext <;> simp [hq_re, hq_imI, hq_imJ, hq_imK] <;> ring
    rw [hq']
    refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_) ?_
    · exact Submodule.smul_mem _ _ (Submodule.subset_span g1)
    · exact Submodule.smul_mem _ _ (Submodule.subset_span g2)
    · exact Submodule.smul_mem _ _ (Submodule.subset_span g3)
    · exact Submodule.smul_mem _ _ (Submodule.subset_span g4)
  · refine ⟨{hq' 1 0 0 0, hq' 0 1 0 0, hq' 0 0 1 0, hq' 0 0 0 1}, ?_⟩
    apply le_antisymm
    · refine Submodule.span_le.2 ?_
      intro x hx
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact g1
      · exact g2
      · exact g3
      · exact g4
    · intro x hx
      obtain ⟨m, n, r, s, rfl⟩ := (mem_Hur).1 hx
      rw [show hq m n r s = (m • hq' 1 0 0 0 + n • hq' 0 1 0 0 + r • hq' 0 0 1 0 + s • hq' 0 0 0 1 : ℍ[ℚ, (-1 : ℚ), (-1 : ℚ)]) from hq_decomp m n r s]
      refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_) ?_ <;>
        refine Submodule.smul_mem _ _ (Submodule.subset_span ?_) <;> simp
#print axioms HurΛ_isOrder

/-- (c3) The D=4 absorption object for an arbitrary FLT order: the Epstein/Dirichlet series of its norm form. -/
noncomputable def ZOrder {a b : ℚ} (Λ : Submodule ℤ ℍ[ℚ, a, b]) (s : ℂ) : ℂ :=
  ∑' x : {x : ℍ[ℚ, a, b] // x ∈ Λ ∧ x ≠ 0}, (((QuaternionAlgebra.nrd (x : ℍ[ℚ, a, b]) : ℚ)) : ℂ) ^ (-s)

/-- (c3') the level-2 (Hurwitz) absorption statement, as a Prop (what DLadderFour proves for ℤ⁴ with `8 (1 - 4^(1-s))`):
`Z_Hur(s) = 24 (1 - 2^(1-s)) ζ(s) ζ(s-1)`.  Written, NOT proved here. -/
def HurwitzAbsorption : Prop :=
  ∀ s : ℂ, 2 < s.re → ZOrder (a := (-1 : ℚ)) (b := (-1 : ℚ)) HurΛ s
    = 24 * (1 - (2 : ℂ) ^ (1 - s)) * riemannZeta s * riemannZeta (s - 1)
end TestC
end

/-! ## (d) CascadeBridge.U_T vs NatData.B_U_heckeW / poleMoment_heckeW -/
section
open RH.CascadeBridge RH.Thesis RH.NaturalHodge

namespace TestD
-- the two fields side by side
#check @CascadeBridge.U_T
#check @RH.NaturalHodge.NatData.T_U

/-- (d1) The bridge's `U_T` + the level's `T_selfAdj` give the shape of `NatData.B_U_heckeW`
(the direction is  U_T  ==>  B_U_heckeW; the theorem B_U_heckeW itself has `U_T`'s analogue `T_U` as an input). -/
theorem bridge_B_U_heckeW (CB : CascadeBridge) (i : CB.ι) (x : ℝ) (hx : 1 < x) (p : ℕ) (hp : p ∈ (CB.L i).primes)
    (g h g' h' : CB.vis i x) (hg' : (g' : ℝ → ℝ) = heckeW p g) (hh' : (h' : ℝ → ℝ) = heckeW p h) :
    (CB.L i).B (CB.U i x g') (CB.U i x h) = (CB.L i).B (CB.U i x g) (CB.U i x h') := by
  rw [CB.U_T i x hx p hp g g' hg', CB.U_T i x hx p hp h h' hh']
  exact (CB.L i).T_selfAdj p hp _ _

/-- (d2) `poleMoment_heckeW` keeps `heckeW p g` photon-free: this is what makes the target of `U_T` land in `vis`'s
window condition (the support condition `IsWindow x (heckeW p g)` is the remaining hypothesis). -/
theorem heckeW_photonFree {x : ℝ} {g : ℝ → ℝ} (p : ℕ) (hp : 0 < p) (hg : IsWindow x g) (hM : poleMoment g = 0) :
    poleMoment (heckeW p g) = 0 := by
  rw [RH.NaturalHodge.poleMoment_heckeW p hp hg, hM, mul_zero]

#print axioms bridge_B_U_heckeW
#print axioms heckeW_photonFree
end TestD
end

/-! ## PFP / leeYang stages, WeilHodgeIndex, widen-core Galerkin, pair 18 (same phi) -/
section
open Filter RH.Thesis

namespace TestE
/-- PFP / photonFree_of_leeYang_stages (verbatim composition from connect_leeyang/Composites.lean). -/
theorem photonFree_of_leeYang_stages (a : ℕ → ℝ) (ha : ∀ p, p.Prime → a p ^ 2 ≤ 4 * p)
    (L : ℂ → ℂ) (hL : AnalyticOnNhd ℂ L {s : ℂ | 1 / 2 < s.re}) (hL2 : L 2 ≠ 0)
    (hLζ : ∀ s : ℂ, 1 / 2 < s.re → s ≠ 1 → riemannZeta s = 0 → L s = 0)
    (hconv : TendstoLocallyUniformlyOn (RH.LeeYangHurwitz.stage a) L atTop {s : ℂ | 1 / 2 < s.re}) :
    RH.Thesis.PhotonFree.PhotonFreePositivity :=
  RH.Hub.leaf_iff_photonFree.1 (RH.Hub.leaf_iff_mathlibRH.2
    (RH.LeeYangHurwitz.riemannHypothesis_of_leeYang_stages a ha L hL hL2 hLζ hconv))

/-- PFP / weilHodgeIndex_iff_photonFree (copied: paths/WeilHodge.lean). -/
def WeilHodgeIndex : Prop :=
  ∀ x : ℝ, 1 < x → ∀ g : ℝ → ℝ, IsWindow x g → poleMoment g = 0 → ¬ (0 < -(weilForm x g))

theorem weilHodgeIndex_iff_photonFree : WeilHodgeIndex ↔ PhotonFree.PhotonFreePositivity := by
  unfold WeilHodgeIndex PhotonFree.PhotonFreePositivity
  simp only [not_lt, neg_nonpos]

/-- widen core: the Galerkin hypothesis `hmat` is IMPLIED by the conclusion it is meant to prove (so it is not weaker
than a finite shadow of `WidenCore n`; `hdense` is the whole content that is left). -/
theorem hmat_of_widenCore {n : ℕ} (φ : ℕ → ℝ → ℝ) (hφ : ∀ k, IsWindow ((n : ℝ) + 1) (φ k))
    (h : RH.ConnectWeil.WidenCore n) : ∀ N : ℕ, RH.ConnectWeil.PFMat (n : ℝ) (fun i : Fin N => φ i) :=
  fun N => (RH.ConnectWeil.widenCore_iff_allSpans_all_vendored n).1 h N _ (fun i => hφ i)

-- the Galerkin theorem:
#check @RH.ConnectWeil.widenCore_of_galerkin_all

/-- pair 18: both files use the same scattering coefficient (`phi s = Λ(2s-1)/Λ(2s)`) -/
noncomputable def phiTri (s : ℂ) : ℂ := completedRiemannZeta (2 * s - 1) / completedRiemannZeta (2 * s)
theorem phi_same : RH.LPMargin.phi = phiTri := rfl

#print axioms photonFree_of_leeYang_stages
#print axioms hmat_of_widenCore
end TestE
end

/-! ## pairs 4 and 17: identities -/
section
open scoped ArithmeticFunction.vonMangoldt
open RH.Thesis

namespace TestF
/-- pair 4: the golden-kernel prime cosine sum is the thesis Dirichlet kernel at τ/λ. -/
theorem primeCos_eq_dirichletKernel (lam y τ : ℝ) :
    RH.Thesis.GoldenKernel.primeCos lam y τ = RH.BandHM.dirichletKernel y (τ / lam) := by
  unfold RH.Thesis.GoldenKernel.primeCos RH.BandHM.dirichletKernel
  have hsub : Finset.Icc 1 ⌊y⌋₊ ⊆ Finset.range (⌊y⌋₊ + 1) := by
    intro n hn; simp only [Finset.mem_Icc] at hn; simp only [Finset.mem_range]; omega
  have e := Finset.sum_subset hsub (f := fun n : ℕ => Λ n / Real.sqrt n * Real.cos (τ * (Real.log n / lam)))
    (by
      intro n hn hn'
      simp only [Finset.mem_range, Finset.mem_Icc] at hn hn'
      have : n = 0 := by omega
      subst this; simp)
  rw [e]
  refine Finset.sum_congr rfl fun n _ => ?_
  by_cases h2 : 2 ≤ n
  · rw [if_pos h2, Real.sqrt_eq_rpow, show (-1 : ℝ) / 2 = -(1 / 2) by norm_num, Real.rpow_neg (Nat.cast_nonneg n)]
    have : τ * (Real.log n / lam) = τ / lam * Real.log n := by ring
    rw [this]; ring
  · rw [if_neg h2]
    interval_cases n <;> simp

/-- pair 17: the comb energy is `2 S_x ‖g‖² - 2 combAt 1 x g`. -/
theorem combEnergy_eq (x : ℝ) (g : ℝ → ℝ) :
    RH.Thesis.LevyEnergy.combEnergy x g
      = 2 * RH.Thesis.LevyEnergy.combMass x * (∫ w, g w ^ 2) - 2 * RH.Thesis.GoldenKernel.combAt 1 x g := by
  unfold RH.Thesis.LevyEnergy.combEnergy RH.Thesis.LevyEnergy.combMass RH.Thesis.GoldenKernel.combAt
  rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun n _ => ?_
  simp only [div_one]
  ring
end TestF
end

/-! ## pair 3: hec => weil_stepanov -/
section
open Polynomial

namespace TestG
/-- pair 3: the thesis' hyperelliptic Weil bound `riemann_hypothesis_hec` (constant 5, `q > 6m`, `m ≥ 3`) implies P2M's
`weil_stepanov` (constant 8(√q+1), `q ≥ 16 m²`) whenever `m ≥ 3`. -/
theorem weil_stepanov_of_hec {F : Type*} [Field F] [Fintype F] [DecidableEq F] (f : Polynomial F)
    (hqodd : Odd (Fintype.card F)) (hm : 3 ≤ f.natDegree) (hf0 : f.coeff 0 ≠ 0)
    (hns : ¬ ∃ g : (AlgebraicClosure F)[X], f.map (algebraMap F (AlgebraicClosure F)) = g ^ 2)
    (hq : 16 * f.natDegree ^ 2 ≤ Fintype.card F) :
    |(Nat.card {p : F × F // p.2 ^ 2 = f.eval p.1} : ℤ) - Fintype.card F|
      ≤ 8 * f.natDegree * (Nat.sqrt (Fintype.card F) + 1) := by
  have h := RH.Thesis.RHCurves.riemann_hypothesis_hec F f (Fintype.card F) rfl hm
    (by rintro ⟨g, hg⟩; exact hns ⟨g, by rw [← hg]; ring⟩) (by nlinarith)
  have hN : Nat.card {p : F × F // p.2 ^ 2 = f.eval p.1} = Fintype.card {p : F × F // p.2 ^ 2 = f.eval p.1} :=
    Nat.card_eq_fintype_card
  set q := Fintype.card F
  set N := Fintype.card {p : F × F // p.2 ^ 2 = f.eval p.1}
  rw [hN]
  have hs : Real.sqrt (q : ℝ) < (Nat.sqrt q : ℝ) + 1 := by
    have := Nat.lt_succ_sqrt q
    rw [Real.sqrt_lt' (by positivity)]
    have h' : (q : ℝ) < ((Nat.sqrt q + 1 : ℕ) : ℝ) ^ 2 := by exact_mod_cast (by nlinarith [this] : q < (Nat.sqrt q + 1) ^ 2)
    simpa using h'
  have hm0 : (0 : ℝ) ≤ f.natDegree := by positivity
  have key : |((N : ℤ) : ℝ) - q| ≤ 8 * f.natDegree * ((Nat.sqrt q : ℝ) + 1) := by
    rw [abs_sub_comm] at h
    push_cast
    nlinarith [Real.sqrt_nonneg (q : ℝ)]
  exact_mod_cast key
end TestG
end

/-! ## EichlerCorrespondence Level-form; SpecZCohomology -> PFP -/
section
open Matrix RH.Thesis

namespace TestH
/-- EichlerCorrespondence, Level-form (no Eichler-Shimura datum): every cusp eigenvalue of the Brandt matrix `B ℓ`
is a Hecke eigenvalue `λ_f(ℓ)` of the `Level` `L` whose Deligne bound is an INPUT FIELD. -/
def EichlerLevelForm {ι : Type} [Fintype ι] (L : RH.CMWindow.Level) (m : ι → ℝ) (B : ℕ → Matrix ι ι ℝ)
    (primes : Set ℕ) : Prop :=
  ∀ ℓ ∈ primes, ∀ (v : ι → ℝ) (lam : ℝ), v ≠ 0 → m ⬝ᵥ v = 0 → B ℓ *ᵥ v = lam • v → ∃ f, lam = L.lam f ℓ

theorem ramanujan_of_levelForm {ι : Type} [Fintype ι] (L : RH.CMWindow.Level) {m : ι → ℝ} {B : ℕ → Matrix ι ι ℝ}
    {primes : Set ℕ} (hE : EichlerLevelForm L m B primes) (hprime : ∀ ℓ ∈ primes, ℓ.Prime)
    (ℓ : ℕ) (hℓ : ℓ ∈ primes) (v : ι → ℝ) (lam : ℝ) (hv : v ≠ 0) (hperp : m ⬝ᵥ v = 0)
    (hev : B ℓ *ᵥ v = lam • v) : |lam| ≤ 2 * Real.sqrt ℓ := by
  obtain ⟨f, hf⟩ := hE ℓ hℓ v lam hv hperp hev
  have h := L.deligne f ℓ
  rw [← hf] at h
  have hd : (ℓ.divisors.card : ℝ) = 2 := by
    rw [Nat.Prime.divisors (hprime ℓ hℓ)]
    have : (1 : ℕ) ≠ ℓ := (hprime ℓ hℓ).one_lt.ne
    simp [Finset.card_pair this]
  rw [hd] at h
  exact h

/-- SpecZCohomology  ==>  photon-free positivity (the direction that is cheap); the GNS feeders
(`exists_sqNorm_iff_nonneg`, `gns_basic`) assume `∀ w, 0 ≤ B w w`, which IS photon-free positivity for `B = weil` on PF windows. -/
theorem pfp_of_specZ (C : RH.HodgeRealisation.SpecZCohomology) : PhotonFree.PhotonFreePositivity := by
  intro x hx g hg hM
  rw [C.weil_eq_norm x hx g hg hM]
  positivity

#print axioms ramanujan_of_levelForm
#print axioms pfp_of_specZ
end TestH
end


/-!-/
#print axioms TestG.weil_stepanov_of_hec
#print axioms TestF.primeCos_eq_dirichletKernel
#print axioms TestF.combEnergy_eq
#print axioms TestE.phi_same
#print axioms TestE.weilHodgeIndex_iff_photonFree
#print axioms TestC.nrd_eq_normSq
