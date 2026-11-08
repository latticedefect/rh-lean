-- rh-lean's own (2026-11-08; Tom: "find hidden connections and proof path", "how hard is it to run a search and tie some
-- theories together"). Each theorem composes frozen statements only (found by the ledger match of NOTES.md §2 and lean-lsp
-- searches); checked at the pin with lean-lsp from the repository root: no errors; every `#print axioms` below is
-- [propext, Classical.choice, Quot.sound]. Intake only: not built, not in the DAG.
import Theorems.Thm_RH_RungRoute_rungMap_of_zeroFree
import Theorems.Thm_RH_RungRoute_zeroFree_of_rungMap
import Theorems.Thm_RH_RungRoute_riemannHypothesis_of_rungMaps
import Theorems.Thm_RH_Thesis_Xi_xi_zero_iff
import Theorems.Thm_RH_Counting_D_rh_iff_strip
import Theorems.Thm_RH_DoorCascade_curveTowerLimit_of_rh
import Theorems.Thm_RH_DoorCascade_rh_of_curveTowerLimit
import Theorems.Thm_RH_FoldOrbits_rungDefinite_of_rh
import Theorems.Thm_RH_FoldOrbits_rh_of_rungDefinite
import Theorems.Thm_RH_Hammer_DeBruijnWired_RH_Plans_FillM13_lambdaT_eq_zero_of_rh
import Theorems.Thm_RH_Hammer_DeBruijnWired_RH_Plans_FillM13_rh_of_lambdaT_le_zero
import Theorems.Thm_RH_Hammer_DeBruijnWired_RH_Plans_FillDeBruijn_realRooted_of_eighth
import Theorems.Thm_RH_DoorDeBruijn_LiXi_liCoeff_nonneg_of_thesisRH
import Theorems.Thm_RH_DoorDeBruijn_LiXi_thesisRH_of_li_poly_lower
import Theorems.Thm_RH_Hub_leaf_iff_thesisRH
import Theorems.Thm_RH_Hub_leaf_iff_mathlibRH
import Theorems.Thm_RH_ConnectLeeYang_widen_core_iff_riemannHypothesis
import Theorems.Thm_RH_PhotonSector_regularizedL_differentiable
import Theorems.Thm_RH_PhotonSector_riemannHypothesis_of_photonTower
import Theorems.Thm_RH_PhotonRenorm_E_ne_zero
import Theorems.Thm_RH_PhotonRenorm_E_differentiable
import Theorems.Thm_RH_Hurwitz_ne_zero_of_locally_zeroFree_limit
import Theorems.Thm_RH_Paths_FirstFailure_rh_of_allLevels
import Theorems.Thm_RH_Window_windowPositivity_of_rh
import Mathlib

open Filter Topology

namespace RH.Connections
open RH.Hammer.DeBruijnWired.RH.Plans RH.PhotonSector RH.PhotonRenorm

theorem thesisRH_iff_rh : RH.Thesis.RiemannHypothesis ↔ RiemannHypothesis :=
  RH.Hub.leaf_iff_thesisRH.symm.trans RH.Hub.leaf_iff_mathlibRH

/-! ## The open inputs of four routes are RH itself -/

/-- The rung route's open input `RH.RungRoute.rungMap_all` is RH (`rungMap_of_zeroFree` + `rh_iff_strip`). -/
theorem rungMap_all_iff_rh :
    (∀ D : ℝ, 2 < D → D ≤ 4 → RH.RungRoute.RungMap D) ↔ RiemannHypothesis := by
  refine ⟨RH.RungRoute.riemannHypothesis_of_rungMaps, fun hRH D hD _ => ?_⟩
  apply RH.RungRoute.rungMap_of_zeroFree
  intro u
  have h0 := (RH.Thesis.Xi.xi_zero_iff u.1).mp u.2
  have h1 := RH.Counting.D.rh_iff_strip.mp hRH u.1 h0
  rw [h1]; linarith

/-- One rung: the map at rung `D` is the zero-free region `Re s > D/4`. -/
theorem rungMap_iff_zeroFree (D : ℝ) :
    RH.RungRoute.RungMap D ↔ ∀ u : RH.Thesis.Xi.XiZeros, u.1.re ≤ D / 4 :=
  ⟨RH.RungRoute.zeroFree_of_rungMap, RH.RungRoute.rungMap_of_zeroFree⟩

/-- The maps go up the ladder: a map at rung `D` gives one at every higher rung. -/
theorem rungMap_mono {D D' : ℝ} (h : RH.RungRoute.RungMap D) (hDD' : D ≤ D') : RH.RungRoute.RungMap D' :=
  RH.RungRoute.rungMap_of_zeroFree fun u => (RH.RungRoute.zeroFree_of_rungMap h u).trans (by linarith)

/-- The fold route's rung input is RH. -/
theorem rungDefinite_all_iff_rh :
    (∀ D : ℝ, 2 < D → D ≤ 4 → RH.FoldOrbits.RungDefinite D) ↔ RiemannHypothesis :=
  ⟨RH.FoldOrbits.rh_of_rungDefinite, fun h _ hD hD' => RH.FoldOrbits.rungDefinite_of_rh h hD hD'⟩

/-- The curve-tower door's input is RH. -/
theorem curveTowerLimit_iff_rh : RH.DoorCascade.CurveTowerLimit ↔ RiemannHypothesis :=
  ⟨RH.DoorCascade.rh_of_curveTowerLimit, RH.DoorCascade.curveTowerLimit_of_rh⟩

/-! ## Classical criteria as equivalences -/

/-- de Bruijn–Newman: `Λ ≤ 0 ↔ RH`; the door's `∃ s, RealRooted s` is discharged at `t = 1/8`. -/
theorem lambdaT_le_zero_iff_rh : FillM13.LambdaT ≤ 0 ↔ RiemannHypothesis :=
  ⟨FillM13.rh_of_lambdaT_le_zero ⟨1 / 8, FillDeBruijn.realRooted_of_eighth _ le_rfl⟩,
   fun h => (FillM13.lambdaT_eq_zero_of_rh h).le⟩

/-- Li's criterion: every Li coefficient is nonnegative iff RH. -/
theorem li_nonneg_iff_rh : (∀ n : ℕ, 0 ≤ RH.DoorDeBruijn.LiXi.liCoeff n) ↔ RiemannHypothesis :=
  ⟨fun h => thesisRH_iff_rh.mp (RH.DoorDeBruijn.LiXi.thesisRH_of_li_poly_lower ⟨0, 0, fun n => by simpa using h n⟩),
   fun h => RH.DoorDeBruijn.LiXi.liCoeff_nonneg_of_thesisRH (thesisRH_iff_rh.mpr h)⟩

/-- Weil positivity on every window ↔ RH. -/
theorem windowPositivity_iff_rh :
    (∀ x : ℝ, 1 < x → ∀ g : ℝ → ℝ, RH.Thesis.IsWindow x g → 0 ≤ RH.Thesis.weilForm x g) ↔ RiemannHypothesis :=
  ⟨fun h => RH.Paths.FirstFailure.rh_of_allLevels fun n hn g hg _ =>
      h n (by exact_mod_cast (by omega : 1 < n)) g hg,
   fun h => RH.Window.windowPositivity_of_rh (thesisRH_iff_rh.mpr h)⟩

/-- Photon-free positivity at every integer level ↔ RH. -/
theorem allLevels_iff_rh : (∀ n : ℕ, 2 ≤ n → RH.Thesis.Transfer.PFLevel n) ↔ RiemannHypothesis :=
  ⟨RH.Paths.FirstFailure.rh_of_allLevels, fun h n hn g hg _ =>
    RH.Window.windowPositivity_of_rh (thesisRH_iff_rh.mpr h) n (by exact_mod_cast (by omega : 1 < n)) g hg⟩

/-! ## The live input against the other routes -/

/-- The live path's open input `widen_core` is the rung route's open input. -/
theorem widen_core_iff_rungMap_all :
    (∀ (n : ℕ), 2 ≤ n → RH.Thesis.Transfer.PFLevel ↑n → ∀ (g : ℝ → ℝ), RH.Thesis.IsWindow (↑n + 1) g →
        RH.Thesis.poleMoment g = 0 → 0 ≤ RH.Thesis.weilForm (↑n) g) ↔
      (∀ D : ℝ, 2 < D → D ≤ 4 → RH.RungRoute.RungMap D) :=
  RH.ConnectLeeYang.widen_core_iff_riemannHypothesis.trans rungMap_all_iff_rh.symm

/-- The live path's open input `widen_core` is de Bruijn–Newman's `Λ ≤ 0`. -/
theorem widen_core_iff_lambdaT_le_zero :
    (∀ (n : ℕ), 2 ≤ n → RH.Thesis.Transfer.PFLevel ↑n → ∀ (g : ℝ → ℝ), RH.Thesis.IsWindow (↑n + 1) g →
        RH.Thesis.poleMoment g = 0 → 0 ≤ RH.Thesis.weilForm (↑n) g) ↔ FillM13.LambdaT ≤ 0 :=
  RH.ConnectLeeYang.widen_core_iff_riemannHypothesis.trans lambdaT_le_zero_iff_rh.symm

/-- The live path's open input `widen_core` is Li's criterion. -/
theorem widen_core_iff_li_nonneg :
    (∀ (n : ℕ), 2 ≤ n → RH.Thesis.Transfer.PFLevel ↑n → ∀ (g : ℝ → ℝ), RH.Thesis.IsWindow (↑n + 1) g →
        RH.Thesis.poleMoment g = 0 → 0 ≤ RH.Thesis.weilForm (↑n) g) ↔
      ∀ n : ℕ, 0 ≤ RH.DoorDeBruijn.LiXi.liCoeff n :=
  RH.ConnectLeeYang.widen_core_iff_riemannHypothesis.trans li_nonneg_iff_rh.symm

/-! ## The photon routes: their input is zero-freeness of `(s − 1)·ζ(s)·L(s, χ₋₃)` on `Re s > ½` -/

theorem tendstoLocallyUniformlyOn_const' {f : ℂ → ℂ} {s : Set ℂ} :
    TendstoLocallyUniformlyOn (fun (_ : ℕ) => f) f atTop s :=
  fun _ hu _ _ => ⟨Set.univ, Filter.univ_mem, Filter.Eventually.of_forall fun _ _ _ => refl_mem_uniformity hu⟩

/-- The constant photon tower. -/
theorem photonTower_of_zeroFree (h : ∀ s ∈ U, regularizedL s ≠ 0) : ∃ T : PhotonTower, T.LocallyZeroFree :=
  ⟨{ Φ := fun _ => regularizedL
     analytic := fun _ => regularizedL_differentiable.differentiableOn
     converges := tendstoLocallyUniformlyOn_const' },
   fun _ hKU _ => Filter.Eventually.of_forall fun _ z hz => h z (hKU hz)⟩

/-- Hurwitz (sealed): a locally zero-free photon tower makes `regularizedL` zero-free on `Re s > ½`. -/
theorem zeroFree_of_photonTower (T : PhotonTower) (hT : T.LocallyZeroFree) (h2 : regularizedL 2 ≠ 0) :
    ∀ s ∈ U, regularizedL s ≠ 0 :=
  fun s hs => RH.Hurwitz.ne_zero_of_locally_zeroFree_limit regularizedL
    (regularizedL_differentiable.differentiableOn.analyticOnNhd (isOpen_lt continuous_const Complex.continuous_re))
    h2 T.Φ T.analytic hT T.converges s hs

/-- The photon route's existence input is exactly zero-freeness of `regularizedL` on `Re s > ½`. -/
theorem photonTower_iff_zeroFree (h2 : regularizedL 2 ≠ 0) :
    (∃ T : PhotonTower, T.LocallyZeroFree) ↔ ∀ s ∈ U, regularizedL s ≠ 0 :=
  ⟨fun ⟨T, hT⟩ => zeroFree_of_photonTower T hT h2, photonTower_of_zeroFree⟩

/-- The constant renormalized tower `R̃_k = regularizedL · E` from the same zero-freeness (`E` has none there). -/
theorem renormalizedTower_of_zeroFree (h : ∀ s ∈ U, regularizedL s ≠ 0) :
    ∃ T : RenormalizedTower, T.LocallyZeroFree :=
  ⟨{ R := fun _ s => regularizedL s * E s / (s - 1)
     Rreg := fun _ s => regularizedL s * E s
     reg_eq := fun _ s _ hs1 => by
       have : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
       field_simp
     analytic := fun _ => (regularizedL_differentiable.mul E_differentiable).differentiableOn
     converges := tendstoLocallyUniformlyOn_const' },
   fun _ hKU _ => Filter.Eventually.of_forall fun _ z hz =>
     mul_ne_zero (h z (hKU hz)) (E_ne_zero (hKU hz))⟩

end RH.Connections

#print axioms RH.Connections.rungMap_all_iff_rh
#print axioms RH.Connections.rungMap_iff_zeroFree
#print axioms RH.Connections.rungMap_mono
#print axioms RH.Connections.rungDefinite_all_iff_rh
#print axioms RH.Connections.curveTowerLimit_iff_rh
#print axioms RH.Connections.lambdaT_le_zero_iff_rh
#print axioms RH.Connections.li_nonneg_iff_rh
#print axioms RH.Connections.windowPositivity_iff_rh
#print axioms RH.Connections.allLevels_iff_rh
#print axioms RH.Connections.widen_core_iff_rungMap_all
#print axioms RH.Connections.widen_core_iff_lambdaT_le_zero
#print axioms RH.Connections.widen_core_iff_li_nonneg
#print axioms RH.Connections.photonTower_iff_zeroFree
#print axioms RH.Connections.renormalizedTower_of_zeroFree
