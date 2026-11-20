-- VENDORED from intake/raw/plans_2026-11-19/heat_step/BrandtLatch.lean@d599b7fd3 (whole file, sealed as it is; source sha256 bdc59efd99d5d24527a52ee6b3bf77632fe060028f2d0e83ccd6fbebb5a2a6b2): only the import lines are mapped to the
-- build's modules.
-- Generator: scripts/seal_whole.py. Do not edit; regenerate.
import Mathlib
import Vendor.Whole.Nov19.BoundGivesHeat
import Definitions.Def_RH_BrandtTower_Pencil
import Theorems.Thm_RH_BrandtTower_pen_cusp_nonneg
import Theorems.Thm_RH_BrandtTower_pen_noNegPlane
import Theorems.Thm_RH_BrandtTower_ip_mulVec_left

/-!
# Brandt Ramanujan latched onto the one-prime door

The deficit of `ζ`'s Hecke step at the prime `q` on a window `v`, `4q · W(v) − W(T_q v)`, is the input of
`RH.BoundGivesHeat.riemannHypothesis_of_ramanujanAt`. Its finite counterpart on a Brandt tower is the pencil
`pen q u v = 4q ⟪u, v⟫ − ⟪T_q u, T_q v⟫`, nonnegative on the cusp space by the tower's Ramanujan field
(`RH.BrandtTower.pen_cusp_nonneg`, the bound FLT proves at every level) and with exactly one negative direction, the photon
(`RH.BrandtTower.pen_noNegPlane`). If `ζ`'s deficit on pole-free windows is a limit of Brandt pencils on cusp vectors, RH
holds (`riemannHypothesis_of_pencil_limit`); the convergence is the open input. A realisation of `ζ`'s Weil form by Brandt
inner products that intertwines `T_q` gives such pencils (`pencil_eq_deficit`).
-/

set_option autoImplicit false
noncomputable section

namespace RH.BrandtLatch

open Filter Topology Matrix RH.Thesis

/-- The deficit of `ζ`'s Hecke step at the prime `q` on the window `v` at level `y`: `4q · W(v) − W(T_q v)`. Proof path:
the input of the one-prime door, in the form a finite side can approximate. -/
def zetaDeficit (q : ℕ) (y : ℝ) (v : ℝ → ℝ) : ℝ :=
  4 * q * weilForm y v - weilForm y (RH.NaturalHodge.heckeW q v)

/-- **Limit door.** Forms that are nonnegative on pole-free windows and converge to `ζ`'s deficit at `q` give the window
bound at `q`. Proof path: the deficit inequality is closed under limits. -/
theorem ramanujanAt_of_deficit_limit {q : ℕ} (D : ℕ → ℝ → (ℝ → ℝ) → ℝ)
    (hD : ∀ k y v, 1 < y → IsWindow y v → IsWindow y (RH.NaturalHodge.heckeW q v) → poleMoment v = 0 →
      0 ≤ D k y v)
    (hconv : ∀ y v, 1 < y → IsWindow y v → IsWindow y (RH.NaturalHodge.heckeW q v) → poleMoment v = 0 →
      Tendsto (fun k => D k y v) atTop (𝓝 (zetaDeficit q y v))) :
    RH.BoundGivesHeat.RamanujanAt q := by
  intro y hy v hv hTv hm
  have h0 : 0 ≤ zetaDeficit q y v :=
    ge_of_tendsto' (hconv y v hy hv hTv hm) (fun k => hD k y v hy hv hTv hm)
  unfold zetaDeficit at h0
  linarith

/-- The limit door with the one-prime door: such forms give Mathlib's `RiemannHypothesis`. -/
theorem riemannHypothesis_of_deficit_limit {q : ℕ} (hq : q.Prime) (D : ℕ → ℝ → (ℝ → ℝ) → ℝ)
    (hD : ∀ k y v, 1 < y → IsWindow y v → IsWindow y (RH.NaturalHodge.heckeW q v) → poleMoment v = 0 →
      0 ≤ D k y v)
    (hconv : ∀ y v, 1 < y → IsWindow y v → IsWindow y (RH.NaturalHodge.heckeW q v) → poleMoment v = 0 →
      Tendsto (fun k => D k y v) atTop (𝓝 (zetaDeficit q y v))) :
    _root_.RiemannHypothesis :=
  RH.BoundGivesHeat.riemannHypothesis_of_ramanujanAt hq (ramanujanAt_of_deficit_limit D hD hconv)

/-- **The Brandt latch.** For Brandt towers `B k` at levels `p k` prime to `q`, maps `Φ k y` from windows to the towers
that send pole-free windows to cusp vectors, and the towers' pencils at `q` on those vectors converging to `ζ`'s deficit at
`q` on every pole-free window: Mathlib's `RiemannHypothesis`. Each pencil is nonnegative on the cusp space by the tower's
Ramanujan field, the bound FLT proves at every level; the open input is the convergence. -/
theorem riemannHypothesis_of_pencil_limit {q : ℕ} (hq : q.Prime) (p : ℕ → ℕ) (B : ∀ k, RH.BrandtTower (p k))
    (hcop : ∀ k, Nat.Coprime q (p k)) (Φ : ∀ k, ℝ → (ℝ → ℝ) → Fin (B k).H → ℂ)
    (hcusp : ∀ k y v, 1 < y → IsWindow y v → poleMoment v = 0 →
      (B k).ip (RH.BrandtTower.photon (B k).H) (Φ k y v) = 0)
    (hconv : ∀ y v, 1 < y → IsWindow y v → IsWindow y (RH.NaturalHodge.heckeW q v) → poleMoment v = 0 →
      Tendsto (fun k => ((B k).pen q (Φ k y v) (Φ k y v)).re) atTop (𝓝 (zetaDeficit q y v))) :
    _root_.RiemannHypothesis :=
  riemannHypothesis_of_deficit_limit hq (fun k y v => ((B k).pen q (Φ k y v) (Φ k y v)).re)
    (fun k y v hy hv _ hm => (B k).pen_cusp_nonneg q hq (hcop k) _ (hcusp k y v hy hv hm)) hconv

/-- The pencil at `q` on `u` is the deficit of the tower's inner product under `T_q`:
`Re pen q u u = 4q · Re⟪u, u⟫ − Re⟪T_q u, T_q u⟫`. -/
theorem pencil_eq_deficit {p : ℕ} (B : RH.BrandtTower p) (q : ℕ) (u : Fin B.H → ℂ) :
    (B.pen q u u).re = 4 * q * (B.ip u u).re - (B.ip (B.T q *ᵥ u) (B.T q *ᵥ u)).re := by
  unfold RH.BrandtTower.pen
  simp [Complex.sub_re, Complex.mul_re]

/-- **The latch for realisations at one prime.** Maps `Φ k y` from windows to Brandt towers at levels prime to `q` that
intertwine the Hecke step at `q` (`Φ(T_q v) = T_q Φ(v)`), send pole-free windows to cusp vectors, and whose inner
products converge to `ζ`'s Weil form on every window: Mathlib's `RiemannHypothesis`. -/
theorem riemannHypothesis_of_intertwining_limit {q : ℕ} (hq : q.Prime) (p : ℕ → ℕ) (B : ∀ k, RH.BrandtTower (p k))
    (hcop : ∀ k, Nat.Coprime q (p k)) (Φ : ∀ k, ℝ → (ℝ → ℝ) → Fin (B k).H → ℂ)
    (hint : ∀ k y v, Φ k y (RH.NaturalHodge.heckeW q v) = (B k).T q *ᵥ Φ k y v)
    (hcusp : ∀ k y v, 1 < y → IsWindow y v → poleMoment v = 0 →
      (B k).ip (RH.BrandtTower.photon (B k).H) (Φ k y v) = 0)
    (hconv : ∀ y v, 1 < y → IsWindow y v →
      Tendsto (fun k => ((B k).ip (Φ k y v) (Φ k y v)).re) atTop (𝓝 (weilForm y v))) :
    _root_.RiemannHypothesis := by
  refine riemannHypothesis_of_pencil_limit hq p B hcop Φ hcusp fun y v hy hv hTv _ => ?_
  have h1 := (hconv y v hy hv).const_mul (4 * (q : ℝ))
  have h2 := hconv y _ hy hTv
  have h3 := h1.sub h2
  refine h3.congr fun k => ?_
  rw [pencil_eq_deficit, hint]

end RH.BrandtLatch

#print axioms RH.BrandtLatch.ramanujanAt_of_deficit_limit
#print axioms RH.BrandtLatch.riemannHypothesis_of_deficit_limit
#print axioms RH.BrandtLatch.riemannHypothesis_of_pencil_limit
#print axioms RH.BrandtLatch.pencil_eq_deficit
#print axioms RH.BrandtLatch.riemannHypothesis_of_intertwining_limit
