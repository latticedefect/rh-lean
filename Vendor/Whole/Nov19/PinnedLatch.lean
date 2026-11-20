-- VENDORED from intake/raw/plans_2026-11-19/heat_step/PinnedLatch.lean@3e0c393dc (whole file, sealed as it is; source sha256 ffe3f9d8be13a8ecea4d80e92261cc829fd4f8960b6cb06cbeaae9b84e4ee73f): only the import lines are mapped to the
-- build's modules.
-- Generator: scripts/seal_whole.py. Do not edit; regenerate.
import Mathlib
import Vendor.Whole.Nov19.BrandtLatch
import Theorems.Thm_RH_BrandtTower_pen_smul_left
import Theorems.Thm_RH_BrandtTower_pen_smul_right
import Theorems.Thm_RH_BrandtTower_ip_smul_right

/-!
# The Brandt latch with its map pinned

`RH.BrandtLatch.riemannHypothesis_of_pencil_limit` takes maps `Φ k y` from windows to Brandt towers that may be any
functions. Then its convergence input asks no more than RH: under RH, one cusp vector with a positive pencil, scaled by
`√(deficit / pencil)` for each window, meets it (`exists_free_pencil_limit_of_rh`, `free_pencil_limit_iff_rh`), and the
Ramanujan bound is used on that one vector only. Pinned, the map is `ℝ`-linear and intertwines the Hecke step at `q` with
the tower's `T q` (`Pinned`): the pencil on its image is the deficit of the pulled-back form (`pinned_pencil`), and the
door reads (`riemannHypothesis_of_pinned_limit`): those deficits converging to `ζ`'s deficit at `q` give RH, with the
Ramanujan bound used on the whole image. A pinned map vanishes on the image of one monic real polynomial in the Hecke step
(`pinned_kills`): it reads a function only through finitely many values of `T_q`.
-/

set_option autoImplicit false
noncomputable section

namespace RH.PinnedLatch

open Filter Topology Matrix Polynomial RH.Thesis RH.BrandtLatch

/-! ### The map left free -/

/-- **Under RH the free latch's hypotheses hold.** Given, at each tower, a cusp vector `u k` whose pencil at `q` is
positive, the maps `Φ k y v = √(max(deficit, 0) / pen(u k)) · u k` send every window to a cusp vector and have pencils equal
to `ζ`'s deficit at `q` on every pole-free window. -/
theorem exists_free_pencil_limit_of_rh {q : ℕ} (hq : q.Prime) (p : ℕ → ℕ) (B : ∀ k, RH.BrandtTower (p k))
    (u : ∀ k, Fin (B k).H → ℂ) (hu : ∀ k, (B k).ip (RH.BrandtTower.photon (B k).H) (u k) = 0)
    (hpos : ∀ k, 0 < ((B k).pen q (u k) (u k)).re) (hRH : _root_.RiemannHypothesis) :
    ∃ Φ : ∀ k, ℝ → (ℝ → ℝ) → Fin (B k).H → ℂ,
      (∀ k y v, 1 < y → IsWindow y v → poleMoment v = 0 →
        (B k).ip (RH.BrandtTower.photon (B k).H) (Φ k y v) = 0) ∧
      (∀ y v, 1 < y → IsWindow y v → IsWindow y (RH.NaturalHodge.heckeW q v) → poleMoment v = 0 →
        Tendsto (fun k => ((B k).pen q (Φ k y v) (Φ k y v)).re) atTop (𝓝 (zetaDeficit q y v))) := by
  refine ⟨fun k y v =>
    ((Real.sqrt (max (zetaDeficit q y v) 0 / ((B k).pen q (u k) (u k)).re) : ℝ) : ℂ) • u k, ?_, ?_⟩
  · intro k y v _ _ _
    simp only [RH.BrandtTower.ip_smul_right, hu k, mul_zero]
  · intro y v hy hv hTv hm
    have hD : 0 ≤ zetaDeficit q y v := by
      have := RH.BoundGivesHeat.ramanujanAt_of_rh hRH hq y hy v hv hTv hm
      unfold zetaDeficit; linarith
    refine (tendsto_const_nhds (x := zetaDeficit q y v)).congr fun k => ?_
    have hc := hpos k
    simp only [RH.BrandtTower.pen_smul_left, RH.BrandtTower.pen_smul_right, Complex.conj_ofReal]
    rw [← mul_assoc, ← Complex.ofReal_mul, Complex.re_ofReal_mul,
      Real.mul_self_sqrt (div_nonneg (le_max_right _ _) hc.le), max_eq_left hD, div_mul_cancel₀ _ hc.ne']

/-- With the map left free, the latch's hypotheses are RH: they give it (`riemannHypothesis_of_pencil_limit`) and, given
one cusp vector with a positive pencil at each tower, follow from it. -/
theorem free_pencil_limit_iff_rh {q : ℕ} (hq : q.Prime) (p : ℕ → ℕ) (B : ∀ k, RH.BrandtTower (p k))
    (hcop : ∀ k, Nat.Coprime q (p k))
    (u : ∀ k, Fin (B k).H → ℂ) (hu : ∀ k, (B k).ip (RH.BrandtTower.photon (B k).H) (u k) = 0)
    (hpos : ∀ k, 0 < ((B k).pen q (u k) (u k)).re) :
    (∃ Φ : ∀ k, ℝ → (ℝ → ℝ) → Fin (B k).H → ℂ,
      (∀ k y v, 1 < y → IsWindow y v → poleMoment v = 0 →
        (B k).ip (RH.BrandtTower.photon (B k).H) (Φ k y v) = 0) ∧
      (∀ y v, 1 < y → IsWindow y v → IsWindow y (RH.NaturalHodge.heckeW q v) → poleMoment v = 0 →
        Tendsto (fun k => ((B k).pen q (Φ k y v) (Φ k y v)).re) atTop (𝓝 (zetaDeficit q y v))))
      ↔ _root_.RiemannHypothesis :=
  ⟨fun ⟨Φ, hcusp, hconv⟩ => riemannHypothesis_of_pencil_limit hq p B hcop Φ hcusp hconv,
    exists_free_pencil_limit_of_rh hq p B u hu hpos⟩

/-! ### The map pinned -/

/-- The Hecke step at `q` on functions, `g ↦ √q (g(· + log q) + g(· − log q))`, as an `ℝ`-linear map. -/
def heckeL (q : ℕ) : (ℝ → ℝ) →ₗ[ℝ] (ℝ → ℝ) where
  toFun := RH.NaturalHodge.heckeW q
  map_add' f g := by funext w; simp only [RH.NaturalHodge.heckeW, Pi.add_apply]; ring
  map_smul' c f := by
    funext w; simp only [RH.NaturalHodge.heckeW, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

/-- **A pinned map** from functions to a Brandt tower: `ℝ`-linear and intertwining the Hecke step at `q` with the
tower's `T q`, `Φ(T_q v) = T_q Φ(v)`. -/
structure Pinned {p : ℕ} (B : RH.BrandtTower p) (q : ℕ) where
  Φ : (ℝ → ℝ) →ₗ[ℝ] (Fin B.H → ℂ)
  intertwine : ∀ v, Φ (heckeL q v) = B.T q *ᵥ Φ v

/-- The form a pinned map pulls back from the tower: `v ↦ Re⟪Φ v, Φ v⟫`. -/
def Pinned.form {p : ℕ} {B : RH.BrandtTower p} {q : ℕ} (P : Pinned B q) (v : ℝ → ℝ) : ℝ :=
  (B.ip (P.Φ v) (P.Φ v)).re

/-- On the image of a pinned map the pencil at `q` is the deficit of the pulled-back form under the Hecke step. -/
theorem pinned_pencil {p : ℕ} {B : RH.BrandtTower p} {q : ℕ} (P : Pinned B q) (v : ℝ → ℝ) :
    (B.pen q (P.Φ v) (P.Φ v)).re = 4 * q * P.form v - P.form (heckeL q v) := by
  unfold Pinned.form
  rw [P.intertwine, pencil_eq_deficit]

/-- **The pinned latch.** Pinned maps to Brandt towers at levels prime to `q`, sending pole-free windows to cusp
vectors, whose pulled-back forms have deficits `4q · W_k(v) − W_k(T_q v)` converging to `ζ`'s deficit at `q` on every
pole-free window: Mathlib's `RiemannHypothesis`. -/
theorem riemannHypothesis_of_pinned_limit {q : ℕ} (hq : q.Prime) (p : ℕ → ℕ) (B : ∀ k, RH.BrandtTower (p k))
    (hcop : ∀ k, Nat.Coprime q (p k)) (P : ∀ k, ℝ → Pinned (B k) q)
    (hcusp : ∀ k y v, 1 < y → IsWindow y v → poleMoment v = 0 →
      (B k).ip (RH.BrandtTower.photon (B k).H) ((P k y).Φ v) = 0)
    (hconv : ∀ y v, 1 < y → IsWindow y v → IsWindow y (RH.NaturalHodge.heckeW q v) → poleMoment v = 0 →
      Tendsto (fun k => 4 * q * (P k y).form v - (P k y).form (heckeL q v)) atTop (𝓝 (zetaDeficit q y v))) :
    _root_.RiemannHypothesis :=
  riemannHypothesis_of_pencil_limit hq p B hcop (fun k y v => (P k y).Φ v) hcusp
    (fun y v hy hv hTv hm => (hconv y v hy hv hTv hm).congr fun k => (pinned_pencil (P k y) v).symm)

/-! ### What a pinned map reads -/

lemma pinned_pow {p : ℕ} {B : RH.BrandtTower p} {q : ℕ} (P : Pinned B q) (n : ℕ) (v : ℝ → ℝ) :
    P.Φ ((heckeL q ^ n) v) = (B.T q ^ n) *ᵥ P.Φ v := by
  induction n generalizing v with
  | zero => simp
  | succ n ih => rw [pow_succ, Module.End.mul_apply, ih, P.intertwine, Matrix.mulVec_mulVec, ← pow_succ]

/-- A pinned map carries a real polynomial in the Hecke step to the same polynomial in `T q`. -/
lemma pinned_aeval {p : ℕ} {B : RH.BrandtTower p} {q : ℕ} (P : Pinned B q) (Q : ℝ[X]) (v : ℝ → ℝ) :
    P.Φ (aeval (heckeL q) Q v) = (aeval (B.T q) Q) *ᵥ P.Φ v := by
  induction Q using Polynomial.induction_on' with
  | add f g hf hg => simp only [map_add, LinearMap.add_apply, hf, hg, Matrix.add_mulVec]
  | monomial n a =>
    rw [aeval_monomial, aeval_monomial, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
      one_mul, smul_mul_assoc, one_mul, LinearMap.smul_apply, map_smul, pinned_pow, Matrix.smul_mulVec]

/-- **A pinned map reads finitely many Hecke values.** It vanishes on the image of the monic real polynomial
`minpoly ℝ (T q)` in the Hecke step at `q`. -/
theorem pinned_kills {p : ℕ} {B : RH.BrandtTower p} {q : ℕ} (P : Pinned B q) :
    ∃ Q : ℝ[X], Q.Monic ∧ ∀ v, P.Φ (aeval (heckeL q) Q v) = 0 :=
  ⟨minpoly ℝ (B.T q), minpoly.monic (IsIntegral.of_finite ℝ _), fun v => by
    rw [pinned_aeval, minpoly.aeval, Matrix.zero_mulVec]⟩

end RH.PinnedLatch

#print axioms RH.PinnedLatch.exists_free_pencil_limit_of_rh
#print axioms RH.PinnedLatch.free_pencil_limit_iff_rh
#print axioms RH.PinnedLatch.pinned_pencil
#print axioms RH.PinnedLatch.riemannHypothesis_of_pinned_limit
#print axioms RH.PinnedLatch.pinned_kills
