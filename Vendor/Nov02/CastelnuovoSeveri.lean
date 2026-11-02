-- VENDORED from intake/raw/plans_2026-11-02/weil_cs/CastelnuovoSeveri.lean@f01645e2 (whole file; commit f01645e2, Castelnuovo-Severi and the Weil bound from the Hodge hypothesis alone; the one owner of HodgeHyp): the module laid out at Gate A as Plans.Nov02.CastelnuovoSeveri, minus the
-- declarations frozen in ['Def_RH_WeilCS'], namespaces {'RH.Plans.WeilCS': 'RH.WeilCS', 'RH.Plans.E8Hodge': 'RH.E8Hodge', 'RH.Plans.HodgeRealisation': 'RH.HodgeRealisation', 'RH.Plans.NaturalHodge': 'RH.NaturalHodge', 'RH.Plans.E8Absorption': 'RH.E8Absorption', 'RH.Plans.DLadder': 'RH.DLadder', 'RH.Plans.CascadeBridge': 'RH.CascadeBridge', 'RH.Plans.Hum167': 'RH.Hum167'} applied, node theorems renamed `_vendored`.
-- Generator: scripts/pipeline/vendor.py unit29. Do not edit; regenerate.
import Mathlib
import Definitions.Def_RH_WeilCS

/-!
# Weil's proof for curves, from the Hodge index alone (2026-11-02)
Tom: "2. is interesting what is in the way is the way..", after "I think the e8 hodge to connect the two sides might be it".

Weil's route to RH for a curve `C` over `𝔽_q` runs entirely through the Hodge index on the surface `C × C`. This file proves that
route abstractly, for ANY symmetric bilinear form satisfying our Hodge hypothesis (the same `HodgeHyp` as
`intake/raw/plans_2026-11-01/hodge/Hodge.lean`, copied), with no geometry:

* `castelnuovo_severi_vendored`: if `f₁, f₂` are isotropic with `f₁·f₂ = 1` (the two fibre classes) and `HodgeHyp B (f₁ + f₂)` (the
  ample class), then `D² ≤ 2 (D·f₁)(D·f₂)` for every `D` — the Castelnuovo–Severi inequality;
* `weil_bound_vendored`: with the diagonal `Δ` and the Frobenius graph `Γ` carrying the intersection numbers of `C × C`
  (`Δ² = 2 − 2g`, `Γ² = q(2 − 2g)`, `Γ·f₁ = 1`, `Γ·f₂ = q`, `Δ·fᵢ = 1`, `Γ·Δ = N` = the number of fixed points of Frobenius),
  the Hodge hypothesis gives `(N − q − 1)² ≤ 4g²q`, i.e. `|N − q − 1| ≤ 2g√q` — Weil's bound, RH for the curve once applied to
  every power of Frobenius.

The map to the Spec ℤ side: the ample class is our photon (pole moment); `Γ` is the graph of the scaling flow at support `x`
(the Berry–Keating / throat dilation `U_x`, sealed), `Γ·Δ` its fixed-point count = the prime side of the explicit formula; the
windows span the photon-orthogonal part (`pfSpan_iff_hodgeHyp`), so `rh_iff_weilHodgeIndex` is exactly this hypothesis.
What is in the way: on `C × C` the Hodge hypothesis is a THEOREM, from Riemann–Roch on the surface plus `h¹ ≥ 0` because `h¹` is a
dimension (`riemannroch/`: `h1_nonneg_iff_rh` runs that surface proof verbatim). For Spec ℤ that one step — `h¹` a dimension, i.e.
the Weil form a squared norm (`paths/SpecZCohomology.lean`) — is the open core. Everything downstream of it is now in Lean.
-/

namespace RH.WeilCS

variable {V : Type*} [AddCommGroup V] [Module ℝ V]




/-- **Castelnuovo–Severi** from the Hodge hypothesis: `D² ≤ 2 (D·f₁)(D·f₂)`. -/
theorem castelnuovo_severi_vendored {B : LinearMap.BilinForm ℝ V} (hsym : ∀ x y, B x y = B y x)
    {f₁ f₂ : V} (h11 : B f₁ f₁ = 0) (h22 : B f₂ f₂ = 0) (h12 : B f₁ f₂ = 1)
    (hH : HodgeHyp B (f₁ + f₂)) (D : V) :
    B D D ≤ 2 * B D f₁ * B D f₂ := by
  set e := B D f₁
  set d := B D f₂
  have h21 : B f₂ f₁ = 1 := by rw [hsym]; exact h12
  have hD := hH (D - d • f₁ - e • f₂) (by
    simp only [map_sub, map_smul, map_add, LinearMap.sub_apply, LinearMap.smul_apply,
      smul_eq_mul, h11, h22, h12, h21]
    ring)
  have hf1D : B f₁ D = e := by rw [hsym]
  have hf2D : B f₂ D = d := by rw [hsym]
  simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
    h11, h22, h12, h21, hf1D, hf2D] at hD
  nlinarith [hD]

/-- **Weil's bound** from the Hodge hypothesis: `(N − q − 1)² ≤ 4g²q`. -/
theorem weil_bound_vendored {B : LinearMap.BilinForm ℝ V} (hsym : ∀ x y, B x y = B y x)
    {f₁ f₂ Δ Γ : V} {g q N : ℝ} (hg : 0 < g)
    (h11 : B f₁ f₁ = 0) (h22 : B f₂ f₂ = 0) (h12 : B f₁ f₂ = 1)
    (hΔ1 : B Δ f₁ = 1) (hΔ2 : B Δ f₂ = 1) (hΔΔ : B Δ Δ = 2 - 2 * g)
    (hΓ1 : B Γ f₁ = 1) (hΓ2 : B Γ f₂ = q) (hΓΓ : B Γ Γ = q * (2 - 2 * g))
    (hΓΔ : B Γ Δ = N) (hH : HodgeHyp B (f₁ + f₂)) :
    (N - q - 1) ^ 2 ≤ 4 * g ^ 2 * q := by
  have hΔΓ : B Δ Γ = N := by rw [hsym]; exact hΓΔ
  have key := castelnuovo_severi_vendored hsym h11 h22 h12 hH ((2 * g) • Γ + (N - q - 1) • Δ)
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    hΔ1, hΔ2, hΔΔ, hΓ1, hΓ2, hΓΓ, hΓΔ, hΔΓ] at key
  nlinarith [key]

end RH.WeilCS
