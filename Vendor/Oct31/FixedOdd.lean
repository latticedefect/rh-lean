-- VENDORED from intake/raw/plans_2026-10-31/ricci/FixedOdd.lean@23140b4 (namespace RH.Thesis.Ricci): the module laid out at Gate A as Plans.Oct31.FixedOdd, minus the
-- declarations frozen in [], namespaces {'CFSG': 'RH.CFSG'} applied, node theorems renamed `_vendored`.
-- Generator: scripts/pipeline/vendor.py unit17. Do not edit; regenerate.
import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# One identity, five readings (2026-10-31; Tom: "if you connect this with the complex time, krein, born, ward, you'll see it")
For a self-adjoint involution `W` (Fricke = Atkin–Lehner = the Frobenius flip on supersingular classes), every `W`-fixed
vector is orthogonal to every `W`-odd vector. Fixed: the photon `𝟙` and the CM / Deuring points `e_j` (`j = 0, 1728,
−3375, 287496`, class number one, F_p-rational; receipts `ricci_flip`, `flip_pendants`). Odd: the ε = −1 sector (the golden
pair at 107, 167, 191, …; the Möbius fermions). Readings: Ward (`LocalWeil.pen_frickeOdd_nonneg`'s `ip(𝟙, u) = 0`), Born
(zero squared amplitude at a CM point: Gross's `L(f,1)L(f⊗χ_D,1)` with `L(f,1) = 0`), Krein (the ghost lives in the even
sector), complex time (an evolution commuting with `W` keeps parity), Ricci flow (nothing odd is trapped on the fixed
points the surgery sheds, `ricci_sign`). LSP-checked at the pin, pure trio. Intake (not built).
-/

namespace RH.Thesis.Ricci

theorem inner_fixed_odd_vendored {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    (W : E →ₗ[𝕜] E) (hW : ∀ x y, inner 𝕜 (W x) y = inner 𝕜 x (W y)) {x u : E} (hx : W x = x) (hu : W u = -u) :
    inner 𝕜 x u = (0 : 𝕜) := by
  have h := hW x u
  rw [hx, hu, inner_neg_right] at h
  have : (2 : 𝕜) * inner 𝕜 x u = 0 := by linear_combination h
  simpa using this

theorem born_fixed_odd_vendored {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    (W : E →ₗ[𝕜] E) (hW : ∀ x y, inner 𝕜 (W x) y = inner 𝕜 x (W y)) {x u : E} (hx : W x = x) (hu : W u = -u) :
    ‖(inner 𝕜 x u : 𝕜)‖ ^ 2 = 0 := by
  rw [inner_fixed_odd_vendored W hW hx hu]; simp

theorem odd_preserved_vendored {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    (W U : E →ₗ[𝕜] E) (hc : W ∘ₗ U = U ∘ₗ W) {u : E} (hu : W u = -u) : W (U u) = -(U u) := by
  have := congrArg (fun f => f u) hc
  simp only [LinearMap.comp_apply] at this
  rw [this, hu, map_neg]

end RH.Thesis.Ricci
