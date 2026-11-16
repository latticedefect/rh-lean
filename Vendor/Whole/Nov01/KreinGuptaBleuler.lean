-- VENDORED from intake/raw/plans_2026-11-01/paths/KreinGuptaBleuler.lean@23fc8cd9 (whole file, sealed as it is; source sha256 78d00cd669201ba23bdec079a1015162b256fdb7ebe36977132ddfc2fd432b70): only the import lines are mapped to the
-- build's modules.
-- Generator: scripts/seal_whole.py. Do not edit; regenerate.
import Vendor.Nov01.ConnectWeil
import Theorems.Thm_RH_Hub_leaf_iff_photonFree
import Theorems.Thm_RH_Hub_leaf_iff_mathlibRH

/-!
# RH as a Krein space of index one: the Gupta–Bleuler form (2026-11-01)
Tom: "born height and krein index is it with the phi scalar fields", "put it in now".

The Weil form on windows is an indefinite (Krein / Pontryagin) form: on every finite window span its Gram matrix `A₀` carries one
negative direction, the ghost, which the pole term cancels. This is the structure of Gupta–Bleuler quantisation of the photon:
the indefinite metric gives the scalar (φ) photon negative norm, the gauge condition selects the physical states, and RH says
the physical norm is positive. Dictionary:
* Krein space: windows with the bilinear Weil form; index κ = number of negative directions of `A₀`;
* the scalar-photon ghost: the single negative direction (`x₀ = A₀⁻¹ c`, `R = c·x₀ < 0`);
* the gauge condition: `poleMoment g = 0` (photon-orthogonal, pole-free);
* the physical states are those windows; **positive physical norm** is photon-free positivity;
* Born weights / heights (interpretation, not formalised here): the positive norms, cf. Gross–Waldspurger
  `w_f ∝ L(f,1) L(f⊗χ_D,1) ≥ 0` and the Néron–Tate / Faltings–Hriljac positivity.

Proved:
* `physical_span_iff_index_one`: on a finite span with a ghost (`A₀ x₀ = c`, `R < 0`), positivity of the physical states is
  exactly "index at most one" (no second negative direction): the sealed `pfSpan_iff_index_le_one`.
* `rh_iff_physical_positive`: **Mathlib's RH ⟺ the physical (gauge-condition) states have nonnegative Weil norm at every scale**.
Exact statements of the open problem; nothing here asserts RH.
-/

namespace RH.Paths.Krein

open RH.Thesis Matrix

/-- The Gupta–Bleuler physical-state condition at support `x`: every pole-free (gauge-condition) window has nonnegative norm. -/
def PhysicalPositive (x : ℝ) : Prop :=
  ∀ g : ℝ → ℝ, IsWindow x g → poleMoment g = 0 → 0 ≤ weilForm x g

/-- **Index one on a finite span.** With a scalar-photon ghost (`A₀ x₀ = c`, `R < 0`), the physical states are positive exactly
when the Krein form has no second negative direction. -/
theorem physical_span_iff_index_one {ι : Type*} [Fintype ι] {y : ℝ} {φ : ι → ℝ → ℝ}
    (hφ : ∀ i, IsWindow y (φ i)) (x : ℝ) (x₀ : ι → ℝ)
    (hx : RH.ConnectWeil.gram x φ *ᵥ x₀ = RH.ConnectWeil.poleVec φ)
    (hR : RH.ConnectWeil.poleVec φ ⬝ᵥ x₀ < 0) :
    RH.ConnectWeil.PFSpan x φ ↔ ∀ u w : ι → ℝ, ∃ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧
      0 ≤ (a • u + b • w) ⬝ᵥ (RH.ConnectWeil.gram x φ *ᵥ (a • u + b • w)) :=
  RH.ConnectWeil.pfSpan_iff_index_le_one_vendored hφ x x₀ hx hR

/-- **RH in Gupta–Bleuler form:** Mathlib's RH ⟺ the physical states have nonnegative norm at every scale. -/
theorem rh_iff_physical_positive : _root_.RiemannHypothesis ↔ ∀ x : ℝ, 1 < x → PhysicalPositive x := by
  rw [← RH.Hub.leaf_iff_mathlibRH, RH.Hub.leaf_iff_photonFree]
  rfl

end RH.Paths.Krein
