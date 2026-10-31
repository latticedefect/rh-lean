-- GENERATED from new-physics/brandt_bridge/BrandtBridge/PhotonRenorm.lean @ 406163015
-- by skeleton subtraction (scripts/extract_decl_graph.lean + extract_sketch_info.lean spans). statement stub of BrandtBridge.Bridge.PhotonRenorm.E_eq_photon_div_ward as RH.PhotonRenorm.E_eq_photon_div_ward (proof cut at `:=`, `by sorry`).
-- Generator: scripts/pipeline/gen.py; config scripts/pipeline/units/unit8.json, wave <= 1 (gen.py --units unit2,unit3,unit8 --wave 1).
-- Renaming: the source namespace prefix `BrandtBridge.Bridge.` becomes `RH.` (structure, variables, dot notation kept);
-- `import Mathlib` becomes the Mathlib modules the kept declarations' constants live in (filtered to 0df444a).
-- Module docstring and `#print axioms` lines dropped. Do not edit; regenerate.
import Architect
import P2M.Util
import Solutions.S_RH_PhotonRenorm_E_eq_photon_div_ward
import Definitions.Def_RH_PhotonSector_Leta0
import Definitions.Def_RH_DualCancel_Coeffs
import Definitions.Def_RH_PhotonSector_PhotonTower
import Definitions.Def_RH_PhotonRenorm_HeckePoly
import Definitions.Def_RH_PhotonRenorm_E
import Definitions.Def_RH_PhotonRenorm_Ward
import Definitions.Def_RH_PhotonRenorm_Lstar
import Definitions.Def_RH_PhotonRenorm_RenormalizedTower
import Mathlib.Algebra.Group.Defs
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Defs.Filter

namespace RH

noncomputable section
open Filter Topology

namespace PhotonRenorm
open PhotonSector

/-! ### The Ward factor: the two photon flavours at the bad places

The Eisenstein photon (Hecke eigenvalue `σ₁(ℓ) = ℓ + 1`, `PhotonSector.photon_LSeries`) has the local
polynomial `(1 − ℓ^{−s})(1 − ℓ^{1−s}) = 1 − (ℓ+1)T + ℓT²`, the Euler factor of `1/(ζ(s) ζ(s−1))`. The CM photon's factor
`E_ℓ` is the same polynomial shifted by `3T` at both `ℓ = 2` and `ℓ = 3`. So their ratio is the Ward factor
`W_ℓ = 1 − 3u_ℓ` with `u_ℓ = T/E_ℓ`. At `ℓ = 2` this is the thesis' lepton-kernel Ward factor
`1 − 3u = (1 − 2^{−s})(1 − 2^{1−s})/(1 + 2^{1−2s})` (the Ihara zeta of the Brandt 2-graph, Jacobian `(1 + 2t²)^H`).
`W_ℓ(1) = 0` at both places: the photon is massless, sitting at the Perron point `x = 3`, `s = 1`. -/

/-- **The photon target in Ward form:** `E(s) = (photon₂/W₂)(photon₃/W₃)`, so
`L_*(s) = L(η₀, s) · ∏_{ℓ = 2, 3} [ζ_ℓ(s) ζ_ℓ(s−1)]^{−1} / W_ℓ(s)`. -/
@[blueprint "thm:photonrenorm-e-eq-photon-div-ward"]
theorem E_eq_photon_div_ward {s : ℂ} (hs : 1 / 2 < s.re) (h2 : ward 0 2 s ≠ 0) (h3 : ward 1 3 s ≠ 0) :
    E s = photonPoly 2 s / ward 0 2 s * (photonPoly 3 s / ward 1 3 s) := by p2m_exact_reverting @P2MW.S_RH_PhotonRenorm_E_eq_photon_div_ward.solution

end PhotonRenorm

end

end RH
