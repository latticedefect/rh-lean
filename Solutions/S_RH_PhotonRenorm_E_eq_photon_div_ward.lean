-- GENERATED from new-physics/brandt_bridge/BrandtBridge/PhotonRenorm.lean @ 406163015 :: BrandtBridge.Bridge.PhotonRenorm.E_eq_photon_div_ward
-- by skeleton subtraction (Stage 1/2 spans): the node's declaration verbatim with its proof, renamed `solution`, plus its
-- inline helpers [] (each module's skeleton kept: namespaces, variables, opens),
-- declared `private` in their real namespaces (so dot notation finds them and files cannot clash); the node is `_root_.P2MW.S_RH_PhotonRenorm_E_eq_photon_div_ward.solution`;
-- node dependencies imported as their Theorems/ stubs: ['RH_PhotonRenorm_heckePoly_ne_zero'].
-- Generator: scripts/pipeline/gen.py; config scripts/pipeline/units/unit8.json, wave <= 1 (gen.py --units unit2,unit3,unit8 --wave 1).
-- `import Mathlib` -> the Mathlib modules of the kept constants (translated to 0df444a) + tactic front doors. Do not edit; regenerate.
import Definitions.Def_RH_PhotonSector_Leta0
import Definitions.Def_RH_DualCancel_Coeffs
import Definitions.Def_RH_PhotonSector_PhotonTower
import Definitions.Def_RH_PhotonRenorm_HeckePoly
import Definitions.Def_RH_PhotonRenorm_E
import Definitions.Def_RH_PhotonRenorm_Ward
import Definitions.Def_RH_PhotonRenorm_Lstar
import Definitions.Def_RH_PhotonRenorm_RenormalizedTower
import Theorems.Thm_RH_PhotonRenorm_heckePoly_ne_zero
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.NeZero
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Algebra.NeZero
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Basic
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Nat
import Mathlib.Algebra.Star.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.Order.Filter.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Defs.Filter

-- ---- from PhotonRenorm.lean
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
theorem _root_.P2MW.S_RH_PhotonRenorm_E_eq_photon_div_ward.solution {s : ℂ} (hs : 1 / 2 < s.re) (h2 : ward 0 2 s ≠ 0) (h3 : ward 1 3 s ≠ 0) :
    E s = photonPoly 2 s / ward 0 2 s * (photonPoly 3 s / ward 1 3 s) := by
  have e2 := heckePoly_ne_zero (a := 0) (p := 2) (by norm_num) (by norm_num) hs
  have e3 := heckePoly_ne_zero (a := 1) (p := 3) (by norm_num) (by norm_num) hs
  have p2 : photonPoly 2 s ≠ 0 := fun h => h2 (by rw [ward, h, zero_div])
  have p3 : photonPoly 3 s ≠ 0 := fun h => h3 (by rw [ward, h, zero_div])
  simp only [E, ward]
  field_simp

end PhotonRenorm

end

end RH
