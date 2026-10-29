-- GENERATED from new-physics/brandt_bridge/BrandtBridge/PhotonRenorm.lean @ 406163015
-- by skeleton subtraction (scripts/extract_decl_graph.lean + extract_sketch_info.lean spans). Def bundle Def_RH_PhotonRenorm_RenormalizedTower: RenormalizedTower, LocallyZeroFree.
-- Generator: scripts/pipeline/gen.py; config scripts/pipeline/units/unit8.json, wave <= 1 (gen.py --units unit2,unit3,unit8 --wave 1).
-- Renaming: the source namespace prefix `BrandtBridge.Bridge.` becomes `RH.` (structure, variables, dot notation kept);
-- `import Mathlib` becomes the Mathlib modules the kept declarations' constants live in (filtered to 0df444a).
-- Module docstring and `#print axioms` lines dropped. Do not edit; regenerate.
import Definitions.Def_RH_PhotonSector_Leta0
import Definitions.Def_RH_DualCancel_Coeffs
import Definitions.Def_RH_PhotonSector_PhotonTower
import Definitions.Def_RH_PhotonRenorm_HeckePoly
import Definitions.Def_RH_PhotonRenorm_E
import Definitions.Def_RH_PhotonRenorm_Ward
import Definitions.Def_RH_PhotonRenorm_Lstar
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Module.Defs
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Calculus.FDeriv.Defs
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Set.Defs
import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Filter.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence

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

/-- **Renormalized photon levels:** `R_k`, with the regularized level `R̃_k` as a field of its own. `R̃_k = (s − 1) R_k`
off the photon pole `s = 1`, and at `s = 1` it carries the residue (`PoleCheck`: the product `(s − 1) R_k` is `0` there,
while the limit `regularizedL 1 · E 1 = L(1, χ₋₃) · E 1 ≠ 0`). `R̃_k` is analytic on `Re s > ½` and converges locally
uniformly to `(s − 1) L_*(s) = regularizedL s · E s`. -/
structure RenormalizedTower where
  R : ℕ → ℂ → ℂ
  Rreg : ℕ → ℂ → ℂ
  reg_eq : ∀ k, ∀ s ∈ U, s ≠ 1 → Rreg k s = (s - 1) * R k s
  analytic : ∀ k, DifferentiableOn ℂ (Rreg k) U
  converges : TendstoLocallyUniformlyOn Rreg
    (fun s => regularizedL s * E s) atTop U

/-- Each compact part of the half-plane is eventually zero-free for the regularized levels `R̃_k`. -/
def RenormalizedTower.LocallyZeroFree (T : RenormalizedTower) : Prop :=
  ∀ K ⊆ U, IsCompact K → ∀ᶠ k in atTop, ∀ z ∈ K, T.Rreg k z ≠ 0

end PhotonRenorm

end

end RH
