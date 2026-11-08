-- GENERATED statement from intake/raw/plans_2026-11-01/ruelle/AsanoLemma.lean@3fa75e06 (whole file; commit 3fa75e06, Asano contraction in general) :: ClassicalRH.LeeYang.AsanoLemma.biaffine_split
-- (intake copy intake/raw/plans_2026-11-01/ruelle/AsanoLemma.lean; laid out at the pin as module Plans.Nov01.Ruelle.AsanoLemma = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit34 (Stage 2 spans; namespaces `ClassicalRH.LeeYang` -> `RH.Ruelle`, `ClassicalRH.BrandtData` -> `RH.Ruelle.BrandtData`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Ruelle_AsanoLemma_biaffine_split
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Finset.Erase
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.SetLike.Basic

namespace RH.Ruelle.AsanoLemma

noncomputable section
open Complex

/-- **The bi-affine split.** For ANY complex-valued weight `w` on
    `Finset (Fin n)` (not depending on `z`), the multi-affine sum
    `Σ_S w(S) · ∏_{k∈S} z(k)` splits, for two fixed distinct indices `i ≠ j`,
    into the bi-affine form `A + z(i)·B + z(j)·C + z(i)·z(j)·D`, where
    `A, B, C, D` are the four filtered sub-sums (over `i∉S∧j∉S`, `i∈S∧j∉S`,
    `i∉S∧j∈S`, `i∈S∧j∈S` respectively, with the `z(i)` and/or `z(j)` factor
    pulled out of the product via `Finset.erase`). This is the generic
    combinatorial engine behind `isingZ`'s bi-affine structure in any two
    spin coordinates: `isingZ`'s weight `exp(-2β·cut(S))` does not depend on
    `z` at all, so `isingZ n J β z` is exactly an instance of this shape —
    but `isingZ` itself lives in `NSpinFull.lean`, imported *after* this
    file, so this lemma is proved here for a fully general weight `w`. -/
@[blueprint "thm:rh-ruelle-asanolemma-biaffine-split"]
theorem biaffine_split {n : ℕ} (w : Finset (Fin n) → ℂ) (z : Fin n → ℂ)
    (i j : Fin n) (hij : i ≠ j) :
    (Finset.univ : Finset (Finset (Fin n))).sum (fun S => w S * S.prod (fun k => z k)) =
      (Finset.univ.filter (fun S => i ∉ S ∧ j ∉ S)).sum
          (fun S => w S * S.prod (fun k => z k))
      + z i * (Finset.univ.filter (fun S => i ∈ S ∧ j ∉ S)).sum
          (fun S => w S * (S.erase i).prod (fun k => z k))
      + z j * (Finset.univ.filter (fun S => i ∉ S ∧ j ∈ S)).sum
          (fun S => w S * (S.erase j).prod (fun k => z k))
      + z i * z j * (Finset.univ.filter (fun S => i ∈ S ∧ j ∈ S)).sum
          (fun S => w S * ((S.erase i).erase j).prod (fun k => z k)) := by p2m_exact_reverting @P2MW.S_RH_Ruelle_AsanoLemma_biaffine_split.solution

end

end RH.Ruelle.AsanoLemma
