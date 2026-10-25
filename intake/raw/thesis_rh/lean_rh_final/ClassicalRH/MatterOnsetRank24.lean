import SpherePacking.ModularForms.CuspFormIsoModforms
import Mathlib.NumberTheory.ModularForms.LevelOne

/-!
# `MatterOnsetRank24` — the cusp space is empty below weight 12, one-dimensional at 12

The dimensional ladder behind the E8/Leech split (`proof.md`, 2026-07-07, "the
dimensional ladder: where matter becomes possible"): a rank-`n` even unimodular
lattice's theta series has weight `k = n/2`. At `n = 8` (weight 4) and `n = 16`
(weight 8) the cusp space `S_k` is ZERO — every even unimodular lattice at those
ranks is FORCED into a pure-Eisenstein ("photon") theta series, with no possible
cuspidal ("matter") correction, regardless of the lattice's actual root count. At
`n = 24` (weight 12), `S_12` is exactly ONE-dimensional (spanned by `Δ`) — the
FIRST weight in the entire level-1 tower where a cusp form exists at all. This is
the precise sense in which "matter becomes possible starting at rank 24": it is a
statement about the dimension of `S_k`, not about any particular lattice, and rank
24 is the exact turning point.

Proved via `CuspForms_iso_Modforms k : CuspForm Γ(1) k ≃ₗ[ℂ] ModularForm Γ(1) (k-12)`
(division by `Δ`, `SpherePacking.ModularForms.CuspFormIsoModforms`, already public)
composed with Mathlib's own boundary facts for the level-one tower
(`ModularForm.levelOne_neg_weight_rank_zero`, `ModularForm.levelOne_weight_zero_rank_one`)
— no Cardinal-subtraction arithmetic needed (that route is unsound in general: infinite
cardinals absorb finite additions, so `1 = 1 + c` does not by itself force `c = 0`
without a separate finiteness hypothesis).
-/

open scoped CongruenceSubgroup

/-- **No matter at weight 4** (rank 8, one copy of E8): the cusp space `S₄` is zero.
Every rank-8 even unimodular lattice's theta series is forced to be pure Eisenstein
— there is no room for a cuspidal correction, whatever the lattice's root count. -/
theorem cuspForm_rank_zero_weight_four :
    Module.rank ℂ (CuspForm (CongruenceSubgroup.Gamma 1) (4 : ℤ)) = 0 := by
  rw [LinearEquiv.rank_eq (CuspForms_iso_Modforms 4)]
  exact ModularForm.levelOne_neg_weight_rank_zero (by norm_num)

/-- **No matter at weight 8** (rank 16, two copies of E8): the cusp space `S₈` is
zero. This is exactly why E8⊕E8 and D16⁺ — two genuinely non-isomorphic rank-16
even unimodular lattices — share the identical theta series `E₄²` (Witt's
classical example): with `S₈ = 0`, theta series at this rank cannot see anything
beyond the Eisenstein direction, so no root-count difference can register. -/
theorem cuspForm_rank_zero_weight_eight :
    Module.rank ℂ (CuspForm (CongruenceSubgroup.Gamma 1) (8 : ℤ)) = 0 := by
  rw [LinearEquiv.rank_eq (CuspForms_iso_Modforms 8)]
  exact ModularForm.levelOne_neg_weight_rank_zero (by norm_num)

/-- **Matter becomes possible at weight 12** (rank 24, three copies of E8 — Leech's
own rank): the cusp space `S₁₂` is exactly ONE-dimensional (spanned by `Δ`). This
is the first weight in the whole level-1 tower with any cusp form at all — the
precise turning point where a lattice's theta series can carry cuspidal content,
and where the 24 Niemeier lattices become distinguishable from each other by
exactly one number (the root count / `q¹` coefficient, which fixes the `Δ`-share). -/
theorem cuspForm_rank_one_weight_twelve :
    Module.rank ℂ (CuspForm (CongruenceSubgroup.Gamma 1) (12 : ℤ)) = 1 := by
  rw [LinearEquiv.rank_eq (CuspForms_iso_Modforms 12)]
  simpa using ModularForm.levelOne_weight_zero_rank_one

/-- **The dimensional ladder, assembled**: `S₄ = S₈ = 0`, `S₁₂ = 1` — matter is
impossible below weight 12 and appears with multiplicity exactly one starting
there. The single theorem statement of "where matter becomes possible." -/
theorem matter_onset_at_rank_24 :
    Module.rank ℂ (CuspForm (CongruenceSubgroup.Gamma 1) (4 : ℤ)) = 0 ∧
    Module.rank ℂ (CuspForm (CongruenceSubgroup.Gamma 1) (8 : ℤ)) = 0 ∧
    Module.rank ℂ (CuspForm (CongruenceSubgroup.Gamma 1) (12 : ℤ)) = 1 :=
  ⟨cuspForm_rank_zero_weight_four, cuspForm_rank_zero_weight_eight,
    cuspForm_rank_one_weight_twelve⟩
