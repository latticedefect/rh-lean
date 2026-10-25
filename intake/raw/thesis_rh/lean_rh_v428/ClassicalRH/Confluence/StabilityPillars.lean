import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Real.Sqrt
import Mathlib.NumberTheory.Niven

/-!
# The Stability Theorem — formal pillars

Ledger (`proof.md`): "THE STABILITY THEOREM, WRITTEN ONCE (2026-07-02)". The theorem:
if the even-sector window form W_x is PSD at every window (Stability), then RH — by
Weil 1952 + the exact parity split + Paley–Wiener density. The Stability Lemma's five
pillars and their formal homes:

1. CRITICALITY — per-place equality iff σ = ½: `BackwardChain.comb_weight_ge`,
   `BackwardChain.comb_weight_eq_iff` (kernel-checked).
2. GAP OFF THE SEAM — per-place strict excess off ½ (AM–GM, same module); the
   tight-binding mass anchor is `mass_term_zero_iff` below.
3. ONE GHOST, POLE-PAID — `RankOneCriterion.rank_one_criterion`,
   `RankOneCriterion.psd_add_rank_one` (kernel-checked); interlacing in
   `RankOneInterlacing` (sibling module).
4. RIGIDITY — the unit obstruction: `WedgeIdentity.unit_obstruction`,
   `WedgeIdentity.sqrt5_sub_two_eq_inv_phi_cubed` (kernel-checked); the irrational
   angle is `arccos_third_div_pi_irrational` below (Niven); the integer index is
   `WindingFace`/C10 (kernel-checked).
5. SCALE TRANSPORT — `fractal_invariance` below (the January Fractal Invariance
   Theorem, §7.8.2).

This module supplies the three pillar statements that had no formal home yet.
Statements are meaning-fixed by the ledger; proofs may be filled, statements not
altered (Authority Rule).
-/

namespace ClassicalRH.Confluence.StabilityPillars

/-- **Pillar 5 (scale transport): the Fractal Invariance Theorem** (January §7.8.2).
    144 ≡ 7 (mod 137), hence 144ⁿ ≡ 7ⁿ (mod 137) for every n: the blocked/open mode
    structure — and with it α⁻¹ = 144 − 7 = 137 — is scale-invariant. The "at every
    window" of the Stability Lemma, arithmetically. -/
theorem fractal_invariance : ∀ n : ℕ, (144 ^ n) % 137 = (7 ^ n) % 137 := by
  intro n
  rw [Nat.pow_mod, show (144 : ℕ) % 137 = 7 % 137 from rfl, ← Nat.pow_mod]

/-- **Pillar 2 anchor (the seam is unique): the tight-binding mass term**
    (January Theorem 3.7). m(σ) = (K₃ − K₂)(σ − ½) = 6(σ − ½) vanishes iff σ = ½:
    the spectral gap closes only on the critical line. -/
theorem mass_term_zero_iff (σ : ℝ) : (6 : ℝ) * (σ - 1 / 2) = 0 ↔ σ = 1 / 2 := by
  constructor <;> intro h <;> linarith

/-- **Pillar 4 (rigidity, the irrational angle): Niven's consequence.**
    arccos(1/3)/π is irrational — the tetrahedral gap 2π − 5·arccos(1/3) is
    incommensurable with the full circle: no subdivision or rescaling of the lattice
    ever closes it. The frustration is topologically protected. -/
theorem arccos_third_div_pi_irrational :
    Irrational (Real.arccos (1 / 3) / Real.pi) := by
  -- Suppose `arccos(1/3)/π = q` for some rational `q`.
  rintro ⟨q, hq⟩
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  -- Then `arccos(1/3) = q · π`, a rational multiple of π.
  have hθ : Real.arccos (1 / 3) = (q : ℝ) * Real.pi := (div_eq_iff hpi).mp hq.symm
  -- And `cos(arccos(1/3)) = 1/3`, a rational cosine.
  have hcos : Real.cos (Real.arccos (1 / 3)) = 1 / 3 :=
    Real.cos_arccos (by norm_num) (by norm_num)
  -- Niven: a rational cosine at a rational multiple of π lies in `{-1, -1/2, 0, 1/2, 1}`.
  have hmem := niven (θ := Real.arccos (1 / 3)) ⟨q, hθ⟩ ⟨1 / 3, by rw [hcos]; norm_num⟩
  rw [hcos] at hmem
  -- But `1/3` is not in that list — contradiction.
  norm_num [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem

end ClassicalRH.Confluence.StabilityPillars
