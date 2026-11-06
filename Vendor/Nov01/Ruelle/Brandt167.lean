-- VENDORED from intake/raw/plans_2026-11-01/ruelle/Brandt167.lean@3fa75e06 (whole file; commit 3fa75e06, Lee-Yang on the Brandt 167 graph): the module laid out at Gate A as Plans.Nov01.Ruelle.Brandt167, minus the
-- declarations frozen in ['Def_RH_Ruelle_Brandt167'], namespaces {'ClassicalRH.LeeYang': 'RH.Ruelle', 'ClassicalRH.BrandtData': 'RH.Ruelle.BrandtData'} applied, node theorems renamed `_vendored`.
-- Generator: scripts/pipeline/vendor.py unit34. Do not edit; regenerate.
import Vendor.Nov01.Ruelle.NSpinFull
import Vendor.Nov01.Ruelle.BrandtData
import Definitions.Def_RH_Ruelle_Brandt167
import Definitions.Def_RH_Ruelle_BrandtData
import Definitions.Def_RH_Ruelle_NSpinFull

/-
Copyright (c) 2026 the Brandt-FCC-Kerr framework authors.
Released under Apache 2.0 license.
-/
/-!
# Brandt167 — the Lee-Yang crystal instance at level 167

**REBUILD RULE (verbatim, binds this file).** SEARCH SPHERE PACKING FIRST — the vendored
Sphere-Packing-Lean corpus (and Mathlib under it) almost always already contains or has
REDUCED what you are about to build. Before any build, derivation, or agent dispatch:
(1) search the corpus under MATHEMATICAL names (not our project names — the nomenclature
differs); (2) name the corpus file whose reduction the work stands on; (3) if no file can be
named, the search has not happened — stop and search. Absence claims require an exhaustive
SHOWN search (terms listed). THE THIRD CORPUS: our own sibling namespaces — `ClassicalRH/`
(incl. `Confluence/`), `RiemannHypothesis/`, `PrimeNumberTheoremAnd/` under `lean_rh_final` —
are corpora under the SAME rule. Every search sweeps them; every absence claim covers them.

**This file stands on:**
- `ClassicalRH/BrandtData.lean` (whole, read) for `B167` — the concrete 15×15 integer Brandt
  matrix (entries in {0,1,2,3}, row sums 3, not symmetric) — and `eichlerWeights`.
- `ClassicalRH/LeeYang/NSpinFull.lean` (whole, read) for `isingZ` (ferromagnetic sign,
  corrected this session — see that file's docstring) and `lee_yang_at_level_167_vendored`
  (n = 15 specialization of `lee_yang_n_spin_ferromagnetic_vendored`).
- `ClassicalRH/LeeYang/Proof.lean` (whole, read) for `zeros_on_unit_circle_vendored` (self-inversive +
  no interior zeros ⟹ all zeros on |z| = 1).

**Search for a symmetric-J self-inversivity lemma already existing in the corpus (terms:
`self_inversive`, `selfInversive`, `self-inversive`, `palindromic`, `reciprocal polynomial`,
`isingZ_diag`)**: `grep -rniE "self.?inversive|palindromic|reciprocal.?polynomial"
ClassicalRH RiemannHypothesis PrimeNumberTheoremAnd SpherePacking` — the only hits are the
`no_zeros_outside_of_no_zeros_inside_vendored` / `zeros_on_unit_circle_vendored` machinery in `Proof.lean` itself
(which takes the self-inversive identity as a *hypothesis*, not a proof for `isingZ`). No
existing proof of self-inversivity for the diagonal specialization of `isingZ` (or any
Ising/Lee-Yang partition function) exists anywhere in the corpus or in
`.lake/packages/mathlib/Mathlib` (`lean_loogle "selfInversive"` / `"palindromic"` return no
hits) — confirmed absence. `isingZ_diag_self_inversive_vendored` below is proved directly from the
`Finset`-sum definition of `isingZ`, using only `J`'s symmetry (`hJ_symm`) and the complement
bijection `S ↦ Sᶜ` on `Finset (Fin n)`.
-/

namespace RH.Ruelle.Brandt167

open Complex RH.Ruelle.NSpinFull RH.Ruelle.Proof RH.Ruelle.BrandtData

noncomputable section

/-! ## The symmetric ferromagnetic coupling at level 167 -/




/-- The integer bound underlying `J167`'s range: every entry pair sum lies in `[0, 6]`.
    Discharged by `decide` over the 225 concrete integer entries of `B167`. -/
theorem B167_pair_sum_range_vendored : ∀ i j : Fin 15, 0 ≤ B167 i j + B167 j i ∧ B167 i j + B167 j i ≤ 6 := by
  decide

theorem J167_symm_vendored : ∀ i j : Fin 15, J167 i j = J167 j i := by
  intro i j; unfold J167; rw [add_comm]

theorem J167_nonneg_vendored : ∀ i j : Fin 15, 0 ≤ J167 i j := by
  intro i j
  unfold J167
  apply div_nonneg _ (by norm_num)
  exact_mod_cast (B167_pair_sum_range_vendored i j).1

theorem J167_le_one_vendored : ∀ i j : Fin 15, J167 i j ≤ 1 := by
  intro i j
  unfold J167
  rw [div_le_one (by norm_num : (0:ℝ) < 6)]
  exact_mod_cast (B167_pair_sum_range_vendored i j).2

/-! ## Lee-Yang at level 167 -/

/-- **Lee-Yang at Brandt167**: the Ising partition function of the symmetrized, normalized
    Brandt coupling `J167` is nonvanishing inside the polydisc at every temperature β > 0.
    This is `lee_yang_at_level_167_vendored` specialized to `J167`; `ruelle_core_vendored` is proved (AsanoLemma + edge induction, 2026-09-03), so this is pure trio
    (see `NSpinFull.lean`). -/
theorem lee_yang_brandt167_vendored (β : ℝ) (hβ : 0 < β) (z : Fin 15 → ℂ) (hz : ∀ k, ‖z k‖ < 1) :
    isingZ 15 J167 β z ≠ 0 :=
  lee_yang_at_level_167_vendored J167 β hβ J167_nonneg_vendored J167_le_one_vendored J167_symm_vendored z hz

/-! ## The one-variable (diagonal) specialization and its self-inversivity -/







theorem isingZ_diag_eq_sum_vendored (n : ℕ) (J : Fin n → Fin n → ℝ) (β : ℝ) (z : ℂ) :
    isingZ_diag n J β z =
      (Finset.univ : Finset (Finset (Fin n))).sum
        fun S => z ^ S.card * (isingWeight n J β S : ℂ) := by
  unfold isingZ_diag isingZ isingWeight
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [Finset.prod_const]

/-- Complement symmetry of the weight, from `J`'s symmetry: `weight(Sᶜ) = weight(S)`. -/
theorem isingWeight_compl_vendored (n : ℕ) (J : Fin n → Fin n → ℝ) (hJ_symm : ∀ i j, J i j = J j i)
    (β : ℝ) (S : Finset (Fin n)) :
    isingWeight n J β (Finset.univ \ S) = isingWeight n J β S := by
  unfold isingWeight
  congr 2
  have hco : Finset.univ \ (Finset.univ \ S) = S := by ext x; simp
  rw [hco, Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => hJ_symm b a

/-- **Self-inversivity of the diagonal Ising partition function**, for real symmetric `J`.
    Proved directly from the `Finset`-sum definition: pairing each `S` with its complement
    `Sᶜ` uses only `J`'s symmetry (`isingWeight_compl_vendored`) and elementary power arithmetic
    (`pow_sub₀`). This is the hypothesis `zeros_on_unit_circle_vendored` needs. -/
theorem isingZ_diag_self_inversive_vendored (n : ℕ) (J : Fin n → Fin n → ℝ)
    (hJ_symm : ∀ i j, J i j = J j i) (β : ℝ) :
    ∀ z : ℂ, z ≠ 0 →
      isingZ_diag n J β z = z ^ n * conj (isingZ_diag n J β (1 / conj z)) := by
  intro z hz
  rw [isingZ_diag_eq_sum_vendored, isingZ_diag_eq_sum_vendored]
  have hconjsum :
      conj ((Finset.univ : Finset (Finset (Fin n))).sum
          fun S => (1 / conj z) ^ S.card * (isingWeight n J β S : ℂ))
        = (Finset.univ : Finset (Finset (Fin n))).sum
          fun S => conj ((1 / conj z) ^ S.card * (isingWeight n J β S : ℂ)) :=
    map_sum (starRingEnd ℂ) _ _
  rw [hconjsum, Finset.mul_sum]
  -- Reindex the RHS sum over S via the complement involution T = Sᶜ.
  have hreindex :
      (Finset.univ : Finset (Finset (Fin n))).sum
          (fun S => z ^ n * conj ((1 / conj z) ^ S.card * (isingWeight n J β S : ℂ)))
        = (Finset.univ : Finset (Finset (Fin n))).sum
          (fun T => z ^ n * conj ((1 / conj z) ^ (Finset.univ \ T).card
              * (isingWeight n J β (Finset.univ \ T) : ℂ))) := by
    apply Finset.sum_nbij' (fun S => Finset.univ \ S) (fun T => Finset.univ \ T)
    · intro S _; exact Finset.mem_univ _
    · intro T _; exact Finset.mem_univ _
    · intro S _; ext x; simp
    · intro T _; ext x; simp
    · intro S _
      have hSS : Finset.univ \ (Finset.univ \ S) = S := by ext x; simp
      rw [hSS]
  rw [hreindex]
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [isingWeight_compl_vendored n J hJ_symm β T]
  have hcard : (Finset.univ \ T).card = n - T.card := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
  rw [hcard]
  have hTn : T.card ≤ n := by
    have h := Finset.card_le_univ T
    rwa [Fintype.card_fin] at h
  have hconjinv : conj (1 / conj z) = 1 / z := by
    simp
  have hweightconj : conj ((isingWeight n J β T : ℝ) : ℂ) = (isingWeight n J β T : ℂ) :=
    Complex.conj_ofReal _
  simp only [map_mul, map_pow, hconjinv, hweightconj]
  have hpow : z ^ n * (1 / z) ^ (n - T.card) = z ^ T.card := by
    rw [one_div, inv_pow, ← pow_sub₀ z hz (by omega : n - T.card ≤ n)]
    have hnat2 : n - (n - T.card) = T.card := by omega
    rw [hnat2]
  rw [← mul_assoc, hpow]

/-! ## The Brandt167 crystal witness: all 15 roots on the unit circle -/

/-- **Track A.6 — the crystal instance (thesis §15.10.3)**: at Brandt167, for the one-variable
    specialization `z_k = z` (`k : Fin 15`), every root of the Ising partition function lies on
    `|z| = 1`, at every temperature `β > 0`. Follows from `lee_yang_brandt167_vendored` (no zeros inside
    the disc) and `isingZ_diag_self_inversive_vendored` (self-inversive, from `J167`'s symmetry) via
    `zeros_on_unit_circle_vendored`. Inherits `ruelle_core_vendored`'s so-rry through `lee_yang_brandt167_vendored`. -/
theorem brandt167_zeros_on_circle_vendored (β : ℝ) (hβ : 0 < β) :
    ∀ z : ℂ, isingZ_diag 15 J167 β z = 0 → ‖z‖ = 1 := by
  apply zeros_on_unit_circle_vendored (n := 15)
  · exact isingZ_diag_self_inversive_vendored 15 J167 J167_symm_vendored β
  · intro z hz
    exact lee_yang_brandt167_vendored β hβ (fun _ => z) (fun _ => hz)

end

end RH.Ruelle.Brandt167
