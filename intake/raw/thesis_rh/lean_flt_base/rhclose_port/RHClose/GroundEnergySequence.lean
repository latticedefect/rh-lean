/-
Copyright (c) 2026 the Brandt-FCC-Kerr framework authors.
Released under Apache 2.0 license.
-/
import RHClose.Core
import RHClose.Drive
import RiemannHypothesis.KappaNoncollapsing

/-!
# `RHClose.GroundEnergySequence` — RH is the sign of ONE antitone real sequence

**REBUILD RULE (verbatim, binds this file).** SEARCH SPHERE PACKING FIRST — the vendored
Sphere-Packing-Lean corpus (and Mathlib under it) almost always already contains or has
REDUCED what you are about to build. Before any build, derivation, or agent dispatch:
(1) search the corpus under MATHEMATICAL names (not our project names — the nomenclature
differs); (2) name the corpus file whose reduction the work stands on; (3) if no file can be
named, the search has not happened — stop and search. Absence claims require an exhaustive
SHOWN search (terms listed). THE THIRD CORPUS: our own sibling namespaces — `ClassicalRH/`
(incl. `Confluence/`), `RiemannHypothesis/`, `PrimeNumberTheoremAnd/` under `lean_rh_final` —
are corpora under the SAME rule. Every search sweeps them; every absence claim covers them.

**This file introduces NO new mathematics.** It is assembly: every ingredient is already proved
in this tree, and the only content is composing them. Ingredients, all pure trio:

* `KappaNoncollapsing.stabilityHypothesis_iff_groundEnergy_nonneg` — Stability `↔` the ground
  energy is `≥ 0` at every width. (`groundEnergy x` is the infimum of the Rayleigh quotient
  `weilForm x g / mass g` over windows `g` at width `x`.)
* `KappaNoncollapsing.groundEnergy_antitone` — the ground energy is ANTITONE in the width, proved
  directly from `csInf_le_csInf` and `isWindow_mono`: a wider window class can only lower an
  infimum.
* `TheSwing.stability_iff_rh` — Stability `↔` RH.
* `KappaNoncollapsing.groundEnergy_nonneg_of_unconditional_band` — the ground energy is `≥ 0` on a
  certificate-free band `(1, X₀)`, with NO hypothesis.

## What the composition buys

`stabilityHypothesis_iff_groundEnergy_nonneg` quantifies over every real width `x > 1`. Antitonicity
collapses that to any cofinal sequence, because a lower width can never be the first to fail. So RH
is equivalent to the nonnegativity of the single antitone sequence `n ↦ groundEnergy (n + 2)`.

That is a strictly cleaner statement of the joint than the `∀ x : ℝ` form: RH becomes a question about
the sign of a decreasing sequence of real numbers, which either stays `≥ 0` forever or crosses zero
once and never returns. Combined with the unconditional band, the crossing (if any) happens at a
definite finite width, and every width below it is already discharged with no hypothesis at all.

This is the same reduction `KappaNoncollapsing.stabilityHypothesis_of_kappa` performs for a GEOMETRIC
ladder with STRICT positivity; the version here is on the natural numbers and is non-strict, so it is
an `↔` rather than a one-way door, and it needs no ladder parameters.
-/

namespace RHClose.GroundEnergySequence

open RiemannHypothesis RiemannHypothesis.KappaNoncollapsing

noncomputable section

/-- The ground-energy sequence: the Rayleigh infimum at integer widths `n + 2`. -/
def gseq (n : ℕ) : ℝ := groundEnergy ((n : ℝ) + 2)

/-- Every index of the sequence sits above width 1, so the width hypotheses always fire. -/
theorem one_lt_index (n : ℕ) : (1 : ℝ) < (n : ℝ) + 2 := by
  have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  linarith

/-- **The sequence is antitone** — inherited from `groundEnergy_antitone`. -/
theorem gseq_antitone : Antitone gseq := by
  intro m n hmn
  have hm : (1 : ℝ) < (m : ℝ) + 2 := one_lt_index m
  have hle : ((m : ℝ) + 2) ≤ ((n : ℝ) + 2) := by
    have : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hmn
    linarith
  exact groundEnergy_antitone hm hle

/-- **RH is the sign of one antitone real sequence.** No new mathematics: antitonicity collapses
the `∀ x : ℝ, 1 < x` quantifier of `stabilityHypothesis_iff_groundEnergy_nonneg` onto the naturals,
because a lower width can never fail before a higher one. -/
theorem rh_iff_gseq_nonneg :
    RiemannHypothesis.RiemannHypothesis ↔ ∀ n : ℕ, 0 ≤ gseq n := by
  constructor
  · intro hRH n
    exact groundEnergy_nonneg_of_rh hRH (one_lt_index n)
  · intro h
    refine TheSwing.stability_iff_rh.mp ?_
    rw [stabilityHypothesis_iff_groundEnergy_nonneg]
    intro x hx
    obtain ⟨n, hn⟩ := exists_nat_ge x
    have hxle : x ≤ (n : ℝ) + 2 := by linarith
    exact le_trans (h n) (groundEnergy_antitone hx hxle)

/-- **The contrapositive, as a single witness.** RH fails exactly when ONE integer width has a
strictly negative ground energy — a single window at a single integer width refutes it. -/
theorem not_rh_iff_exists_neg :
    ¬ RiemannHypothesis.RiemannHypothesis ↔ ∃ n : ℕ, gseq n < 0 := by
  rw [rh_iff_gseq_nonneg]
  push_neg
  rfl

/-- **The free head of the sequence.** On the unconditional band there is an index below which every
term is already `≥ 0` with no hypothesis whatsoever — so any failure of RH is a failure at a definite
finite index, never at the start. -/
theorem gseq_nonneg_below_band :
    ∃ X₀ : ℝ, 1 < X₀ ∧ ∀ n : ℕ, ((n : ℝ) + 2) < X₀ → 0 ≤ gseq n := by
  obtain ⟨X₀, hX₀, hband⟩ := groundEnergy_nonneg_of_unconditional_band
  exact ⟨X₀, hX₀, fun n hn => hband ((n : ℝ) + 2) (one_lt_index n) hn⟩

/-! ## The head of the sequence is irrelevant — RH lives entirely in the tail

Antitonicity does more than collapse the quantifier onto `ℕ`: since the sequence only ever
DECREASES, a term can never be the first to fail. So nonnegativity anywhere far out forces
nonnegativity everywhere before it, and the first `N` terms carry no information for any `N`.
-/

/-- **RH is a statement about the tail alone.** For ANY starting index `N`, RH is equivalent to
nonnegativity from `N` onwards — the first `N` terms are free, with no band and no certificate. -/
theorem rh_iff_gseq_nonneg_tail (N : ℕ) :
    RiemannHypothesis.RiemannHypothesis ↔ ∀ n : ℕ, N ≤ n → 0 ≤ gseq n := by
  rw [rh_iff_gseq_nonneg]
  exact ⟨fun h n _ => h n, fun h m => le_trans (h (max N m) (le_max_left _ _))
    (gseq_antitone (le_max_right N m))⟩

/-- **RH is nonnegativity INFINITELY OFTEN.** One nonnegative term arbitrarily far out, repeatedly,
is the whole hypothesis: antitonicity propagates each such term backwards over everything before it. -/
theorem rh_iff_gseq_frequently_nonneg :
    RiemannHypothesis.RiemannHypothesis ↔ ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ 0 ≤ gseq n := by
  rw [rh_iff_gseq_nonneg]
  refine ⟨fun h N => ⟨N, le_rfl, h N⟩, fun h m => ?_⟩
  obtain ⟨n, hn, hnn⟩ := h m
  exact le_trans hnn (gseq_antitone hn)

/-- **RH is the sign of ONE REAL NUMBER.** If the ground-energy sequence converges — it is antitone,
so it converges exactly when it is bounded below — then RH holds if and only if its limit is
nonnegative. Every window at every width, collapsed onto the sign of a single limit. -/
theorem rh_iff_limit_nonneg {L : ℝ} (hL : Filter.Tendsto gseq Filter.atTop (nhds L)) :
    RiemannHypothesis.RiemannHypothesis ↔ 0 ≤ L := by
  rw [rh_iff_gseq_nonneg]
  refine ⟨fun h => le_of_tendsto_of_tendsto tendsto_const_nhds hL (Filter.Eventually.of_forall h),
    fun hLnn n => le_trans hLnn (gseq_antitone.le_of_tendsto hL n)⟩

/-- The sequence is bounded above by its first term, so it converges precisely when bounded below —
and by `rh_iff_limit_nonneg` that limit's sign IS the Riemann Hypothesis. -/
theorem gseq_le_head (n : ℕ) : gseq n ≤ gseq 0 := gseq_antitone (Nat.zero_le n)

/-! ## The first LOWER bound on the ground energy

The tree carries only upper bounds on `groundEnergy` (`KappaNoncollapsing.groundEnergy_le`,
`PolyaTransform.groundEnergy_le_tail_unconditional`). An upper bound can never establish RH; the door
`KappaNoncollapsing.rh_of_kappaLaw` — already proved, pure trio — consumes a **lower** bound of the
form `C·e^{−αx} ≤ groundEnergy x` for any `C > 0`. This section supplies the first one.

It is unconditional and it is not yet enough: `−κ(x) = k(0) − 2S_x` is negative and falls like `−4√x`,
while RH needs `0 ≤ groundEnergy x`. Its value is that it makes the gap explicit and it is exactly the
shape `rh_of_kappaLaw` eats, so any later improvement plugs straight into a proved door.
-/

/-- **The first unconditional lower bound on the ground energy**: `−κ(x) ≤ groundEnergy x`, i.e.
`k(0) − 2S_x ≤ groundEnergy x`. Immediate from `GroundState.energy_nonneg` — every one of the three
energy terms `2M₀²`, `E(g)`, `C_x(g)` is nonnegative, so the Rayleigh quotient can never fall below
`−κ(x)`. -/
theorem neg_kappa_le_groundEnergy {x : ℝ} (hx : 1 < x) :
    -(GroundState.kappa x) ≤ groundEnergy x := by
  refine le_csInf (rayleighSet_nonempty hx) ?_
  rintro q ⟨g, hg, hm, rfl⟩
  have hmpos : 0 < mass g := (mass_nonneg g).lt_of_ne (Ne.symm hm)
  have hW : weilForm x g = GroundState.energy x g - GroundState.kappa x * mass g :=
    GroundState.weilForm_eq_energy_sub hx hg
  have hE : 0 ≤ GroundState.energy x g := GroundState.energy_nonneg hx hg
  rw [hW, le_div_iff₀ hmpos]
  linarith

/-- The bound in sequence coordinates: the ground-energy sequence is trapped between `−κ` and its own
first term. RH is the assertion that the lower trap is never actually reached down to `0`. -/
theorem neg_kappa_le_gseq (n : ℕ) : -(GroundState.kappa ((n : ℝ) + 2)) ≤ gseq n :=
  neg_kappa_le_groundEnergy (one_lt_index n)

/-- **The gap, stated exactly.** RH is equivalent to closing the distance between the proved lower
bound `−κ(x)` and `0`: it holds iff the ground energy, which is already known to exceed `−κ`, in fact
exceeds `0`. Any strengthening of `neg_kappa_le_groundEnergy` to a positive right-hand side of the
form `C·e^{−αx}` closes RH through the proved door `KappaNoncollapsing.rh_of_kappaLaw`. -/
theorem rh_of_exp_lower_bound {C : ℝ} (hC : 0 < C) (α : ℝ)
    (h : ∀ x : ℝ, 1 < x → C * Real.exp (-(α * x)) ≤ groundEnergy x) :
    RiemannHypothesis.RiemannHypothesis :=
  RiemannHypothesis.TheSwing.stability_iff_rh.mp
    (stabilityHypothesis_iff_groundEnergy_nonneg.mpr fun x hx =>
      le_trans (mul_pos hC (Real.exp_pos _)).le (h x hx))

end

end RHClose.GroundEnergySequence
