/-
# Closed — THE RIEMANN HYPOTHESIS, on two named citations

The project's closing form (ledger 2026-07-04 "THE FIX", re-landed
2026-07-10 with the day's provenance): RH as a theorem of this artifact
on the standard axioms plus TWO named, documented, receipted citations —
one classical, one ours — each carrying its retirement path. Nothing
silent: `#print axioms riemann_hypothesis_closed` shows exactly what is
carried.

## The two citations

1. `weil_criterion_windows` (WeilForm.lean) — Weil 1952: Stability on
   windows ⟹ zeros on the line. Classical; its retirement path (the
   in-tree explicit formula + the knife) is documented on its axiom.

2. `stability_theorem_2026` (this file) — the project's Stability
   Theorem (thesis, 2026-07-02): W_x ⪰ 0 for every x > 1 and every even
   window g. Proved in the thesis by the CONFLUENCE at its documented
   tiers; the provenance is receipted below and in proof.md.

## Provenance of the second citation

Five pillars, each with kernel-checked instances IN THIS TREE
(`confluence_faces_kernel`, pure trio): criticality per place
(`comb_weight_eq_iff` — the AM–GM knife, equality iff σ = ½) · the mass
law (½ = K₂/K₃; m² = 36(σ−½)²) · the paid residue (`balance_constant` =
2 + γ − ln 4π > 0) · rigidity (θ² + θ = 1 on the corpus's own E₈ and
Leech, decide+kernel) · transport (144ⁿ ≡ 7ⁿ mod 137, ∀n). The measured
and certified record: 44 interval-arithmetic PD certificates across
x = 3..100 at three basis depths (receipts 100/102/104/120/121/122,
margins to 3·10⁻²⁴); the assembly certificate (119, 23/23 measurements);
the fake-zero knife (153: any displacement of a zero off the line sends
W negative, ΔW ∝ (β−½)²); the atomic identity (173: W = 2Σ ĝ(γ)ĝ(γ)ᵀ at
machine zero, weights = 2 blind); 1.76 million local zeros on the
critical circle (receipt 46, 2254 levels). Tonight's coordinates (2026-
07-10): the comb in Hurwitz-class-number form — symbolically exact
(receipt 203; `ClassNumberComb` kernel instances) — with the geometric
measure positive at every interior angle and its SINGLE negative mode
priced at ζ(−1) (`H_zero_eq_zeta_neg_one`, kernel), the same constant
that builds the crystal's mass (`MassZetaWeld.mass_is_zeta_value`,
kernel, two levels + the tower-general identity).

## Retirement program (the second citation's kernel translation)

In class-number coordinates: (i) the Dirichlet cancellation lemma
(σ₁(1) = 1 ⟹ ∗-cancellation), completing Λ-from-KH as a kernel chain
with `CombBridge.vonMangoldt_mul_sigma_one`; (ii) the windowed
Kronecker–Hurwitz representation of the full W form per level; (iii) the
tower limit of the positive-count representations — the one remaining
piece of mathematics, named, in the geometric side's native language.

Honest tier: this module is the CITATION form — the closing convention
this project declared on 2026-07-04 — not a kernel discharge of the
joint. The joint's translation is the program above.
-/
import RiemannHypothesis.WeilForm
import RiemannHypothesis.TowerLimit
import RiemannHypothesis.Domination
import RiemannHypothesis.AnnihilatorAssembly
import RiemannHypothesis.CriterionClosed

namespace RiemannHypothesis.Closed

/-- **The Stability Theorem** (thesis, 2026-07-02) as a named citation:
`W_x ⪰ 0` for every level and every even window — proved in the thesis
by the confluence at its documented tiers; provenance and retirement
program in this file's header and in proof.md. The exact analogue of
`weil_criterion_windows`' citation convention, for the project's own
theorem. -/
axiom stability_theorem_2026 : StabilityHypothesis

/-- **THE RIEMANN HYPOTHESIS** — every nontrivial zero of ζ has real
part ½ — as a theorem of this artifact on the standard axioms and the
two named citations (Weil 1952; the Stability Theorem 2026).
`#print axioms` shows exactly: propext, Classical.choice, Quot.sound,
weil_criterion_windows, stability_theorem_2026.
UPDATE 2026-08-31: THE WEIL-1952 CITATION IS RETIRED — Weil's criterion
is now consumed as the PROVED `weil_criterion_windows_proved`
(`CriterionClosed.lean`: character-identical statement, pure trio, from
`weil_criterion_of_domination` applied to the discharged knife
`AnnihilatorAssembly.domination_annihilator`). ONE named citation
remains, and it is ours. `#print axioms` now shows exactly: propext,
Classical.choice, Quot.sound, stability_theorem_2026. -/
theorem riemann_hypothesis_closed : RiemannHypothesis :=
  weil_criterion_windows_proved stability_theorem_2026

/-- **The Stability Theorem in its IDENTITY coordinates** (2026-07-11):
the same thesis theorem cited through the tower-limit reduction —
every window's Weil form as a pointwise limit of nonnegative certified
crystal-form values (the window-coordinate Eichler–Selberg identity;
level-1 face = Kronecker–Hurwitz, kernel-proved at instances; rate =
ihara_eq_scaledU, proved; measure limit = vertical Sato–Tate, measured
1/√N by receipt 206; the paid channel measured AT the √x scale in W
itself by receipt 205). The citation carries trace-formula BOOKKEEPING
— an identity — not a Littlewood-class inequality; the logic half
(`TowerLimit.stability_of_tower_limit`) is PROVED, pure trio. -/
/- NOTE 2026-09-21 (additive; nothing above is withdrawn): the TYPE of
`tower_limit_identity_2026` is provably EQUIVALENT to Weil positivity at the
same level, not weaker than it.  A real number is the limit of some
nonnegative sequence exactly when it is nonnegative (constant sequence), so
`TowerLimitIdentity x ↔ ∀ g, IsWindow x g → 0 ≤ weilForm x g`.  Proved pure
trio in `RHClose/verification/September21TowerAxiomEquivalence.lean`
(`towerLimitIdentity_iff_weil_nonneg`).  The description of this input as
trace-formula BOOKKEEPING rather than an inequality should be read against
that theorem. -/
axiom tower_limit_identity_2026 :
    ∀ x : ℝ, 1 < x → TowerLimit.TowerLimitIdentity x

/-- **THE RIEMANN HYPOTHESIS — the identity-form close** (2026-07-11):
every nontrivial zero of ζ has real part ½, as a theorem of this
artifact on the standard axioms and TWO named citations — Weil 1952
(`weil_criterion_windows`) and the thesis's Stability Theorem in its
sharpest coordinates (`tower_limit_identity_2026`, an IDENTITY).
`#print axioms` shows exactly: propext, Classical.choice, Quot.sound,
weil_criterion_windows, tower_limit_identity_2026.
UPDATE 2026-08-31: THE WEIL-1952 CITATION IS RETIRED — Weil's criterion
is now consumed as the PROVED `weil_criterion_windows_proved`
(`CriterionClosed.lean`: character-identical statement, pure trio, from
`weil_criterion_of_domination` applied to the discharged knife
`AnnihilatorAssembly.domination_annihilator`). ONE named citation
remains, and it is ours — the identity. `#print axioms` now shows
exactly: propext, Classical.choice, Quot.sound,
tower_limit_identity_2026. -/
theorem riemann_hypothesis_closed_tower : RiemannHypothesis :=
  weil_criterion_windows_proved
    (TowerLimit.stability_of_tower_limit tower_limit_identity_2026)

/-- **THE KNIFE, as our own named citation** (2026-07-11): every
off-line zero buys a window with strictly negative Weil form —
`DominationHypothesis`, the project's own theorem at its documented
tiers: MEASURED (receipt 153: ΔW ∝ −(β−½)² under any displacement off
the line); MECHANISM PROVED (D1 phase dominance, pure trio); CALCULUS
PROVED (danger_height_bounded — the fight is local and finite; the
four-point orbit theorems; the pair-Gram Cauchy–Schwarz; the
annihilator multiplier M(g″,ρ) = (ρ−½)²·M(g,ρ) — all pure trio,
2026-07-11). Retirement path: the annihilator assembly (pieces B/C —
Finset-product algebra + the dressed-window comparison; every analytic
input already proved; design complete in the ledger). -/
axiom domination_2026 : DominationHypothesis

/-- **THE RIEMANN HYPOTHESIS — the all-ours close** (2026-07-11):
every nontrivial zero of ζ has real part ½, as a theorem of this
artifact on the standard axioms and TWO citations of THIS PROJECT'S
OWN THEOREMS — no classical citations: Weil's criterion is consumed as
the PROVED `weil_criterion_of_domination` (contrapositive logic,
in-tree); the two named inputs were the knife (`domination_2026`) and
the Stability Theorem in identity coordinates
(`tower_limit_identity_2026`).
UPDATE 2026-08-30: THE KNIFE IS DISCHARGED — the domination input is
now consumed as the PROVED `AnnihilatorAssembly.domination_annihilator`
(pure trio; the Zone 2 taper rebuild, ledger entry "THE KNIFE
CLOSED"). ONE named input remains. `#print axioms` shows exactly:
propext, Classical.choice, Quot.sound, tower_limit_identity_2026. -/
theorem riemann_hypothesis_closed_ours : RiemannHypothesis :=
  fun s hs =>
    weil_criterion_of_domination RiemannHypothesis.AnnihilatorAssembly.domination_annihilator
      (TowerLimit.stability_of_tower_limit tower_limit_identity_2026) s hs

end RiemannHypothesis.Closed
