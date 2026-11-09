# shape_of_the_hole — what the missing object must be, read off the doors and the negatives

Tom: "if I draw a cricle around all those open doors", "if it's hiding we see its shape", "sure go for it" (2026-11-08).
A specification of the missing object in negative space: every line is tagged **[proved]** (a Lean name, with where it
lives), **[measured]** (a receipt with its VERDICT), or **[reading]** (an interpretation, nothing checked). No line here is
a result beyond its tag. Nothing in the DAG.

## The one statement inside the circle
- [proved] Six formulations are equivalent: `RH.Hub.hub : List.TFAE [Leaf, RiemannHypothesis, RH.Thesis.RiemannHypothesis,
  StabilityHypothesis, PhotonFreePositivity, SelfAdjointFace]` (`Theorems/Thm_RH_Hub_hub.lean`, sealed). `dag/ROUTES.md`
  counts 46 sealed equivalences with RH and 99 doors.
- [proved] Every door is a sealed reduction "structure ⇒ RH" whose hypothesis is the open part (`dag/ROUTES.md` §2). In each,
  the hypothesis has two halves: a positivity that is free for the structure (ferromagnetic `J ≥ 0`, `IsSelfAdjoint`,
  `‖K‖ ≤ φ⁻¹`, real-rootedness) and an identification of the structure with ζ (`hconv`, `hspec`, `hW`). The identification
  carries RH every time.
- [proved] The live hole has no weaker form: `RH.Stitch.TransferStep.widen_core_iff` (sealed): the core at `n` is
  `PFLevel (n + 1)`.

## What the object must have
1. [proved] **One closed orbit per prime, length `log p`, weight `Λ(pᵐ)/p^{m/2}` on the `m`-th winding.** The sealed Weil form
   is the trace formula place by place: `RH.KnotsPrimes.weilForm_eq_places`, `orbit_weight`
   (`intake/raw/plans_2026-11-08/knots_primes/KnotsPrimes.lean`, standard axioms).
2. [proved] **A real place contributing `1/(2 sinh(u/2))` summed over `±1`:** `realTrace_exp`, `levy_density_hasSum` (same file).
3. [proved] **An involution whose fixed points carry positivity.** On the line a zero contributes `ĝ(γ)² ≥ 0`
   (`RH.Wire.riemannHypothesis_of_weil_eq_onLine`, sealed: the Weil form as a sum of squares over on-line zeros gives RH);
   per lattice dimension the fold is `RH.FoldOrbits.rungRefl` and `RH.FoldOrbits.rh_iff_no_badRung` (sealed).
   [reading] Off-line zeros would be 2-cycles of `s ↦ 1 − s̄`, contributing `2|ĝ|² cos(2 arg ĝ)`, of either sign.
4. [proved] **An isolated top state (the photon) above a continuum bounded by `2√p`:** `heckeW p` multiplies the pole moment by
   `p + 1` and the line by `p^s + p^{1−s}` (`RH.EisensteinRung.poleMoment_heckeW_eisenstein`,
   `cosTransform_heckeW_eisenstein`, sealed). [reading] The gap is `(√p − 1)²`; an off-line zero is a state with
   `0 < |Im τ| < ½`, inside the gap.
5. [proved] **For the quadratic routes, the cover's monodromy `χ(p)` and weights `Λ(pᵏ)(1 + χ(pᵏ))/√(pᵏ)`:** `quadCover_weight`
   (knots_primes); for `ℚ(√5)` the arithmetic is complete: `RH.GoldenResidue.dedekindZeta_eq` (`ζ_K = ζ · L(χ₅)`, `Re s > 1`),
   `unit_eq`, `regulator_K` (`log φ`), `LFunction_chi5_one` (`L(1, χ₅) = 2 log φ/√5`)
   (`intake/raw/plans_2026-11-08/golden_residue/GoldenResidue.lean`, standard axioms).
6. [proved] **Positivity at the first two levels is true:** `RH.Stitch.B2.photonFree_le_two` (sealed, `x ≤ 2`) and
   `RH.LevelThree.KernelBlock.pfLevel_three_kernel : PFLevel 3` (intake, `level_three/kernel_block/`, built 2026-11-08 by
   another session, standard axioms, not committed at the time of writing).

## What it cannot be (the negatives)
7. [measured] **Not closed geodesics of `Δ(2,3,n)`:** `compute/receipts/2026-11-03_horn_geodesics` (the hyperbolic difference
   does not produce the primes; they come from the continuous spectrum).
8. [measured] **Not a Brandt family sum, and not reached by raising the weight:** `intake/raw/research/sage_2026-10-24/weight_aspect`
   (the target archimedean term is the weight-1 kernel `2 Re ψ(½ + iτ) + log(108/4π²)`, outside the pencil). The same night's
   correction (`LIVE_PROOF.md` §7.12.10): the conductor comes from the Fricke dual window
   (`RH.CMStrip.F_eq_conductor_form`), at weight 2.
9. [measured] **Not a convolution kernel on the imaginary axis:** `intake/raw/plans_2026-11-02/magic_window` (Viazovska's kernel is
   non-convolution by seven orders; the prime part needs a two-variable Hecke kernel).
10. [measured] **Not certified by finitely many cosines at level 3:** `compute/receipts/2026-11-07_rung_two_magic` (negative).
11. [measured] **No selection rule separating the magic function from the weakest window:**
    `compute/receipts/2026-11-08_magic_transport_untapered` (overlap 0.995 / 0.988; negative for the selection rule).
12. [measured] **No golden or split-prime shortcut on the golden form:** `compute/receipts/2026-11-07_golden_split` (negative);
    **no projection-monotone transfer on the `ℚ(i)` form past the first split prime:** `2026-11-08_dedekind_transfer`
    (negative, narrow); **no candidate inequality for `widen_core`:** `2026-11-01_widen_budget` (NEG).
13. [measured] **Not a Fricke-parity Gram, and the Fricke involution is not a symmetry of the fitted generator:**
    `2026-10-26_fricke_parity`, `2026-10-26_hecke_generator` (both negative).
14. [reading] **Not made from units or the pole alone:** §5's golden facts are about `s = 1`; the same pattern holds for every
    real quadratic field with its own unit; nothing there reaches inside the strip.

## The silhouette [reading]
A two-variable, Hecke-equivariant positive structure: closed orbits of length `log p` with the weights of item 1; a real place
of weight 1 (`Γ_ℝ(s)`, kernel item 8) rather than any weight `k ≥ 2`; an involution with no 2-cycles (item 3); an isolated
photon with the gap of item 4; and a positivity that is the Weil form's (the hub), not a finite or convolution certificate
(items 9–11). Such a list is the shape Deninger's programme asks for (a dynamical system on a foliated space with periodic
orbits of length `log p` and a Hodge-type positivity; not in `literature/`, cited from memory, unverified here).

## What would fill it
A structure with the free half (a positivity it has by construction) together with a proof that its trace or partition
function is ζ's explicit formula: the identification half that every door leaves open.
