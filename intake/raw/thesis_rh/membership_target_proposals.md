# MembershipTarget proposals — typing the (M) clause (PROPOSED, for Tom's red pen)

Date: 2026-07-02 (late). Status: **PROPOSALS ONLY** — nothing applied to the
Lean tree. Produced by a propose-only agent from `multiplicative_rv_statement.md`,
the BRS notes, the existing Confluence chain (StabilityTheorem/CloseTarget), and
the B5 rigidity template (seam Prop + cite-interface, per
`HasLeechDistanceSpectrum` / `kissing_configuration_unique_24_bs81`).

## The shared design (all candidates)

- Nodes: `primeNode n = log n/(4π)` (BRS prime side), `zeroNode ρ = (ρ−1/2)/i`
  (zero side, genuinely complex pre-RH).
- `zeroArity` (BRS's m(ρ), zero multiplicity) = named axiom-declared unknown.
  Deliberate: "∀ j" instead of "j < m(ρ)" would force infinite-order vanishing
  ⟹ f ≡ 0 by the identity theorem — trivializing (M), not typing it.
- The confinement+payment reduction ("annihilator dies ⟹ NormIdentityExists")
  carried as an EXPLICIT undischarged hypothesis `hReduction` in every composed
  theorem — never smuggled.
- Composed targets in each: `annihilator_vanishes`,
  `normIdentityExists_of_membership`, `rh_of_membership` (→
  `CloseTarget.rh_of_norm_identity_exists`).

## THE SOUNDNESS CATCH (governs Candidate 3, matters generally)

An axiom of the form `∀ D : H1Interface, ∀ f, HasVanishingData D f → D.isZero f`
(universally quantified over an UNCONSTRAINED abstract interface) is
**logically inconsistent**: instantiate `Carrier := ℤ`, `isZero := fun _ => False`,
evaluations ≡ 0 — every f vacuously has vanishing data, isZero f is False,
specialize f = 0 ⟹ False. **Cites must be pinned to ONE axiom-postulated
instance** (the shape of `weil_criterion_windows`/`bbm_eigenvalue_real`), never
quantified over the interface type.

## Candidate 1 — carrier `ℝ → ℂ`

Seam Prop: even ∧ (∃ analytic extension F on the strip |Im z| < 1/2+ε with the
BRS (1+|x|) integrability bound, zero-side data vanishing through zeroArity) ∧
prime-side vanishing via an axiom-declared `primeEval`. Cite:
`brs_corollary_1_1 : ∀ f, HasVanishingInterpolationData f → f = 0`.
Trade: most portable (no SpherePacking dependency; matches IsWindow's domain);
cost: primeEval is a bare axiom symbol with an unchecked Fourier-convention risk;
strip analyticity bolted on as ∃.

## Candidate 2 — carrier `SchwartzMap ℝ ℂ` (AGENT-RECOMMENDED; my rec too)

primeEval CONCRETE: `FourierTransform.fourierCLE ℂ (SchwartzMap ℝ ℂ) f (primeNode n)`
— the same Fourier CLE the vendored magic-function proofs already use, one
dimension down. Integrability half of H₁ membership FREE (Schwartz decay ≫
(1+|x|) weight). Strip extension still an ∃-witness (bump-derived Schwartz
functions need not extend). Fidelity argument: the program's actual
near-annihilators are Fourier images of the smooth compactly-supported IsWindow
bumps — by Paley–Wiener these are honestly Schwartz (entire of exponential
type), so this carrier plausibly matches what the limit construction actually
produces, not merely a convenience. Cost: SpherePacking becomes a dependency of
the RH tree module (build-cost question), and the 2π-vs-4π Fourier convention
MUST be checked before the primeEval definition is trusted (proposed: a
registered Sage check + a Lean-side lemma comparing conventions).

## Candidate 3 — abstract `H1Interface` + one postulated instance `brsH1`

Pure data bundle (Carrier, isZero, primeEval, zeroArity, zeroEval); seam Prop
relative to an interface; cite pinned to the single postulated `brsH1` instance
per the soundness catch. Trade: maximal insulation from a future H₁ rewrite;
cost: weakest connection to the tree today (needs a further postulated
embedding from windows), and requires explicit sign-off on
single-instance-not-universal.

## Cannot be faithfully typed yet (all candidates, honest list)

BRS's exact H₁ class (no Mathlib match — deferred via ∃-extension); m(ρ) wiring
to riemannZeta via analyticOrderNatAt (real ANT work, parked as zeroArity); the
Fourier convention check; the limit construction f∞ itself (THE open
mathematics, not a typing gap); the confinement+payment reduction (named
hypothesis, the paper's closing section).

## Ranking (agent's, concurred)

1. Candidate 2 (SchwartzMap) — cost/fidelity best; concrete prime side;
   Paley–Wiener fidelity.
2. Candidate 1 (ℝ → ℂ) — portable, no new dependency, pays integrability by
   hand, unchecked convention axiom.
3. Candidate 3 (interface) — reserve; needs the single-instance sign-off.

**Decision points for Tom:** (a) which carrier; (b) whether the RH tree may
take SpherePacking as a module dependency (Candidate 2) or the module lives in
YMClay instead; (c) register the Fourier-convention check (Sage + Lean lemma)
before landing primeEval — recommended regardless of candidate.
