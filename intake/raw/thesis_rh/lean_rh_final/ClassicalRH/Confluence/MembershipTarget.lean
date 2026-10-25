import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import ClassicalRH.Confluence.Transport
import ClassicalRH.Confluence.StabilityTheorem
import ClassicalRH.Confluence.CloseTarget

/-!
# `MembershipTarget` — the (M) clause, typed (Candidate 2, Tom-ratified 2026-07-02)

The Stability Lemma's residue in interpolation coordinates
(`multiplicative_rv_statement.md`; BRS notes; proposals ratified in
`membership_target_proposals.md`): **(M)** — the finite-window
near-annihilators converge to an object in BRS's class H₁ with vanishing
interpolation data, at which point BRS Corollary 1.1 kills it. This module
types (M) on the **Schwartz carrier** (Paley–Wiener fidelity: the program's
near-annihilators are Fourier images of the compactly supported `IsWindow`
bumps — honestly Schwartz), following the design template extracted from
the package's rigidity chain (`RigidityTemplate`: a SEAM Prop decoupling
the analytic output from its derivation + a cite behind a clean
interface, PINNED to one statement — the universal-over-interfaces form is
inconsistent, see the proposals doc).

**The convention gate is closed** (2026-07-02 analysis, first-hand from
BRS p.2 and Mathlib's kernel): BRS's f̂(ξ) = ∫f(x)e^{−2πixξ}dx IS
Mathlib's `𝓕` — textually identical — so `primeEval` is a DEFINITION,
not an axiom, and the comparison lemma is `rfl`. The 4π in the node is
BRS's own √n-indexing (their p.4), absorbed as written.

Design decisions carried from the ratified proposals:
* zero-side vanishing runs to the zero's MULTIPLICITY `zeroArity ρ`
  (a genuine DEFINITION since 2026-07-03 — the analytic vanishing order
  of ζ at the zero; "∀ j" would trivialize (M) into the identity
  theorem, and multiplicities are open pre-RH);
* the strip-analytic extension is an ∃-witness (Schwartz decay does not
  grant analytic continuation — this is the honest real hypothesis, not
  bookkeeping);
* the reduction from "the annihilator dies" to `NormIdentityExists` is an
  EXPLICIT hypothesis `hReduction` — the paper's closing section, never
  smuggled;
* `brs_corollary_1_1` is the tree's SECOND design axiom (with
  `weil_criterion_windows` — `bbm_eigenvalue_real` was retired 2026-07-03,
  replaced by the Prop `Transport.TransportHypothesis`), cite-grade.
Statements fixed by the ledger; fillers adjust name resolution only.
-/

namespace ClassicalRH.Confluence.MembershipTarget

open ClassicalRH.Confluence

noncomputable section

/-! ## §1. Nodes (BRS Theorem 1.1's basis points) -/

/-- The prime-side node `log n / 4π` (BRS's `f̂(log n/4π)`; equals their
`log √n / 2π` — the √n-indexing of the classical explicit-formula scale).
Callers use `n ≥ 1` only (`Real.log 0 = 0` is Mathlib's junk value and
aliases the true node `log 1 = 0`; `n = 0` is not a term of BRS's sum). -/
def primeNode (n : ℕ) : ℝ := Real.log n / (4 * Real.pi)

/-- The zero-side node `(ρ − 1/2)/i` — genuinely complex pre-RH; RH is the
statement that these are all real. -/
def zeroNode (ρ : ℂ) : ℂ := (ρ - 1 / 2) / Complex.I

/-! ## §2. The prime-side evaluation — a definition, not an axiom -/

/-- **The prime-side evaluation functional**: BRS's `f̂(log n/4π)`,
realized as Mathlib's Schwartz Fourier transform at the node — the SAME
convention (kernel `e^{−2πixξ}`, BRS p.2 = Mathlib's `Real.fourierChar`),
and the same transform the packing wrappers (`PackingCell`) already use. -/
def primeEval (f : SchwartzMap ℝ ℂ) (n : ℕ) : ℂ :=
  FourierTransform.fourierCLE ℂ (SchwartzMap ℝ ℂ) f (primeNode n)

/-- The convention dictionary is definitional. -/
theorem primeEval_eq_fourierCLE (f : SchwartzMap ℝ ℂ) (n : ℕ) :
    primeEval f n =
      FourierTransform.fourierCLE ℂ (SchwartzMap ℝ ℂ) f
        (Real.log n / (4 * Real.pi)) := rfl

/-! ## §3. The named unknown -/

/-- **The zero's multiplicity** `m(ρ)` — now a genuine DEFINITION: the
analytic vanishing order of `riemannZeta` at the zero (Mathlib's
analytic-order machinery), replacing the former axiom-declared symbol
(ratified 2026-07-03; the chain's declared-axiom count drops to the
three citations). -/
noncomputable def zeroArity (ρ : {s : ℂ // Transport.IsNontrivialZero s}) : ℕ :=
  (analyticOrderAt riemannZeta ρ.1).toNat

/-! ## §4. The seam Prop -/

/-- The open strip `|Im z| < 1/2 + ε` — BRS's H₁ domain. -/
def OpenStrip (ε : ℝ) : Set ℂ := {z : ℂ | |z.im| < 1 / 2 + ε}

/-- **The seam Prop (M)**: `f` is an even Schwartz near-annihilator with a
strip-analytic H₁ extension and VANISHING interpolation data on both
sides — prime nodes (all `n ≥ 1`) and zero nodes (through each zero's
arity). Decoupled from HOW `f` arises (the finite-window limit
construction is not referenced), exactly as `HasLeechDistanceSpectrum`
decouples the LP equality case from the lattice classification. -/
def HasVanishingInterpolationData (f : SchwartzMap ℝ ℂ) : Prop :=
  (∀ x : ℝ, f (-x) = f x) ∧
  (∃ (F : ℂ → ℂ) (ε : ℝ), 0 < ε ∧
    (∀ x : ℝ, F (x : ℂ) = f x) ∧
    AnalyticOnNhd ℂ F (OpenStrip ε) ∧
    (∀ ρ : {s : ℂ // Transport.IsNontrivialZero s}, ∀ j : ℕ,
      j < zeroArity ρ → iteratedDeriv j F (zeroNode ρ.1) = 0)) ∧
  (∀ n : ℕ, 1 ≤ n → primeEval f n = 0)

/-! ## §5. The cite axiom (the tree's third design axiom) -/

/-- **BRS Corollary 1.1(i)** (cite — Bondarenko–Radchenko–Seip,
*Fourier interpolation with zeros of zeta and L-functions*,
arXiv:2005.02996v3, 2020; notes at
`Refs/notes/bondarenko_radchenko_seip_2020.md`): an even H₁ function
whose interpolation data vanishes on BOTH sides — every prime node and
every zero node through its multiplicity — is identically zero. Proved,
unconditional (no RH; the zero nodes may be genuinely complex), and
sensitive to every single node. Stated here as its Schwartz
specialization (Schwartz ∩ strip-analytic ⊆ H₁: the (1+|x|)-weighted
integrability is dominated by Schwartz decay). PINNED to this one
statement per the soundness analysis — never quantified over abstract
uniqueness interfaces. -/
axiom brs_corollary_1_1 :
    ∀ f : SchwartzMap ℝ ℂ, HasVanishingInterpolationData f → f = 0

/-! ## §6. The composed target -/

/-- **Death by uniqueness**: the ledger's "at which point Cor 1.1 kills
it," named. -/
theorem annihilator_vanishes {f : SchwartzMap ℝ ℂ}
    (hM : HasVanishingInterpolationData f) : f = 0 :=
  brs_corollary_1_1 f hM

/-- **(M) composed toward (P)**: if the limit object `finf` satisfies the
seam Prop, and the confinement + payment reduction (the paper's closing
section — an EXPLICIT open hypothesis, never smuggled) converts its death
into a square representation of the Weil form, then `NormIdentityExists`
holds. -/
theorem normIdentityExists_of_membership {finf : SchwartzMap ℝ ℂ}
    (hM : HasVanishingInterpolationData finf)
    (hReduction : finf = 0 → CloseTarget.NormIdentityExists) :
    CloseTarget.NormIdentityExists :=
  hReduction (annihilator_vanishes hM)

/-- **(M) composed to RH**, through the kernel-checked chain
(`CloseTarget.rh_of_norm_identity_exists` → `vacuum_stability_implies_rh`
→ Weil's criterion). Axiom trail (kernel-verified 2026-07-03, after the
ratified zeroArity axiom→definition swap): the trio +
`weil_criterion_windows` + `brs_corollary_1_1` — the two design cites
and NOTHING else. -/
theorem rh_of_membership {finf : SchwartzMap ℝ ℂ}
    (hM : HasVanishingInterpolationData finf)
    (hReduction : finf = 0 → CloseTarget.NormIdentityExists) :
    ∀ s : ℂ, Transport.IsNontrivialZero s → s.re = 1 / 2 :=
  CloseTarget.rh_of_norm_identity_exists
    (normIdentityExists_of_membership hM hReduction)

end

end ClassicalRH.Confluence.MembershipTarget
