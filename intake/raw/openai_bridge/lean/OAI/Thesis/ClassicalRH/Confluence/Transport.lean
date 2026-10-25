import Mathlib.NumberTheory.LSeries.RiemannZeta
import OAI.Thesis.ClassicalRH.Confluence.EichlerMetric
import OAI.Thesis.ClassicalRH.Confluence.EMap
import OAI.Thesis.ClassicalRH.Confluence.DenseInvariance
import OAI.Thesis.ClassicalRH.Confluence.InvarianceProposition
import OAI.Thesis.ClassicalRH.Confluence.HurwitzMembership
import OAI.Thesis.ClassicalRH.Confluence.DegreeForm
import OAI.Thesis.ClassicalRH.Confluence.PoleParity

/-!
# C8 — the transport hypothesis, stated once

**This file states the operator route's honest open joint as a `Prop`, NOT an axiom**
(`TransportHypothesis`, ratified 2026-07-03 — the same convention as `StabilityTheorem`'s
`StabilityHypothesis`: the open mathematics is carried as a hypothesis, never smuggled in
as an axiom). Everything it rides on is proved (kernel-checked, zero custom axioms) in the
sibling modules:

- `EichlerMetric` (C1): quasi-Hermiticity with positive metric ⟹ real spectrum, exact at
  level 167 (`eichler_relation_167` by kernel `decide`; `quasi_hermitian_real_spectrum` —
  the full characteristic polynomial splits into real roots).
- `EMap` (C4): the exact dilation intertwining `E_map_dilation`, all real u, every λ > 0.
- `DenseInvariance` (C5): `log_primes_dense`; `closed_invariant_of_dense_invariant`.
- `InvarianceProposition` (C6): `dilation_invariant_of_prime_invariant` — a closed set
  invariant under dilation by 2, ½, 3, ⅓ is invariant under every positive dilation.
- `HurwitzMembership` (C7): the Berry–Keating eigenfunctions are theta-sector objects by
  Mathlib's own construction — `hurwitz_is_mellin_of_kernel` (with the pole subtraction,
  checklist item (b), carried inside the upstream statement), `kernel_is_periodization`,
  `kernel_poisson`, `hurwitz_at_zero_is_riemann`.
- `DegreeForm` (C2) and `PoleParity` (C3): the critical circle as PSD boundary (full iff)
  and the ±(√2·M₀)² parity split.

## The statement (ledger: `proof.md`, "The finish" → "Heisenberg + Hurwitz" →
## "The dressing identity and the von Neumann form of (v)")

The dressed Berry–Keating operator — the BBM difference operator on the half-line, with
the pole direction removed (ψ(0) = 0) — acting on the theta sector V (invariant by C6,
containing the eigenfunctions by C7), **is self-adjoint in the η-weighted (Eichler-metric)
completion**: deficiency indices (0, 0), the endpoint form of the finite-level exactness
(0, 0) that C1 kernel-checks at p = 167.

Its trace on ζ, which is what `TransportHypothesis` asserts: for every nontrivial zero z,
the BBM eigenvalue i(2z − 1) is **real**. (The eigenfunction is ψ_z = −ζ(z, ·+1); the
dressing identity ζ(z,x) − ζ(z,x+1) = x^{−z} — exact, script 85 — carries it to the Mellin
character; the boundary value is ψ_z(0) = −ζ(z), so the ψ(0) = 0 condition IS the zero
condition; and self-adjointness in the η-completion forces the eigenvalue real — now a
proved consequence of symmetry, `bbm_eigenvalue_real_of_hypothesis`, rather than an
axiom's assertion.)

Supporting computation (receipts in `../sage/_out/85_dressing_identity_eta_norm.json`):
the η-norm Σ x^{−2σ} is power-divergent for σ < ½, log-marginal on the line (constant =
Euler γ, measured), convergent for σ > ½ — an off-line zero at σ > ½ would give an
η-normalizable eigenfunction with complex eigenvalue, contradicting the hypothesis; and
both von Neumann defect directions die (z = 0: linear η-divergence; z = 1: ζ's pole — the
solution does not exist). The rigorous half-line index theorem is the named open
mathematics of the project (paper v2, §9, open item 1) — constructing `V`, constructing
`A`, and proving `A.IsSymmetric` is exactly `TransportHypothesis`'s content.

Physical form (marked *Interpretation* in the paper): lossless exact scale invariance —
the anomaly-cancellation integers (n_A, n_F, n_{s,0}) = (12, 48, 36) = the Ricci-surgery
counts; the η-metric is the crystal's own measure and nothing is lost on the way to the
continuum.
-/

namespace ClassicalRH.Confluence.Transport

open Complex

/-- **`TransportHypothesis` — the operator route's honest open joint** (replaces the former
axiom `bbm_eigenvalue_real`; a `Prop`, NOT an axiom — the `StabilityHypothesis` convention).
There is a complex inner-product space `V` (the theta/Mellin sector; deliberately not
required complete — `LinearMap.IsSymmetric` needs no completeness) and a symmetric linear
operator `A` on `V` (the dressed BBM difference operator with the `ψ(0) = 0` boundary
condition) such that every nontrivial zero `z` of ζ contributes an eigenvalue `i(2z − 1)`
of `A`. Reality of the eigenvalue is NOT assumed — it is now a theorem below. The open
mathematics: construct `V`, construct `A`, prove symmetry — the half-line index work.

Equivalently (see module docstring): the half-line dressed operator has von Neumann
deficiency indices (0, 0) in the η-metric — the continuum endpoint of the exact
finite-level self-adjointness `ClassicalRH.Confluence.EichlerMetric.
quasi_hermitian_real_spectrum` / `eichler_relation_167`. -/
def TransportHypothesis : Prop :=
  ∃ (V : Type) (_ : NormedAddCommGroup V) (_ : InnerProductSpace ℂ V) (A : V →ₗ[ℂ] V),
    A.IsSymmetric ∧
    ∀ z : ℂ, riemannZeta z = 0 → 0 < z.re → z.re < 1 →
      Module.End.HasEigenvalue A (Complex.I * (2 * z - 1))

/-- **Reality of the BBM eigenvalue, from the hypothesis** (was: the axiom). Pure spectral
theory: symmetric operators have self-conjugate eigenvalues
(`LinearMap.IsSymmetric.conj_eigenvalue_eq_self`); self-conjugate = real
(`Complex.conj_eq_iff_im`). -/
theorem bbm_eigenvalue_real_of_hypothesis (h : TransportHypothesis) :
    ∀ z : ℂ, riemannZeta z = 0 → 0 < z.re → z.re < 1 →
    (Complex.I * (2 * z - 1)).im = 0 := by
  obtain ⟨V, _, _, A, hSym, hEig⟩ := h
  intro z hz h0 h1
  exact Complex.conj_eq_iff_im.mp (hSym.conj_eigenvalue_eq_self (hEig z hz h0 h1))

/-- Reality of i(2z − 1) is exactly Re z = ½ (pure algebra). -/
theorem bbm_real_iff_half (z : ℂ) :
    (Complex.I * (2 * z - 1)).im = 0 ↔ z.re = 1 / 2 := by
  simp [Complex.mul_im, Complex.I_re, Complex.I_im, Complex.sub_re, Complex.sub_im,
    Complex.mul_re]
  constructor <;> intro h <;> linarith

/-- A nontrivial zero of ζ. -/
def IsNontrivialZero (s : ℂ) : Prop :=
  riemannZeta s = 0 ∧ 0 < s.re ∧ s.re < 1

/-- **RH from the transport hypothesis (operator route, conditional form)** — now
hypothesis-taking, exactly matching `vacuum_stability_implies_rh`'s shape. `#print axioms`:
standard trio ONLY. Every other ingredient of the chain — the Eichler metric, the E-map
intertwining, the density and invariance, the Hurwitz membership with its pole
subtraction, the degree-form boundary, the pole parity — is a kernel-checked theorem in
this folder; the sole open mathematics is the hypothesis `TransportHypothesis`, carried
explicitly, never smuggled in as an axiom. -/
theorem riemann_hypothesis_confluence (h : TransportHypothesis) :
    ∀ s : ℂ, IsNontrivialZero s → s.re = 1 / 2 := by
  intro s hs
  exact (bbm_real_iff_half s).mp
    (bbm_eigenvalue_real_of_hypothesis h s hs.1 hs.2.1 hs.2.2)

end ClassicalRH.Confluence.Transport
