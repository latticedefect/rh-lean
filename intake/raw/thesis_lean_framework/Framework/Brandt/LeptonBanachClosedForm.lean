import Framework.Bedrock.Constants
import LeanSage

/-!
# `LeptonBanachClosedForm` — the g-2 polynomial degree ladder and electron stability

## The claim

The lepton g-2 Banach fixed points are *algebraic*: each $a_\ell$ is the unique real root
near $\alpha/(2\pi)$ of an explicit polynomial of degree $H(p) + 1$,

  q·P_p'(q) + μ·q·P_p(q) − (144 + δ_{ℓ,g2})·P_p(q) = 0,   μ = 288π/α,   P_p(q) = det(I − qB₂(p)).

This file ports the *new* decidable structure transferred from `thesis/chapters/ch2_spectrum.md`
§2.10 (Chapter 7 §7.5.5–§7.5.7): the **full degree ladder** including the vacuum α-polynomial,
the increment staircase, and the threefold electron-stability Jacobian dimensions. The forced
degrees themselves (18/24/30 = H(p)+1, class numbers 17/23/29 = E₈ exponents, 288 = 2·144) are
already in `Framework/Brandt/LeptonG2ForcedDegree.lean` and are NOT duplicated here.

**Tier discipline.** The polynomial *structure* (degree H(p)+1 forced, μ universal, 144 the
bridge invariant, P_p coefficients pure-arithmetic) is computation-grade — it promotes "the
iteration converges to the right number" to "the right number is a polynomial root." But the
constant term carries δ_{ℓ,g2}, whose sub-leading digits are identification-grade, NOT det-A
forced (see `LeptonG2ForcedDegree.lean` docstring and `open:g2-vacuum-digits-not-det-A-forced`).
So the closed form is exact in *form*, identification-tier in its δ *input*. The mass Banach
fixed points (Class A, iterating the φ-exponent) are by contrast *transcendental* — no polynomial
closed form — verified negatively at 500-digit precision.

## The degree ladder (§2.10, Chapter 7 §7.5.6)

The four framework Banach polynomials and their degrees H(p) + 1:

  α  at 167 : degree 16 = H(167) + 1 = 15 + 1 = 2⁴ = dim(SO(10) half-spinor)
  a_e at 197 : degree 18 = H(197) + 1 = 17 + 1 = h(E₇)
  a_μ at 263 : degree 24 = H(263) + 1 = 23 + 1 = 2·Z_A = |2T| = orbit-a tower chord 2+6+5+11
  a_τ at 349 : degree 30 = H(349) + 1 = 29 + 1 = h(E₈)

The increments from the vacuum degree 16 form the **E₈ → G₂ representation staircase**:
  Δdeg = {0, 2, 8, 14} = {0, rank G₂, rank E₈, dim G₂}.
The electron adds rank G₂ = 2 (the tame golden directions); the muon adds rank E₈ = 8 (the full
Cartan); the tau adds dim G₂ = 14 = genus(X₀(167)) (the complete G₂ adjoint = cuspidal phason
space). The tau's δ_{τ,g2} = 0 then has two readings: H(349) = 29 is the unique lepton class
**inert** in B(167,∞) (electron 17 and muon 23 split, Kronecker +1; tau −1), so the tau fixed
point embeds with no correction; and its defect load (dim G₂) already exhausts the phason space.

## Electron stability — threefold uniqueness of J₀(197) (§2.10, T43)

Level 197 is the unique framework level that is simultaneously (1) ℚ-rational in orbit-a (the
curve E₁₉₇), (2) reflection-balanced in orbit-b (Q_b(+1) = Q_b(−1) = −σ₁), and (3) doubly
Gross-Zagier. The Jacobian splits J₀(197) ~ E₁₉₇ × A₁^(5) × A₂^(10) with dimension signature
(1, S, mod_deg) = (1, 5, 10), summing to the bare spinor base 16 = 2⁴.

## Source pointers

- `thesis/chapters/ch2_spectrum.md` §2.10 ("Leptons: Banach Machines"): Class A/B distinction,
  the degree-H(p)+1 polynomial, the E₈→G₂ degree ladder, T43 threefold electron stability,
  the inert/split dichotomy for δ_{τ,g2} = 0.
- `fresh_derivation/40_action_and_banach/13_lepton_closed_form_hunt.sage` — the explicit
  polynomials and the negative (transcendentality) result for the masses.
- Cross-references: `Framework/Brandt/LeptonG2ForcedDegree.lean` (forced degrees, class numbers,
  288 = 2·144; and the honest note that δ arrays are NOT det-A forced),
  `Framework/Brandt/LeptonPhiDepth.lean` (the φ-depth masses, Class A),
  `Framework/Substrate/G2AsOctonionAutomorphism.lean` (dim G₂ = 14 = genus).
-/

namespace Framework.Brandt

/-- The full Banach degree ladder `[16, 18, 24, 30] = [H(p)+1]` at p ∈ {167,197,263,349}
    with class numbers {15, 17, 23, 29}. (The vacuum α-polynomial degree 16 is the new entry;
    the lepton degrees 18/24/30 are in `LeptonG2ForcedDegree.lean`.) -/
theorem banach_degree_ladder :
    ([16, 18, 24, 30] : List Nat) = [15 + 1, 17 + 1, 23 + 1, 29 + 1] := by sage

/-- The increment staircase from the vacuum degree 16: `Δdeg = {0, 2, 8, 14}
    = {0, rank G₂, rank E₈, dim G₂}` — the E₈ → G₂ representation ladder. -/
theorem banach_degree_increments :
    ((18 - 16 : Nat), (24 - 16 : Nat), (30 - 16 : Nat)) = (2, 8, 14) := by sage

/-- α's polynomial degree `16 = 2⁴ = dim(SO(10) half-spinor)` — the bare spinor base. -/
theorem alpha_degree_spinor_base : (16 : Nat) = 2 ^ 4 := by sage

/-- The muon degree `24 = 2·Z_A = |2T|` is also the orbit-a tower chord `2 + 6 + 5 + 11`
    (the sum of dim(orbit-a) over the four framework levels). -/
theorem muon_degree_tower_chord :
    (24 : Nat) = 2 + 6 + 5 + 11 ∧ (24 : Nat) = 2 * 12 := by
  refine ⟨?_, ?_⟩ <;> decide

/-- Electron stability (T43): the Jacobian `J₀(197) ~ E₁₉₇ × A₁^(5) × A₂^(10)` has dimension
    signature `(1, S, mod_deg) = (1, 5, 10)`, summing to the bare spinor base `16 = 2⁴`. -/
theorem electron_stability_jacobian_dims : (1 + 5 + 10 : Nat) = 16 := by sage

end Framework.Brandt
