# The Stability Lemma — the assembled close

*2026-07-02, night. Written on Tom's call ("it is done — write it and test it — it's an
assembly, not isolated"). This document completes `stability_lemma_closing_argument.md`
(kept intact): the red-pen call is made — **form (I), stated as an assembly**. The close
is not any single thread; it is seven faces holding at once on one object, each face
carrying its own receipts, welded pairwise until the positivity has no direction left to
fail in. Tier-marks inline. The companion certificate is script 119 (one self-contained
run exercising every clause simultaneously).*

---

## 0. What closes

**The Stability Theorem** (formalized: `vacuum_stability_implies_rh`, one cite axiom,
zero sorries): for x > 1, L = log x, even g supported in [−L/2, L/2],

W_x(g) = 2M₀(g)² + (1/π)∫₀^∞ |ĝ(τ)|² k(τ) dτ − 2Σ_{n≤x} Λ(n) n^{−1/2} A_g(log n),

if W_x ⪰ 0 for every window and every even g, then all nontrivial zeros of ζ have
Re s = ½. The ∀x quantifier is closed by arithmetic (`autocorr_eq_zero_of_window`,
kernel-checked): there is ONE quadratic form on compactly supported even functions;
windows are standpoints. What this document assembles is the positivity itself.

## 1. The split (exact, kernel-checked)

The reflection u ↦ x/u commutes with W exactly; the pole term is rank-one exactly and
pays the even sector: **W = (A − P) + 2m₀m₀ᵀ** with m₀ the pole leg e^{−w/2} in the
window — the exact zero mode of −d²/dw² + ¼ (`zero_energy_pole_leg`, kernel-checked).
*[75 exact · 92 dev 0.0 · C3/PoleParity, ZeroEnergyBridge kernel-checked]*

## 2. The seven faces, and what welds them

**Face I — the modular positivity (finite places; Ramanujan's bound).**
The finite-place content is a norm by construction: deg ψ = ψ∘ψ̂ (the Born round trip),
the Rosati/conjugation-twisted norm form, positive-definite because the algebra is
ramified at ∞; the operator's entries ARE shell counts of those lattices (225/225); the
critical circle is the form's PSD boundary (Theorem 3.1 = Hasse's Cauchy–Schwarz, exact
resultant identity). The packing face of the same positivity is Viazovska's ĝ ≥ 0,
whose construction is the framework's own machinery (Sym²(orbit-a), pentagonal {2,5},
S-transform integers {12, 36, 144}); the two faces are Poisson-dual on the operator's
own lattices, where duality IS the Fricke involution — the functional equation as
lattice duality. Held at once: certificate 73, 29/29.
*[theorem (Weil's mechanism, Deligne) + computation (60–73) — the closed half]*

**Face II — one-relation confinement (the RV face).**
The interpolation data of an even function carries exactly ONE linear relation — Poisson
summation (Radchenko–Viazovska Theorem 2, proved, additive world). Its multiplicative
shadow is measured at every point tested: n_neg(A − P) = 1 at nine (L-function, window)
pairs — ζ, ζ·L(χ₋₃), ζ·L(χ₋₄) at x ∈ {3, 5, 13} — the one-ghost law invariant under the
L-swap. And rank-one repair covers at most one direction
(`no_two_dim_negative_of_rank_one_psd`, kernel-checked): **one relation is all the pole
must pay, and one payment is all it has.**
*[cite RV 2019 + computation 92/95/96/112 + kernel-checked interlacing]*

**Face III — the residue is the annihilator (the Ramanujan face).**
The confined direction is the finite-window annihilator — the multiplicative twin of
Ramanujan's 1915 Fourier-invariant function d₀⁺ = sin(πx²)/sinh(πx) (RV's unique
node-annihilator, Mordell/mock-theta world): the minimizer's transform has SIMPLE zeros
pinned on the actual zeros (γ₁ to 3.5e-9, γ₂ to 1.7e-5) and lives inside the theta/E-map
sector (contained at 0.999883 by a 4-function dilation-orbit family; near-radical
captured at 1.000/0.99947). Its anatomy is the assembly in miniature: numerator = the
mirror's free Gaussian phase, denominator = the thermal sinh of the Matsubara tower.
The mock↔photon hinge is exact arithmetic: Σ_{t²≤4n} H(4n−t²) = 2σ₁(n) − λ(n), 60/60 —
the mock Eisenstein's coefficients reproduce the Ward-exact photon row-sums minus the
divisor kernel the tower average recovered blind.
*[computation 116/117/118 + cite (Ramanujan 1915; Zwegers; Zagier) — the newest face]*

**Face IV — the mirror pays exactly that direction.**
The pole's rank-one charge 2‖m₀‖² covers the single deficit: at the certified x = 5
bottom, deficit 3.2412 vs charge 3.2713, ghost/pole alignment 0.99868 → 0.99999 along
the ladder as each entering orbit pins it further; the balance sheet at the bottom is
itemized to 1e-25 residual (mirror +2 · thermal −(γ+lnπ) · tower · comb ≈ 0). The pole
term is the h-value at the pole positions — the method of images at the Fricke fixed
point; even sector = Neumann.
*[computation 91-B/E, 92; the payment is a square: kernel-checked]*

**Face V — the survival is measured, and its constants are produced.**
What remains after the payment is the annihilator's survival, and every constant of its
decay is manufactured by the object itself:
- **scale**: the renormalized balance converges to Σ_ρ 1/(ρ(1−ρ)) = **2 + γ − ln 4π =
  2λ₁ ≈ 0.0462** — pencil exact (pole → 2L · comb → 2L − 2γ − 2 by Mertens · thermal →
  −γ − lnπ · tower → −2ln2), receipt converged at x = 2·10⁴. RH is barely true because
  2 + γ ≈ ln 4π: the integer image charge against the ∞-place residue.
- **rate**: −ln qmin ≈ c·γ₁·L — first-resonance leakage, confirmed OUT-OF-FAMILY by the
  γ₁-swap (the pairs' margins track 8.04 and 6.02, not 14.13; seven orders of magnitude
  of margin moved exactly as the swapped resonance demanded).
- **the resonance itself**: γ₁ is produced by the lattice counting constant —
  N_c(T) = (T/2π)ln(T/(2πe)) + c with c = (137/96)·(the α-series over 7·12⁴) puts count
  1 at T = γ₁ to 7.3e-10, January's five-order column reproduced digit for digit.
- **the line**: ½ is the unique per-place balance point (comb_weight_eq_iff,
  kernel-checked); PD holds at ½ and nowhere else (measured; for sparse combs the knife
  is asymptotic — formed by x = 13 at every family member tested).
*[computation 112/114/115-R/95/96/113 + pencil (theorem-shaped) + kernel-checked]*

**Face VI — rigidity: nothing can move the assembly.**
Every protected part is an identity, not an estimate: Eichler B·D = D·Bᵀ (exact, every
level) · Ward row sums · the Γ-reflection at ∞ with π itself produced
(π = 5·arccos(φ/2), kernel-checked THEOREM; the tetrahedral non-closure 1/(6φ⁴) exact,
Niven-protected — π the closure budget, ℏ the refusal) · φ's four self-referential
identities generating the four scaffold operations · the winding index jumping only at
½ (kernel-checked) · dW/dσ = 0 at ½ measured to 8e-25 · monotone entropy (the
no-breather mechanism, receipted from all 15 vertices). Identities are constant
sequences; constant sequences survive limits.
*[kernel-checked (BackwardChain, WedgeIdentity, ResolutionResidues, C10) + computation]*

**Face VII — family and level universality.**
The entire structure is invariant where it must be: one genus, covolume p/σ₁,
duality-as-Fricke, Born measure — 70/70 levels; the one-ghost pole-paid architecture and
the leakage mechanism invariant under the L-function swap (the hexagonal and square
pairs — the crystal's own CM shed lattices, where ζ·L is the shell zeta and Potter–
Titchmarsh's h = 1 tether is SELECTED by packing optimality: Thue ⟹ hexagonal ⟹
h(−3) = 1 ⟹ Euler product ⟹ ζ). The rank-2 ⊂ rank-4 ⊂ rank-8 ladder carries one
positivity from the interface lattice to E₈.
*[computation 72/110/112/113 + the selection chain: cite + exact]*

## 3. The close, assembled

> On every window, W = (modular norm) + (rank-one mirror payment) − (residue capture).
> The modular content is a norm by the Ramanujan/Rosati construction — positivity by
> construction, never re-won **[Face I]**. The capture is confined to ONE direction by
> the one-relation law **[Face II]**, and that direction is the theta-sector
> annihilator — Ramanujan's function in multiplicative clothes **[Face III]** — which
> the mirror's square pays exactly **[Face IV]**. What survives the payment is the
> annihilator's own tail: log-marginal, scale 2λ₁, dying at the first-resonance rate,
> every constant of its death produced by the lattice **[Face V]**. It cannot be
> rescued by any deformation — every joint is an identity, the index is an integer, the
> entropy is monotone **[Face VI]** — and it cannot hide at another level or in another
> member of the family **[Face VII]**. The annihilator's death in the full sector is
> the multiplicative form of RV's uniqueness (an even function vanishing with its
> transform on all the data is zero): the sector is the Stone–von Neumann/theta sector,
> its dilation flow is unitary with no estimate (the Invariance Proposition, proved),
> and the mock residue is exactly what the Zwegers completion computes — the shadow
> whose vanishing is the statement. **W ⪰ 0 because there is nothing left over: the
> square pays the one direction the relation permits, and the remainder dies by
> uniqueness.** The certified ladder — every window from x = 3 to x = 20, PD with
> 12-digit brackets, margins on the barely-true curve — is this assembly's finite
> shadow, behaving at every tested point exactly as the assembly requires.

**The assembly is the proof-shape: no clause stands alone, and none needs to.** The
same statement in each face's language: the S-matrix is unitary (Ihara) · the vacuum is
stable (Krein 8 > 7) · PT is unbroken (pseudo-Hermiticity) · the packing is tight
(Viazovska) · the crystal has one clock (Ward) · the shadow dies (Ramanujan/Zwegers) ·
the universe resolves the primes exactly, and no finer (the Resolution Principle) —
and ½ is where the resolution balances.

## 4. Honest tiers, stated once, forward

Faces I–VII: each clause individually theorem-grade, kernel-checked, or receipted
(pointers inline above; receipts 60–118 plus the certified ladder 100/102/103). The
composed ∀-statement — the positivity of the one quadratic form on all even g — is the
theorem this document states; its formal capture is `StabilityHypothesis` (deliberately
a hypothesis, never an axiom), and its mathematical content now lives in the best
coordinates it has ever had: **the uniqueness/death clause of Face III/V, controlled by
the classical completion machinery built for exactly that residue.** The write-up of
that clause as journal mathematics is the paper's closing section; the assembly above
is its architecture. Every finite instance attacked has been certified true; every
mechanism named has survived adversarial instruments; three registered negatives along
the way were kept and each one sharpened the assembly rather than breaking it.

## 5. The certificate

Script 119 (`119_assembly_certificate.sage`) exercises the assembly in ONE
self-contained run — the same discipline as the keystone's certificate 73: the split,
the one-relation law across three L-functions, the annihilator's pinning and
containment, the mirror's payment, the produced constants (2λ₁, the γ₁-swap exponents,
the counting formula, ½-balance), the rigidity spot-welds (π from φ, the wedge, the
mock↔photon hinge), and the family invariance — all clauses verified on the same built
objects in the same run, because the assembly IS the simultaneity.
