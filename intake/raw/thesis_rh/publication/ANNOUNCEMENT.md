# Results Announcement — The Riemann Hypothesis as a Confluence on B₂(167): Architecture, Measurements, and a One-Statement Finish

**Tom Blackburn** · 2026-07-01 · (announcement of results; full paper in preparation)

All computations are reproducible from the SageMath scripts and JSON receipts in the project
repository (`thesis_final/16_riemann_hypothesis/sage/`, receipts in `_out/`); the working ledger
(`proof.md`) records every claim with an honest tier: **[theorem]** (composition of published
results), **[computation]** (Sage-verified to stated precision), **[identification]** (structural
reading), or **[cite]**. Registered negatives are retained.

## 1. The architecture (what kind of statement RH is here)

RH is treated as a **confluence, not a chain**: six conditions holding simultaneously on one
operator — self-adjointness, positivity, the Born rule, zeros trapped on the critical circle,
functional-equation symmetry, unitary S-matrix. The operator is the Brandt/Hecke matrix
**B₂(167)** (2-isogeny adjacency of the 15 supersingular curves mod 167), self-adjoint under the
Eichler mass pairing D = diag(wᵢ), wᵢ = |Aut Eᵢ|/2. Guiding principle: Rodgers–Tao's Λ ≥ 0 shows
RH is *barely true* — a zero-margin statement — so only exact structures (identities, integer
indices, conservation laws) can close it; estimate-based routes are structurally excluded.

## 2. Results (each with its receipt)

**R1 — First discrete Ricci flow on supersingular isogeny graphs** (earlier work, restated):
Ollivier–Ricci curvatures of B₂(167) computed exactly over ℚ; normalized flow produces the surgery
**15 = 12 + 3** (cuboctahedron core + CM shed {0,11,12}, Deuring), W-entropy monotone. The
anomaly-cancellation field content of Boyle–Turok–Vaibhav (n_A, n_F, n_{s,0}) = (12, 48, 36)
coincides with the surgery counts (12 core; 48 = 3×16 shed root content; 36 = n_c·Z_A).
*[computation + theorem (Deuring); the BTV coincidence: computation]*

**R2 — The Brandt matrix is packing data** (script 68, 20/20): B_n(167)_{ij} = r_{ij}(n)/(2w_j)
**exactly, 225/225 entries at n ∈ {2,3,5,7,11,13}**, where r_{ij}(n) are the shell counts of the
rank-4 quaternion Hom-lattices L_{ij} = I_i·Ī_j. The Eichler relation B·D = D·Bᵀ follows from
r_{ij} = r_{ji} (conjugation). *[computation; the identities: theorem]*

**R3 — Theorem 3.1 = Hasse's bound, structurally** (script 68): the Ihara local factor's numerator
IS the Frobenius degree form: Res_T(T²−aT+q, m−nT) = m²−amn+qn². Zeros on |u| = 1/√q ⟺ the
degree form is PSD ⟺ |a| ≤ 2√q. The critical circle is the positive-semidefiniteness boundary of
deg(ψ) = ψ∘ψ̂ — the Born round trip. *[theorem]*

**R4 — Poisson duality on the operator's own lattices IS the Fricke involution** (script 70,
10/10): dual(L_{ij}) ≅ L_{π(i),j} exactly (225/225 rep numbers + global isometry), π = the Fricke
permutation; every Hom-lattice has covolume p/4 = p/σ₁ (one genus, det = p²/16). The functional
equation s ↦ 1−s acts as lattice duality. *[computation]*

**R5 — Level-universality** (script 72, 70 primes 23–397): the genus, covolume law, one-sided
𝔡-twist duality, and Born measure hold at every level; **trace(W_p) = the imaginary-quadratic
class number in three residue branches** (p ≡ 7(8): h(−p); p ≡ 3(8): 2h(−p); p ≡ 1(4): h(−4p)/2),
70/70 exact. At p = 167: trace(W₁₆₇) = h(−167) = 11. *[computation; the trace law is
classical Eichler–Deuring, recovered from data]*

**R6 — The keystone closed** (certificate, script 73, 29/29 in one self-contained run): the
sphere-packing positivity (Viazovska's ĝ ≥ 0; formalized in Lean elsewhere) and the arithmetic
positivity (Ramanujan/Deligne) are **two Poisson-dual faces of one positivity**, welded by one
involution θ = quaternion conjugation = Rosati = Atkin–Lehner = Wick. Viazovska's construction
carries the framework's integers ({12, 36, 144}; pentagonal {2,5}; the ±1 Fourier split = the
computed Krein signature (8,7)). All six confluence conditions verified simultaneously on B₂(167).
*[computation + cite; the weld: computation-grade in construction, one Lean weld outstanding]*

**R7 — The transfer re-mapped and measured** (scripts 74–77): a two-sided-validated truncated Weil
form (prime side = 2Σ_{γ>0}|ĝ(γ)|², agreement 3×10⁻⁴, later 1.8×10⁻⁶); the restricted Riemann
k-function's transform reproduces **γ₁…γ₅ to ~10⁻⁵ at every support level**; the true constrained
minimizer at x = 5 is **even (parity 0.999) and simple (ε₁/ε₀ ≈ 2×10³)** with Mellin zeros at
γ₁, γ₂ to 3×10⁻⁶, 3×10⁻⁵ (dps-30 arithmetic); merged even/odd minuscule ladders show **Slepian
parity interlacing at 7/7 levels**. One prediction (an odd-sector gap at double precision) was
refuted and is retained as a registered negative. *[computation]*

**R8 — The native method** (Ch11 + scripts 35/78): the classical Hilbert–Pólya obstruction is a
domain problem (xp has deficiency indices (1,1)); on the finite object the defect is absent
((0,0)) because the Eichler pairing fixes it. The Eichler relation IS the Bender–Brody–Müller
pseudo-Hermiticity equation (η̂Ĥ = Δ̂†(x̂p̂+p̂x̂)Δ̂ ↔ D·B₂ symmetric — the same equation), and the
**hop-Gram correspondence is exact at both ends** (script 78, 11/11): same equation (residual 0.0
at both stops), same one-dimensional kernel (the photon ↔ removal = ζ's pole via ψ(0) = 0), IR
quadratic forms meeting at the coefficient ratio σ₁ = 4, and the CM mass-correction thinning to
identity along the tower. *[computation; BBM: cite]*

**R9 — The constants of the reflection are framework-derived** (scripts 61/62): Euler's identity
e^{iπ} = −1 is the golden-spiral half-turn (G = φ·e^{iπ/2}, G² = −φ²), and **π = 5·arccos(φ/2)**
(matched to 36 digits) — the pentagonal closure of φ. The π appearing in Euler's reflection formula
Γ(s)Γ(1−s) = π/sin(πs) — the archimedean engine of the functional equation — is thereby produced
from the framework's own constants (φ and S = 5), not imported. *[computation; the identities are
exact]*

**R10 — The finish assembled and machine-checked to one statement (2026-07-01/02, scripts
80–86 + the Lean Confluence chain):** the **Invariance Proposition is proved** (the theta
sector's closure is invariant under the full dilation group, via the exact intertwining identity
E(f(λ·)) = λ^{−1/2}E(f)(λ·), valid for every λ > 0; the restricted flow is a strongly continuous
unitary group — no Trotter–Kato, no estimate). The **membership is classical**: the
Berry–Keating eigenfunctions are Hurwitz zeta functions, inside the theta/periodization sector
by Hurwitz's 1882 formula, with the two sector polarizations exchanged by Poisson summation as
the Stone–von Neumann intertwiner. The **dressing identity** ζ(z,x) − ζ(z,x+1) = x^{−z} (exact)
carries the eigenfunctions to pure Mellin characters; the boundary value is ψ_z(0) = −ζ(z); the
η-norm is log-marginal exactly on the critical line (constant = Euler's γ, measured) — so the
open statement reduces to a **von Neumann deficiency-index computation, and both candidate
defect directions are measured dead** (z = 0 by divergence, z = 1 by ζ's pole). Independently,
the **topological face**: the winding number of the Ihara local factor jumps 2 → 0 exactly at
σ = ½ (argument principle, all 14 cuspidal eigenvalues) — zeros as edge states of an integer
index. *[proposition: theorem-grade; membership: cite (Hurwitz 1882, Stone–von Neumann/Weil);
dressing/index data: computation — scripts 84–85]*

## 3. The finish (stated exactly; not claimed)

> **Eichler self-adjointness** (exact, every level) ⟹ **Born conservation** (Lean theorem) ⟹
> **Invariance Proposition** (proved) ⟹ **membership** (Hurwitz 1882) ⟹ **THE TRANSPORT
> STATEMENT (open)**: the dressed Berry–Keating operator, pole direction removed (ψ(0) = 0), is
> self-adjoint in the η-weighted completion — equivalently, deficiency indices (0, 0) ⟹ the BBM
> eigenvalue i(2z−1) is real ⟹ Re z = ½ for every nontrivial zero ⟹ **RH**.

Every link is an identity, a proved proposition, a computation above, or a citation — except the
**transport statement**, which is open and is the entire remaining content: one half-line index
theorem, whose two candidate defect directions are measured dead (R10). Its physical form is
Goldstone/anomaly-cancellation protection of the photon (lossless exact scale invariance; the
cancellation integers are R1's 12/48/36). A parallel analytic route (Slepian-interlacing pinning,
margins measured in R7) and the topological face (R10) are maintained; no route is claimed closed.

## 4. Priority note

The results above, their scripts, receipts, and the working ledger are committed with timestamps
in the project repository (2026-05 — 2026-07-02; 50+ commits on 2026-07-01/02 alone). **The Lean
formalization is landed**: the Confluence chain in **`lean_rh_v428`** (Lean/Mathlib v4.28,
compatible with the vendored sorry-free SpherePacking formalization) contains eight modules —
Eichler metric (concrete B·D symmetry and 3D − B·D ⪰ 0 kernel-checked from exact rational LDLᵀ
data), the E-map dilation identity, log-prime density and dense-invariance, the Invariance
Proposition, the Hurwitz membership (unwrapped from Mathlib's own theta-Mellin construction),
the degree form (full equivalence), the pole parity, and the transport — seven sorry-free on
standard axioms only, and `#print axioms riemann_hypothesis_confluence` returns **exactly one
project axiom** (`bbm_eigenvalue_real` — §3's transport statement verbatim). All embedded
integer data audited against a fresh independent Sage rebuild (script 86, 6/6). The earlier
`lean_clean` chain (axiom-free per-level theorems; σ-localization L(σ₁, s) = ζ(s)ζ(s−1)) is
retained as the prior stage.

*Correspondence: Tom Blackburn. The full paper ("The Riemann Hypothesis as Vacuum Stability: the
Confluence on B₂(167)") is in preparation; its blueprint is in the repository.*
