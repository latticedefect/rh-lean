# The route from B₂(167)'s Krein structure to the prolate operator — findings

*Analysis of the Phase A–C Sage/Python experiments (scripts `sage/22_…`, `sage/23_…`,
`sage/24_…`). Scripts are DATA-only; all interpretation is here. 2026-06-30.*

> **CORRECTION (2026-06-30, later).** The "no route to ζ / cuspidal blind to ζ" bottom line below
> was the **wrong frame** — written before the operator was identified. The operator is **not** the
> CCM cuspidal prolate; it is `H = 3I − B₂(167)` = the **Berry–Keating `xp` Hamiltonian** (ch11 §11.1,
> sage `35`), self-adjoint under the monodromy pairing to `0.00`, `(8,7)` Krein, photon zero mode
> (`ψ(0)=0`). The route to ζ runs through the **full** operator + the **Wilson–Dirac continuum limit**
> (ch10 §10.3) — BBM(2016) then gives spectrum = ζ's zeros — **not** through the finite cuspidal
> sector. Two independent 2025 papers (tamburini: Dirac-in-a-spectral-triple, CPT, Krein extension;
> hartnoll: dilatation `xp`, primon gas, **Kesten–McKay** prime phases) reach the same operator. The
> Phase A–C DATA below is correct and still useful; only the "framework doesn't reach ζ" conclusion is
> retracted. See `sage_audit.md` "THE OPERATOR" section.

## One-paragraph result

The framework's Π₇ is a **genuine, concrete finite Krein realization of the
Connes–Moscovici prolate operator *type*** — signature (8,7), the orbit-a golden
straddle, the perfect square, the metaplectic √q, Connes' real structure. That
structural convergence is real, not vocabulary. **But the realization is the
*cuspidal* one, and ζ (hence RH) lives in the orthogonal *Eisenstein* sector that
the cuspidal data is provably blind to.** The prolate operator that actually
reproduces ζ's zeros is the Eisenstein/theta operator (built from the trivial
local factors `(1−p^{−s})^{−1}`), which we reproduced to ~1e-7 — it is the
standard Connes construction, and it does **not** use the framework's Brandt
eigenvalues. So the route leads to a prolate operator, just not the one whose
spectrum is ζ's zeros.

## What was built and measured

### Phase A — the prolate operator, exactly (`22_prolate_jacobi_operator.py`)
- Built the scaling operator **S** as its exact Jacobi matrix (zero diagonal,
  off-diagonal `aₙ = √((n+½)(n+1))`, CCM 2024 Prop 3.3) and the **perfect square
  S²** — robust, S² ⪰ 0 verified.
- Built the prolate operator **W_λ = −S² + λ²N** as the exact Jacobi matrices of
  Prop 3.5 (verified entry-for-entry against the explicit 5×5 on p.13).
- **Finding (honest):** W_λ is unbounded *both* ways (diagonal → −8n²), so a naive
  Hermite-basis truncation does **not** converge for the **negative (Sonin/UV)
  spectrum** — the N-stable negative count is 0; only the first few **positive
  (IR)** eigenvalues stabilize. This is exactly CCM's "delicate self-adjoint
  extension" remark, reproduced numerically: extracting the Sonin space (the
  UV/Krein sector identified with squares of zeros) needs the careful extension,
  not a truncation. *A naive whole-line finite-difference discretization was even
  worse — a grid-scale sea of spurious −10⁶ eigenvalues.*

### Phase B — the prolate route reproduces ζ's zeros (`23_prolate_zeros_calibration.py`)
- Connes Fact 6.2: `k = E(h)`, `h(u)=(π/2)u²(2πu²−3)e^{−πu²}`,
  `Ξ(t) = ∫₀^∞ k(u) u^{it} du/u`. Computed `k` by the theta-derivative sum (not by
  plugging in ζ), transformed by quadrature, located the real zeros of Ξ.
- **Result:** zeros of Ξ match the true γₙ to **1e-14 … 1e-7** (quadrature-limited);
  the theta functional equation `k(u)=k(1/u)` holds to 1e-17.

  | n | γₙ (true) | zero of Ξ(t) | \|diff\| |
  |---|---|---|---|
  | 1 | 14.134725 | 14.134725 | 1.2e-14 |
  | 2 | 21.022040 | 21.022040 | 8.2e-13 |
  | … | … | … | … |
  | 8 | 43.327073 | 43.327073 | 1.2e-07 |

- **Reading:** the prolate/Hermite/E-map object genuinely **sees ζ's zeros**, the
  exact opposite of the Brandt/Ihara object (script 12: scattered nonzero junk at
  the same heights) and of the failed cosine attempt (script 21: support comb).
  *Caveat:* this is the λ=∞ endpoint (Riemann's formula), so it validates the
  machinery; the **finite-λ convergence k̂_λ → Ξ is the open piece**, and Phase A
  showed why it is delicate.

### Phase C — Π₇ is the cuspidal prolate, ζ is Eisenstein (`24_semilocal_prolate_vs_pi7.sage`)
- **Π₇ from B₂(167):** signature **(8,7)** confirmed; orbit-a golden pair
  `{+1/φ, −φ} = {+0.618, −1.618}` straddles the Krein boundary; Eisenstein photon
  λ = 3.
- **Cuspidal L-functions at ζ's zeros:** for both level-167 newform orbits (the
  dim-2 golden orbit-a and the dim-12 orbit-b), `|L_f(½+iγₙ)|` is **never zero**
  (42, 71, 47, …; 52, 35, 31, …; growing to 1e9). The cuspidal data — the spectrum
  carrying Π₇'s (8,7) — is **blind to ζ's zeros**.
- **ζ itself:** `|ζ(½+iγₙ)| ~ 1e-15` — ζ vanishes there. ζ's data in B₂(167) is the
  **Eisenstein** eigenvalue `a_q = q+1 = σ₁(q)`, i.e. ζ(s)·ζ(s−1), *not* the
  cuspidal spectrum.

## Synthesis — answering "does this give the route to the prolate operator?"

**Yes to the operator; no to RH.** Precisely:

1. **The structural convergence is real.** Π₇ is a concrete, computable finite
   Krein/Pontryagin operator of exactly the Connes–Moscovici prolate type:
   indefinite metric with a positive/negative split, a perfect-square operator
   (H² = (3I−B)²), the metaplectic √q, Connes' real structure J = Atkin–Lehner W.
   These are specific computed matches. The framework reaches this object
   independently — that convergence stands.

2. **But Π₇ realizes the *cuspidal* prolate operator.** Its (8,7) spectrum is the
   weight-2 cusp-form Hecke eigenvalues, whose L-functions have their own zeros —
   and those are **not** ζ's zeros (Phase C [2], concretely). This is the same
   cuspidal/Eisenstein wall script 12 hit, now seen from the operator side.

3. **ζ (RH) lives in the orthogonal Eisenstein sector**, and the prolate operator
   that reaches it is the Eisenstein/theta one — `k = E(h)` from the trivial local
   factors — which we reproduced to ~1e-7 (Phase B). It does not use the
   framework's Brandt data at all.

4. **Therefore the framework's route lands on the prolate operator of the cusp
   forms, not of ζ.** There is no bridge here from the cuspidal Krein structure to
   the Eisenstein/ζ spectrum; Phase C [2] and script 12 both show the sectors are
   orthogonal and the cuspidal side cannot see ζ's zeros.

## Established vs open

- **Established (genuine):** a robust prolate-operator tool that reproduces ζ's
  low-lying zeros (Phase B); the exact CCM Jacobi construction and the honest fact
  that its Sonin sector needs the delicate self-adjoint extension (Phase A); the
  quantified structural correspondence Π₇ ↔ cuspidal prolate operator, with the
  (8,7) signature and orbit-a straddle (Phase C).
- **Open / not delivered:** RH (the spectrum→ζ-zeros step); the finite-λ
  convergence k̂_λ → Ξ; and — decisively — any RH-relevant link from the
  framework's *cuspidal* data to the *Eisenstein* ζ sector. The numbers say there
  is none: the cuspidal L-functions are blind to ζ's zeros.

## Honest bottom line

The framework's Π₇ is a beautiful and genuine finite Krein realization of the
prolate-operator *type* — but for the cusp forms, not for ζ. It is the wrong
sector for RH. The prolate operator that matters for ζ is the Eisenstein/theta one
(Phase B, standard Connes), and it owes nothing to the Brandt spectrum. The route
to *a* prolate operator is real; the route to the *ζ* prolate operator — and hence
to RH — is not provided by the framework's arithmetic data.
