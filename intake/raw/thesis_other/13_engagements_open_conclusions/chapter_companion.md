# Chapter 13 — Companion: the fun-zone notes

> **Historical partial notes.** The September 26 manuscript edit supersedes the
> arithmetic-cleanliness and closure verdicts below. See [the current edit record](audit_2026-09-26.md).
> The banner normalization, prolate operator and local/global distinctions were subsequently corrected.

> Working notes, not thesis content. Produced 2026-06-30. **Partial coverage so far:** §13.1
> (the whole Riemann/Monster/Blacker–Hartnoll engagement, lines 1–2560) read in full; **§13.2
> (the F₄(26) central open problem), §13.3–13.4, §13.5 (predictions), §13.6 (honest assessment),
> §13.7 (conclusions) — lines 2560–4805 — NOT yet read.** Nothing in `chapter.md` changed. This is
> a "play" chapter (no sage dir of its own; pure engagement prose), so this companion records the
> genuinely fun/computable threads more than a crust-hunt.

---

## Hygiene note: §13.1 is exemplary, no clear arithmetic crust (unlike Ch 6)

§13.1 is the most *retraction-disciplined* material in the thesis. Explicit, prominent retractions:
R2 (the Hilbert–Pólya `⊗_p B_q(p)` on V♮ — "blocked by the M3 wall"), R5 (Monster-symmetry claim),
the escape-cone (R1). Honest σ-bookkeeping: the Monster prime-richness is **4.64σ** (the Monster's
*own* property) vs the framework-match **~1.6σ** (explicitly *not* the same number, against an 85%
small-prime density). The Mersenne reading {3,7,15} is corrected to a **2-term coincidence** (the
real Chebyshev orbit is 3→7→47→2207, Lucas-at-powers-of-2; 47≠15 at the third term). I found **no
clear arithmetic errors** in §13.1 (contrast Ch 6's two). The tier marks are careful throughout.

## The genuinely fun / beautiful things (the play material)

- **§13.1.8 — the sharpest statement of *why* classical RH is irreducible.** Reading each cascade
  rung's theta as smooth(Eisenstein/ζ-spine) + rough(cuspidal/matter): **matter lives only at the
  two ends — d=4 (supersingular Brandt @167) and d=24 (Δ, all Monster primes); the middle rungs
  d=8,16 are pure photon-vacuum.** The rough sector phase-closes by Deligne wherever it appears.
  *"But the Eisenstein/ζ spine has no Ramanujan bound — its eigenvalue σ_{k-1}(p)~p^{k-1} is
  unbounded. That spine is exactly classical RH: the one line in the cascade with no rough partner
  to lend it a bound."* This is the framework's best framing of classical RH as the genuine residue.

- **§13.1.25–13.1.29 — a real THEOREM in the Blacker–Hartnoll engagement.** The continuum BTZ
  banner momentum (BH eq. 54) **collapses to a monomial at integer Δ** via the 18th-century Gamma
  reflection formula |Γ(1+iy)|²=πy/sinh(πy): |p_anti(w,Δ=2)|²=4w², and Σ_j|p(λ_j)|²=4σ₂=σ₁σ₂=**200**.
  This composes into a **theorem-chain to α⁻¹=137** (§13.1.28): BH eq.54 → 4w² → Σ=σ₁σ₂ → walk
  counts → Bass–Hashimoto N_{B₆}=144 → Hashimoto b=7 → 144−7=137. The polynomial ladder (4k²+w²)
  at the photon frequency w=3 gives {13=N₊, 25=S², 45=n_c·H} and at the Ramanujan w=√2 gives
  {6=Z_B, 18=h(E₇), 38, 66, 102=β₁}. And the punchline (§13.1.29): the isogeny prime
  **q=2 = |p_sym(√q,Δ=3)|²/|p_anti(√q,Δ=4)|²** — "one ratio, falling out of the Gamma reflection
  formula applied to a 2026 holographic calculation." This is the most exciting fun-zone result.

- **§13.1.30 — the golden pair generates the entire framework constant set.** orbit-a power sums
  (1/φ)^k+(−φ)^k = (−1)^k L_k (signed Lucas), and at k=2..8 these ARE {n_c, σ₁, b, β₀, h(E₇), m_8,
  L_8}. "One algebraic pair, seven Lucas values, the whole framework." And the proton drops out:
  σ₃=34 = 27(Eisenstein,n_c³) + (−4)(orbit-a,−σ₁) + 11(orbit-b,β₀); m_p/m_e=34·54=1836.

- **§13.1.9 — the CCM prolate Sonin signal (the RH frontier).** The archimedean measure
  |Γ(1/4+is/2)|² via Lanczos gives a Jacobi matrix with **b₁=1/√2=1/√q** (the framework amplitude).
  Adding Deligne-bounded prime terms creates a **Sonin (negative-eigenvalue) space of dim ~2 = N_−**
  at 15×15. *If* dim(Sonin)=N_−=2 holds at larger truncation, the Sonin space IS the orbit-a sector
  → Deligne controls it → positivity of the complement → **RH for this L-function**. Explicit open
  problem: verify at 30×30, 50×50.

- **§13.1.9b — CCM spectral moments are framework integers.** d_n = {1,7,139,5473,…} (OEIS A126156),
  **d₁=7=b** (Hashimoto discriminant), **d₂=139=α⁻¹+q** (the QNR escape prime, §13.1.18) — forced
  uniquely by requiring the sl(2,ℝ) metaplectic rep to exist (CCM Thm 5.2).

- **§13.1.7b — the universal ½ has six faces.** Re(s)=1/2 = Z_B/Z_A = K₂/K₃ (coordination ratio) =
  Ω_H M (extremal Kerr horizon freq) = (3,4,5)-triangle area/perimeter = spin-½ cover = lossless-
  cavity |R|=1. One geometric ratio, six physics faces.

- **§13.1.16 — the Hilbert–Pólya gap is *localized*.** Selberg trace formula at 167: identity (+),
  hyperbolic (+), elliptic (=0 exactly, because 167≡11 mod 12) — three of four pieces forced
  positive/zero; only the **parabolic ζ'/ζ** piece is sign-indefinite. RH-at-167 reduces to one
  analytic positivity statement; the framework says *why this is the cleanest arena* (3 obstructions
  removed) but doesn't close the parabolic one. Open Problem (parabolic positivity at 167).

- The muon keeps surfacing: §13.1.27 σ₂(263)=72=α_s⁻² "the strong coupling at the **muon** level."
  (Cf. the Ch 4/6 companions' muon thread — Exp 2, the −163, the Pfaffian H(263).)

## Computable threads to play with (ranked) — none run yet

1. **CCM Sonin = N_− at 30×30 / 50×50** (§13.1.9, the chapter's own open problem). Lanczos on
   |Γ(1/4+is/2)|² → Jacobi J; semilocal W=J²+N + Deligne prime terms; count negative eigenvalues.
   If it stays 2, that's a real step toward RH-for-this-L-function. **The headline experiment.**
2. **Verify + extend the BH momentum polynomial** (§13.1.25/28/29): confirm Σ|p_anti(λ_j,Δ=2)|²=200
   and the ladder, then push to Δ=6,8 — does (4k²+w²) keep landing on framework constants? Clean
   (a provable algebraic identity from a continuum formula).
3. **CCM moments d_n = A126156**: compute d₃=5473, d₄ — are more of them framework constants?
4. **orbit-a power sums = signed Lucas** (§13.1.30) — trivial to verify, fun, and confirms the
   "whole framework from one golden pair" claim on the actual matrix.
5. **Chebyshev pion** Q_b^(T8)(0)=273² (§13.1.6) and the Eisenstein Lucas orbit 3→7→47→2207.

I had flagged #1 (the Sonin signal) as the one I most want to run — it's the genuine RH frontier and
the chapter explicitly asks for it at larger truncation.

## Still to read (so this companion is incomplete)

§13.2 the **orbit-b → F₄(26) central open problem** (the framework's flagship open bridge — closed at
the eigenvalue level, full-prime Hecke equivariance open), §13.3–13.4 (Navier–Stokes/Monster,
deprioritized), §13.5 **decisive pending tests / falsifiable predictions**, §13.6 the **honest
assessment** (8 structural weaknesses: 3 resolved, 4 downgraded, 1 open — the Hubble tension), §13.7
**physical conclusions**. Those are the parts I most want to finish — the predictions and the honest
self-audit are where the framework states what it does and doesn't claim.
