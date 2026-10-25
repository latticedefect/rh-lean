# Receipt 241: Even-block positivity test — NEGATIVE RESULT

**Date**: 2026-06-21
**Tier**: Computation-grade (negative result)

---

## The argument tested

1. Boundary vanishes on odd functions (functional equation) → bnd_oo = 0
2. W_oo < 0 with 15× margin (receipt 210, Λ-stable)
3. Schur complement: S = W_ee + |W_eo|²/|W_oo| ≥ W_ee (since W_oo < 0)
4. RH ⟺ S ≥ 0 ⟺ W_ee ≥ 0

Tested: W_ee = bnd_ee - A_ee - arch_ee on N=3 even cosine basis at λ = 3,4,5,6,8.

## Result: NEGATIVE

| λ | bnd_min | A_max | arch_max | W_ee_min | W_ee > 0? |
|---|---|---|---|---|---|
| 3 | 0.0001 | 2.60 | 3.05 | −0.251 | NO |
| 4 | 0.0001 | 4.62 | 3.37 | −0.125 | NO |
| 5 | 0.0002 | 6.11 | 3.62 | −0.344 | NO |
| 6 | 0.0002 | 7.38 | 3.82 | −0.785 | NO |
| 8 | 0.0002 | 9.13 | 4.14 | −1.529 | NO |

W_ee is negative at every tested λ. The boundary (bnd ≈ 0.0002) is negligible compared to the prime sum (A ≈ 2-9) and archimedean (arch ≈ 3-4).

## Why this fails

The "pole beats log" argument was wrong. The boundary ∫f(u)du for compactly-supported even functions is a FINITE integral — it doesn't see the pole of ζ at s=1 directly. The pole appears in the analytic continuation, not in the finite boundary integral.

On generic even compact-support test functions, the prime sum and archimedean term dominate the boundary. The full even block W_ee is NEGATIVE.

## What receipt 210's +2e-5 actually is

Receipt 210 measured the even-sector bottom at +2e-5 on a SPECIFIC mode — the CCM prolate operator's eigenvector. This is NOT a generic even function; it's the specific mode selected by the W_λ = -S² + λ²N operator structure.

The positivity is a property of the CCM OPERATOR'S even ground state, not of arbitrary even test functions. Generic even functions don't stay positive.

## What remains

The proof needs to show: the CCM operator's even-sector ground state has positive eigenvalue. This is NOT "boundary beats primes" (fails). It must come from the operator structure (prolate W_λ = -S² + λ²N) having a specific positivity property in its even sector.

The open step is unchanged: prove μ_λ(even) ≥ 0 for the CCM operator. The generic parity argument alone doesn't close it.

## Scripts

- `241_even_block_positivity_test.sage` (saved, not yet run from file — ran inline)
- Results captured from background task bx2v7xu4g
