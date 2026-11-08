# Independent review of WORD_STATE

2026-10-29. Reviewed `../returns/WORD_STATE.md` independently.

The convention U_R f=f∘R^-1 is a genuine representation, and inverse
closure of a complete shell identifies its sum with the original B_n.
The limiting indicator1_H is the base-vector state on left cosets Γ/H;
it is tracial exactly when H is normal. The concrete conjugation witness
therefore has the claimed nontracial interpretation. This uses the
paper phase-decay theorem in addition to its separate Lean arithmetic.

With s_n=r_nL_n, D_n has coefficients1/s_n on its ordered two-step
paths. Its base-coset coefficient is1, all other coefficients are
nonnegative, and self-adjointness gives the stated Gram identity and
signed-square identity. Their norm is an upper-bound obligation, not a
cancellation result. The l1 count r_n/L_n−1 is consistent.

The word denominator12^(8k)N⁴ and single-reference gradient numerator
have the claimed denominator without an extra square. The sublevel/IBP
rate squares this denominator, giving12^(16k)N⁸. For m return factors,
k=2m and N=∏n_j², so this becomes12^(32m)∏n_j16. Multiplying the
coefficient mass bound150^m∏n_j³ gives exponent16+3·421=1279 and
C0=150^42112^32. The increasing-depth window is therefore correctly
normalized. All these analytic estimates remain paper proofs, not
consequences claimed to be kernel checked by the finite witness.

No correction needed. Use Γ_all,H_all if compared with the earlier
finite unit-rotation group and its smaller stabilizer.

Addendum: the all-height two-block specialization also checks. For
v=(2√2−i)/3, α²=8/9,β²=1/9 and c=−7/9. The two-block identity gives
ω_t(AB)=J_t(c)², while BA=h has expectation1. Monodromy excludes
absolute overlap1 for t≠0 because this rotation is not in the Q
stabilizer; the square form makes the overlap nonnegative. Thus the
ordering gap is in(0,1] at every nonzero height. Its quadratic coefficient
is half the phase-increment variance, namely
log(9/8)log9/16. This is a scalar ordering effect, not a signed gate bound.
