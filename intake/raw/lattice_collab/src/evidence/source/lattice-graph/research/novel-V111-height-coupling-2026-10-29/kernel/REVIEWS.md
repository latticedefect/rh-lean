# Independent review of the Mellin and finite-clock branches

Reviewer: desert_dimensions / kernel agent. These reviews are independent
of the authors' derivations. No web research was used.

## Mellin projection: passed

Reviewed `../mellin/MELLIN.md` and its original ungrouped construction.
The following analytic and normalization steps check:

- With orthonormal complex coordinates z_j=σ_j(w)/2, the norm is
  Σ|z_j|² and Q=256Π|z_j|² on the sphere. The Dirichlet(1,1,1,1)
  moment normalization is therefore correct.
- For a degree-32 polynomial in real dimension eight, the harmonic
  projection coefficient is (−1)^jΓ(35−j)/(4^j j!Γ(35)). Its adjacent
  Laplacian recurrence is exactly c_j+4(j+1)(34−j)c_(j+1)=0.
- Since Δρ^a=4a²ρ^(a−1), expansion of Δ^j yields the displayed 625
  multi-index coefficients, including the multinomial and factorial factors.
- On the sphere this is the orthogonal degree-32 projection of Q⁴.
  Consequently I(4)=||h||², rather than an arbitrary normalization choice.

The reviewer independently reconstructed the ungrouped 625-term rational
Mellin sum and checked the proposed formula at s=0,1,…,16. This is enough
to prove the entire rational identity: after multiplication by (4s+4)_16,
each term on the ungrouped side is a polynomial of degree at most 16.
The proposed denominator D12 divides that common denominator up to its
stated constant factor, so its numerator also has degree at most 16.
Seventeen distinct exact evaluation points establish equality.

The independent computation also recovered exactly

    ||h||²=27142432440701870038581248/
             70042047414833379822590006556328125,
    h(¼,¼,¼,¼)=37728029/1331306701725.

The reproducible check is `mellin_review.py`, with output
`mellin_review.json`. It imports neither the author's coefficient arrays
nor a symbolic algebra system.

On s=iu the odd terms of P8 give exactly

    Im P8(iu)=−u(4376451364u⁶+51674063480u⁴
                    +379353433276u²+40671829800).

The parenthesis is positive for real u. None of the other factors or
gamma terms introduces a nonzero imaginary-axis zero. The nonvanishing
overlap with h for every t≠0 is proved.

The asymptotic constant also checks. Stirling gives

    6·256^s Γ(s+1)^4/Γ(4s+4)
       ∼ [6(2π)^(3/2)/4^(7/2)] s^(−3/2).

At s=−it/8 this becomes 3π^(3/2)e^(3πi/4)t^(−3/2), with the stated
phase and no remaining exponential factor. Since R(s) tends to the
balanced value, the reported normalized coefficient asymptotic follows.

The scope warning is necessary and already correct: a nonzero inner
product with h does not imply [T₂,T₃]g_t≠0 at every individual height.
Other components can cancel after application of the commutator. The
formula proves a nonzero input overlap, not an everywhere nonzero output.

## Finite signed clock response: passed

Reviewed `../clock/NOTE.md` and the exact dyadic bound implementation in
`../clock/analyze_histogram.py`.

The normalization A=7290000=9·30⁴ and the sign of F′(0) are correct.
The exact nonzero prime-valuation coefficient e₅=30 suffices to prove
Σ e_l log l≠0 by unique factorization; no numerical independence test
or unproved transcendence bound is used.

Distinct support integers give distinct real frequencies. Their long
window cross terms vanish, establishing the stated mean and mean square
from the signed histogram. These conclusions do not require a random
phase model.

For the centered finite-window bound, the inequalities are correctly
oriented and normalized:

    |λ_a−λ_b|≥|a−b|/(8A),
    Σ_(a≠b)|μ_aμ_b|/|a−b|≤Σ_a μ_a² Σ_(b≠a)1/|a−b|.

The latter uses 2|uv|≤u²+v² over ordered pairs. The script's left and
right binary-search counts implement distances in [2^k,2^(k+1)) without
counting the diagonal or dropping endpoints. Their reciprocal replacements
are upper bounds. Multiplication by 8A/H and the ceiling of 2B/S yield the
claimed uniform-center finite-window result.

Finally, K(u)=Σ μ_a(u−a/A)_+³/6 has distributional fourth derivative μ.
The four vanished moments make it compactly supported with the required
endpoint derivative behavior. Four integrations by parts give the positive
sign in G(s)=s(s−1)(s−2)(s−3)∫K(u)u^(s−4)du. Its positive lower support
endpoint makes this entire in s. Opposite exact signs of K refute the
proposed universal fourth-convexity ordering as stated.

The note preserves the distinction between a broad average of a fixed
finite response and the one-height desert gate. No mathematical revision
was required by this review.
