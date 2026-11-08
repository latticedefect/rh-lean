# Two all-lifts identities for the subdimension data

Status: paper proof using the standard harmonic-theta facts already used in
this project; independently reviewed in `dimensions/MOMENT_REVIEW.md`.
The specialization to the project's two norms is new to this working ledger.
No claim of global novelty is made. No web research was used in this run.

Let O be the existing octavian E8 lattice, N its quadratic norm, and
S_n={w∈O:N(w)=n}. Write

    w c_K(w)=n+b√2+c√3+d√6,    C(w)=36bcd∈Z.

The integer C is invariant under the field's Galois group, and its sign is
the information left out by the three quarter-level norms. It is not an
invariant of the previously proposed prime null-point classes.

For every positive integer n:

    Σ_{w∈S_n} C(w) = 96 n³ σ₃(n),                         (1)
    Σ_{w∈S_n} N_K/Q(w) = (256/21)(6n⁴σ₃(n)+τ(n)).         (2)

Here σ₃(n)=Σ_{d|n}d³ and τ(n) is the coefficient of q^n in
Δ(q)=q∏_{m≥1}(1−q^m)^24. Equation (1) says the signed cubic information
survives the full shell average. Equation (2) identifies exactly the first
nonradial modular contribution to the aggregate field norm.

## Proof

The field embeddings identify the real octonion space isometrically with
C⁴ equipped with norm (1/4)Σ|σ_j(w)|². On N(w)=n, the squared complex
coordinate fractions U_j=|σ_j(w)|²/(4n) have the uniform simplex distribution
Dirichlet(1,1,1,1). Its elementary monomial integral is

    E[U₁^a U₂^b U₃^c U₄^d]=6 a!b!c!d!/(a+b+c+d+3)!.

Consequently E[N_K(w)]=(4n)^4 E[U₁U₂U₃U₄]=(32/105)n⁴.
Set B=√2 b, C₀=√3 c, D=√6 d. These are n times the three nontrivial
Walsh transforms of U. Expansion using the same integral gives
E[BC₀D]=n³/15, hence E[bcd]=n³/90 and E[C(w)]=(2/5)n³.

Every homogeneous real polynomial P of degree m has harmonic decomposition
P=Σ_j N^j H_{m−2j}. The theta series of an even unimodular rank-8 lattice
weighted by harmonic H_k has weight 4+k, and is cuspidal for k>0. The cusp
spaces of weights 6,8,10 vanish. Thus all degree-6 shell averages equal their
spherical averages. Using |S_n|=240σ₃(n) proves (1).

For the degree-8 polynomial N_K(w), only the spherical term and its harmonic
degree-8 component survive summation. The latter theta series has weight12
and is a multiple of Δ. Therefore

    Σ_{S_n} N_K(w)=(32/105)n⁴·240σ₃(n)+a τ(n).

At n=1, the previously certified 240 octavian units have field norms
1 (48 units), 1/9 (144 units), and 4/9 (48 units). Their sum is256/3.
Hence a=256/3−(32/105)·240=256/21, giving (2).

The modularity, harmonic decomposition, E8 theta identity, and the dimensions
of the modular-form spaces are standard inputs to this paper proof. They
are not new theorems proved by the present Lean bundle.

## Exact checks and relevance

`shell_moments.py` computes the field norm as the integer quartic in the
four exact real-field coordinates. It computes τ independently by expanding
the product defining Δ. All cached full shells n=1,2,3,5 satisfy both identities:

| n | Shell size | ΣN_K | ΣC | τ(n) |
|---|---:|---:|---:|---:|
| 1 | 240 | 256/3 | 96 | 1 |
| 2 | 2,160 | 10,240 | 6,912 | −24 |
| 3 | 6,720 | 168,960 | 72,576 | 252 |
| 5 | 30,240 | 5,818,880 | 1,512,000 | 4,830 |

These identities satisfy the all-lifts requirement for the new cubic
coordinate. They also connect the field-norm output (whose prime factors
can be much larger than n) to the original shell. They are positive-power
moment identities, not estimates of the oscillatory Mellin sum at height t.
No bound for the desert magnetization follows merely by replacing a
positive power with an imaginary one. The finite-height resolution result
in `clock-transport/TRANSPORT.md` is a separate construction.
