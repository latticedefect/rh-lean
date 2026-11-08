# Four binary subdimensions and an exact natural ordinary-clock carrier

2026-10-29. Paper proofs and a bounded exact original-table certificate.
The input is the actual height clock, with every octavian lift retained.
No arbitrary interpolating state, web search, or height mesh is used.

`GATE_TRANSFER.md` extends the return theorem to all integer shells and
uses fixed arithmetic normalization to recover the exact gate, including
prime powers, with uniformly vanishing error throughout each fixed
polylogarithmic desert. It leaves the signed upper bound as an explicit
remaining obligation.

## 1. Natural one-step overlap selects exactly four real planes

Let n=N_oct, N=N_K, S_p={x∈O:n(x)=p}, r_p=240(p³+1), and

    R_x=L_x/√p,   B_p f=r_p^(-1/2) Σ_(x∈S_p) f∘R_x,
    Q(y)=N(y) on n(y)=1,   φ=−log Q/8,   g_t=e^(itφ).

B_p is self-adjoint because octavian conjugation permutes S_p and gives
the inverse normalized left rotations. Define the one-step natural overlap

    b_p(t)=<g_t,B_p g_t>.

The scalar product is linear in its second argument. Then

    b_p(t) → m_p/√r_p as |t|→∞,                         (1)

where m_p is the number of x∈S_p for which Q∘R_x=Q as polynomials. Indeed
every preserving term is exactly1; each other term has a nonconstant
analytic phase difference and tends to zero by the V112 phase-pushforward
argument. The uniform version is proved separately in `UNIFORM_RETURN.md`.

There is an exact classification. In the original field-coordinate basis
(1,√2,√3,√6,i,i√2,i√3,i√6), a nonzero x satisfies

    N(x⋆y)=n(x)^4 N(y) for every y

if and only if x lies in one of the four real planes

    W_0=span_R{1,i√6},    W_1=span_R{√3,i},
    W_2=span_R{√6,i√3},   W_3=span_R{√2,i√2}.           (2)

Here is a structural proof of the classification, independently checked
by the declared 24 exact linear systems. The zero set of Q on the sphere
is the union of the four codimension-two complex-coordinate great spheres.
An orthogonal map preserving Q must permute those four spheres, hence
their orthogonal two-planes. Conversely, an orthogonal permutation of the
two-planes preserves the product of their squared lengths and thus Q.

Order the complex places by signs (++),(+−),(−+),(−−). The change from
the original coordinates to their real and imaginary embedding coordinates
divided by2 is a fixed isometry. In these coordinates each L_x with x∈W_j
has one nonzero 2×2 block per block row/column, with permutations respectively

    identity,  (01)(23),  (02)(13),  (03)(12).

Each such block has B^T B=n(x)I_2. The four block supports are disjoint and
exhaust all sixteen block positions. Since the W_j are complementary, a
general x is their sum. Every nonzero component contributes a nonzero
block in every block column. Thus a block permutation is possible exactly
when just one component is nonzero. The finite table certificate checks
these support and norm identities symbolically; the argument is universal
in real x, not inferred from a sample of lifts.

## 2. The four intersections with the octavian lattice

Write x=a e_i+b e_j on each plane in the order (2). The exact inverse
octavian basis matrix gives the following membership conditions:

| Plane | Necessary and sufficient conditions | Integral parameters | Norm |
|---|---|---|---|
| W_0 | a,b∈Z | a=u,b=v | u²+6v² |
| W_1 | 2a,b−a∈Z | a=v/2,b=u+v/2 | u²+uv+v² |
| W_2 | 3a,b−a∈Z | a=(u−v)/3,b=(u+2v)/3 | u²+2v² |
| W_3 | 2a,b−a∈Z | a=(u−v)/2,b=(u+v)/2 | u²+v² |

For clarity, the conditions follow by restricting the original inverse
matrix to these two columns. On W_0 it requires 2a,−a,b integral. On W_1
the pure-a rows have gcd2 and the remaining row is b−3a. On W_2 the pure-a
rows have gcd3 and the remaining row is b−16a. On W_3 the pure-a rows have
gcd2 and the remaining row is b+15a. These are exactly the conditions in
the table. The displayed changes of variables are invertible over Z on
the respective solution lattices, so they prove completeness.

If r_F(p)=#{(u,v)∈Z²:F(u,v)=p}, then

    m_p=r_(u²+6v²)(p)+r_(u²+uv+v²)(p)
                  +r_(u²+2v²)(p)+r_(u²+v²)(p).         (3)

The planes meet only at0, which does not lie on a prime shell. This exact
binary representation formula needs no assertion about closed residue
class formulas. The bounded certificate independently matches the four
form counts to the complete cached shells:

| n | W_0 | W_1 | W_2 | W_3 | Total m_n |
|---|---:|---:|---:|---:|---:|
| 1 | 2 | 6 | 2 | 4 | 14 |
| 2 | 0 | 0 | 2 | 4 | 6 |
| 3 | 0 | 6 | 4 | 0 | 10 |
| 5 | 0 | 0 | 0 | 8 | 8 |

For primes p≡23 mod24 all four terms in (3) vanish: the respective
obstructions are modulo24, modulo3, modulo8, and modulo4. Thus the
one-step reader has zero limiting overlap in that prime sector. This
does not delete those primes from the two-step construction below.

## 3. Signed subdimension source and the radial constant

For any normalized left rotation R_x let

    ψ_x=φ∘R_x−φ.

If ν_j is probability measure on the jth coordinate great S5, the exact
distributional identity from V112 gives

    Δψ_x=−(3/2) Σ_j [(R_x)^*ν_j−ν_j],
    ∫ψ_x dμ=0.                                          (4)

The constant background cancels. Thus the actual angular phase increment
is the unique zero-mean potential of a signed displacement of the four
codimension-two sources. It vanishes exactly for the four-plane rotations
classified above. No singular source is paired directly with g_t here.

On the full cone define Φ(w)=−log N(w)/8. For n(y)=1 and x∈S_p,

    Φ(x⋆y)−Φ(y)=−(1/2)log p+ψ_x(y).                     (5)

In particular its spatial mean is exactly −(1/2)log p. The radial prime
clock is the constant mode omitted by the angular Laplacian source.
The zero-mean source potential and the prime radius constant together
retain the full natural transport; neither is silently substituted for
the other.

## 4. Two steps give an exact ordinary phase at every height

Let F_t(w)=N(w)^(-it/8), using the positive real norm away from its null
set. Define the square-root-shell-normalized full-norm return

    R_p(t)=(1/r_p) Σ_(x,z∈S_p) ∫
             F_t(z⋆(x⋆y))/F_t(y) dμ(y).                (6)

This is 1/r_p times r_p² terms, not the probability normalization1/r_p².
Both steps retain all lifts. Since z⋆(x⋆y)=p R_zR_x y and the field norm
has degree8, the exact identity is

    R_p(t)=p^(-it) A_p(t),
    A_p(t)=<g_t,B_p² g_t>=||B_p g_t||².                  (7)

Thus the ordinary prime phase appears at the original height t through
two applications of the eighth-root clock. There is no replacement of t
by an independent torus phase or by a positive power of height.

The amplitude is strictly positive for every real t. An explicit proof
and quantitative lower bound come from its constant spherical mode.
Because B_p1=√r_p and B_p preserves the mean,

    r_p |m(t)|² ≤ A_p(t) ≤ r_p,

    m(t)=∫g_t dμ
        =6·256^(-it/8) Γ(1−it/8)^4/Γ(4−it/2).           (8)

The equality is the Dirichlet(1,1,1,1) beta integral. Gamma has no zero,
and its arguments here are not poles, so m(t)≠0. More explicitly, for
t≠0,

    |m(t)|² = (9π³t³/512) sinh(πt/2)
      / [sinh(πt/8)^4 ∏_(j=1)^3(j²+t²/4)],             (9)

with continuous value1 at0 and asymptotic9π³/|t|³. This explicit bound is
valid for every p and t, although its t^(-3) decay is too weak for a
uniform constant-sized denominator in the desert.

Equations (7)–(9) prove the exact nonlinear natural scalar extraction

    R_p(t)/|R_p(t)|=p^(-it)  for every real t.             (10)

No arbitrary new state is chosen. This recovers the phase, not a bound
on a sum of those phases. Normalizing a nonlinear response is an analytic
operation whose conditioning must be controlled separately.

## 5. Positive limiting amplitude and uniform desert conditioning

Group the one-step shell elements by their global rotated polynomials
Q_x=Q∘R_x, and let n_α be the multiplicities. Spatial orthogonality of
distinct logarithmic phases gives

    A_p(t)→L_p=(1/r_p) Σ_α n_α².                         (11)

Every n_α is even because x and −x have the same polynomial. Therefore

    2≤L_p≤r_p.

The identity-polynomial class has size m_p from (3). It sharpens the lower
bound to

    L_p≥2+m_p(m_p−2)/r_p.                               (12)

These limits initially concern each fixed p. The separate elementary
proof in `UNIFORM_RETURN.md` supplies an absolute constant C with

    |A_p(t)−L_p| ≤ C (p^1279/|t|)^(1/421),   |t|≥1.     (13)

Consequently for every fixed a>0 there is a threshold T_a such that

    A_p(t)≥1  whenever |t|≥T_a and p≤(log|t|)^a.         (14)

The constants and thresholds are not numerically optimized or evaluated.
This does remove amplitude-division loss from (10) uniformly in every
fixed polylogarithmic desert, as an asymptotic theorem. It does not bound
the numerator's all-prime sum or claim that natural phase extraction
alone implies cancellation. The missing task is a signed comparison or
operator estimate for the full-norm return sum at that same height.

## Validation

`left_clock_stabilizer.py/json` independently parses the original Lean
multiplication table, solves the 24 block-permutation systems exactly,
checks the structural disjoint-block proof, and checks four complete
cached shell counts against the four binary forms. The universal analytic
arguments are paper proofs. The separate clock branch independently
reviewed the two-step identity and normalization. No new Lean proof,
global novelty claim, or large search is asserted.
