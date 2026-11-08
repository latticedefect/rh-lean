# V112: a growing angular band carries a nearorthogonal orbit of all primes

2026-10-29. **Proved on paper**, with exact checks of the kernel identities
and constants. No web, mesh, shell search, or chosen prime representatives.
This constructs an all-lift carrier inside angular degrees32..K and computes
its exact readout cost. It does not yet bound the desert magnetization.

`INVARIANT_ADDENDUM.md` identifies the entire construction with the
G-invariant sector. Its intrinsic evaluation norm improves the fixed
reader-cost constant by approximately √120, while retaining the
square-root growth in the number of primes. The full-band norm used below
is unchanged.

## 1. The construction and its quantitative conclusion

For p prime let S_p be the full octavian norm-p shell, r_p=240(p³+1), and
u_x=x/sqrt(p). On the sphere use the square-root-normalized shell operator

    B_p f(y)=r_p^(-1/2) sum_(x in S_p) f(u_x star y).                  (1)

Each normalized left multiplication is an orthogonal map. These B_p
preserve every angular degree and are self-adjoint: octonion conjugation
permutes S_p and gives the inverse orthogonal map. On H_k, this definition
is p^(-k/2)A_p/sqrt(r_p). It agrees with V111's B_p on H32, but the
homogeneous scaling varies with k on a growing band.

Let X>=2 and K be an even integer with K>=144X³. Work in

    W_K = direct sum of H_k for even k, 32<=k<=K,
    d=dim W_K=binomial(K+7,7)-binomial(37,7).

There is a canonical unit reproducing-kernel state e centered at1 for which

    (9/5) sum_(p<=X)|c_p|²
      <= ||sum_(p<=X) c_p B_p e||²
      <= (11/5) sum_(p<=X)|c_p|²                                  (2)

for **every complex coefficient vector**, including c_p=w_p p^(-it).
This is genuine square-root cancellation in the norm of an all-prime,
all-lift vector sum, uniformly in its phases. Its proof is separation of
arithmetic shell directions and localization of the spherical kernel;
nonassociativity is not needed for this particular frame estimate.

Moreover, every desired response vector a=(a_p) is realized exactly by
one vector g_a in W_K and the one canonical evaluation reader:

    (B_p g_a)(1)=a_p  for every p<=X.                                (3)

Thus the prime operators become linearly independent on this growing band.
The fixed-degree32 three-coordinate/common-reader obstruction is overcome.
The price of (3), not hidden in the degree, is

    (5/11) sum|a_p|²
      <= ||evaluation_at1||² ||g_a||²
      <= (5/9) sum|a_p|²,                                           (4)

where g_a is the exact minimal-norm solution. Reading every plain clock
uses a_p=1 and costs order sqrt(pi(X)/2). This lower bound concerns the
canonical evaluation-at1 readout scheme, even allowing arbitrary vectors
g in W_K; it is not a theorem about all possible readers and states.

## 2. Arithmetic separation without choosing lifts

The octavian norm lattice is integral: for x,y in O,

    2<x,y> = N_oct(x+y)-N_oct(x)-N_oct(y) in Z.

For x in S_p,y in S_q write 2<x,y>=m. If their real directions are not
collinear, strict Cauchy–Schwarz and integrality give

    1-cos²(theta)=1-m²/(4pq)>=1/(4pq)>=1/(4X²).                      (5)

For distinct primes, collinearity is impossible: a nonzero rational
coordinate of x and y would make sqrt(p/q) rational. Within one shell the
only collinear pair is x and -x. We therefore index the **canonical
projective classes** xi={x,-x}, not a selected lift. Even kernels and even
functions are independent of the representative. Both members retain their
original multiplicity2 in (1).

The number M of projective points over all primes p<=X satisfies

    M=(1/2) sum r_p
      <=120 sum_(n<=X)(n³+1)
      <=(165/2)X⁴.                                                   (6)

The last bound follows from sum_(n<=L)n³=L²(L+1)²/4 and X>=2. Thus the
prime directions are numerous but separated by an inverse polynomial in X.

## 3. An explicit even spherical kernel and its decay

The reproducing kernel for all even angular degrees at most even K on S7,
with spherical probability measure, is

    E_K(u,v)=C_K^(4)(<u,v>),
    d_K=E_K(u,u)=binomial(K+7,7).                                    (7)

Indeed the addition kernels for H_k are
[(k+3)/3] C_k^(3), and their even sum telescopes to C_K^(4).
The required high-band kernel is

    R_K=E_K-E_30,
    R_K(u,u)=d_K-d_30=d,  d_30=10295472.                             (8)

A direct elementary bound suffices; no asymptotic angular estimate is used.
The normalized Gegenbauer integral is

    C_K^(4)(cos theta)/C_K^(4)(1)
      =(35/32) integral_[-1,1]
        (cos theta+i sin theta z)^K (1-z²)³ dz.

It follows either from its beta moments and polynomial expansion or the
Gegenbauer generating identity. Set a=K sin²(theta)/2. The absolute value
of the Kth power is at most exp(-a(1-z²)). Since
(1-z²)³<=8(1-|z|)³ and 1-z²>=1-|z|,

    |C_K^(4)(cos theta)|/C_K^(4)(1)
      <=(35/32)*16 integral_[0,1] v³ exp(-av)dv
      <=105/a⁴
      =1680/(K⁴ sin⁸(theta)).                                      (9)

At the separated arithmetic directions (5), this is at most

    epsilon=430080 X⁸/K⁴.                                          (10)

This conservative bound is enough because in any fixed desert range
X<=log(t)^A, the required degree144X³ is eventually much smaller than t.
It is compatible with V111's finding that a fixed fraction of the actual
height clock needs degree proportional to t. This statement concerns
compatible resolution budgets, not an equality of the coherent state and
the actual clock.

## 4. Uniformly conditioned arithmetic frame in degrees32..K

For a projective point xi define the unit kernel state

    k_xi=R_K(.,u_xi)/sqrt(d).

Its value is independent of the sign chosen for u_xi. Let G be their Gram
matrix. It has diagonal1. For off-diagonal entries, (9) and the
reproducing-kernel Cauchy–Schwarz bound |E_30(u,v)|<=d_30 give

    |G_xi,zeta| <=(epsilon+eta)/(1-eta), eta=d_30/d_K.

Using (6), K>=144X³ and d_K>=K⁷/5040 gives

    ||G-I|| <= ((M-1)epsilon+(M-1)eta)/(1-eta) <= rho <1/10.          (11)

All constants are exact. The uncorrected even-band row bound is

    (M-1)epsilon <=1925/23328 <1/12.

For X>=2 the low-band correction obeys

    eta<=7507115/389550372651270144,
    M eta<=412891325/16231265527136256.

The resulting rational row bound is

    rho<=32145263139574200/389550372643763029 <1/10.

The max absolute row sum bounds the spectral norm because G-I is real
symmetric. In particular G is positive definite, so these unit states form
an invertible finite interpolation frame. Since K and30 are even and
cos²(theta)=m²/(4pq) is rational, **every entry of G is rational**. The
frame does not require choosing irrational angular phases numerically.

## 5. Shell packets: nearorthogonality and exact response extraction

Let m_p=r_p/2 be the number of projective points in S_p. Define

    h_p=(1/sqrt(m_p)) sum_(xi in S_p/{+1,-1}) k_xi.

If J has entries1/sqrt(m_p) on the pth shell and0 elsewhere, its columns
are orthonormal. Thus the packet Gram matrix H=J*GJ satisfies

    (1-rho)I <= H <= (1+rho)I.                                     (12)

Let e=R_K(.,1)/sqrt(d). Reproduction and self-adjointness show exactly

    B_p e=sqrt(2) h_p.                                              (13)

The sqrt2 is important: antipodal lifts were retained with multiplicity2,
not discarded. Equations (12)–(13) prove (2), including arbitrary phase
coefficients, without choosing a norm-p representative or sampling lifts.

For arbitrary a define

    g_a=(1/sqrt(2d)) sum_q (H^(-1)a)_q h_q.                          (14)

Then

    (B_p g_a)(1)=sqrt(2d)<g_a,h_p>=a_p,
    ||g_a||²=a*H^(-1)a/(2d).                                       (15)

This is the minimal-norm solution: the constraints depend only on the
projection onto span{h_p}; the orthogonal complement increases the norm
without changing a response. Evaluation at1 on W_K has norm sqrt(d), so
(12) and (15) imply (4). Larger angular degree shrinks ||g_a|| and increases
the point-reader norm by matching factors; their product does not shrink.

As an alternative, exact cardinal interpolation can prescribe the same
value a_p/sqrt(r_p) at every projective point of S_p, using G^(-1).
This preserves all lifts individually. Formula(14) is more economical: it
solves only the requested shell averages and proves the optimal cost for
those constraints.

If sum c_p B_p were the zero operator on W_K, applying evaluation at1 to
g_a for every a would give sum c_p a_p=0 for every a. Hence every c_p=0.
This proves the asserted growing-band linear independence.

## 6. What the coherent cancellation gives, and what its reader costs

Set c_p=w_p p^(-it) in (2). The vector orbit has norm comparable to
sqrt(sum w_p²) at every real height. That is a concrete positive construction
of the desired cancellation size **before scalar readout**.

For the ordinary prime sum, set a_p=1 in (15). Then

    (sum_p w_p p^(-it) B_p g_1)(1)=sum_p w_p p^(-it).

The exact readout cost is order sqrt(pi(X)). Thus the vector estimate does
not automatically imply a scalar estimate of order sqrt(sum w_p²).
A Cauchy–Schwarz reader pays for the number of prime directions it must
combine coherently.

More generally, factor w_p=a_p c_p. Even if a suitable operator estimate
of the form ||sum c_p p^(-it)B_p||<=C||c||₂ were available on this entire
growing band, the canonical readout cost in (4) would multiply it by
order||a||₂. Optimizing such a factorization cannot beat

    ||a||₂ ||c||₂ >= sum_p |a_p c_p|=sum_p |w_p|.

This exact normalization check kills an automatic gate proof from cardinal
interpolation plus separate operator-norm estimates. V111's bound219
applies only to H32 and is not assumed for this growing band.

The construction also does not force the actual field clock to furnish the
interpolating vector. Arbitrary unit-modulus phases may be prescribed at
these separated arithmetic points with the same interpolation norm bounds.
In particular one can cancel the sampled field-clock phases by inserting
their inverses into cardinal data. That is a choice of a new state and works
for arbitrary phases; it provides no distinction based on the size of t.
Multiplying a function by the inverse field clock preserves its L² norm but
need not preserve its angular band. Neither operation is silently used to
identify g_a with the natural height observable.

The surviving tool is therefore an explicit, rational, uniformly conditioned
all-lift frame, a nearorthogonal prime orbit at angular resolution polynomial
in X, and the exact minimum cost of its canonical scalar reader. A useful
next construction must exploit a natural height-dependent reader or a
signed arithmetic comparison that avoids this coherent extraction cost.
The positive vector cancellation and the scalar cost are both established;
no claim about that missing comparison is made.

## Validation and scope

`frame_constants.py/json` verifies the even-kernel identity at a bounded
list of small degrees and all rational constants used above. The general
kernel identity, integral bound, arithmetic separation and frame arguments
are paper proofs, not inferred from those finite checks. The proof uses the
established octavian lattice, its exact E8 shell counts, and standard
spherical addition/reproducing-kernel formulas. No new Lean formalization
or global novelty claim is made in this branch.
