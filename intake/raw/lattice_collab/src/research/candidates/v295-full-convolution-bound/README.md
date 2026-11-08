# V295 full-convolution bound

The author build, complete declaration audit, and independent intended-object
review have passed. Root has accepted the unconditional combined scope stated
below; release integration and Git publication are separate steps. See the
[independent review](review/REVIEW.md), [source preparation](SOURCE_PREPARATION.json),
and [author build plan](AUTHOR_BUILD_PLAN.json). [REPRODUCE.md](REPRODUCE.md)
gives a portable fresh proof rebuild, including the corrected independent audit,
and explains the separate machine-provenance boundary.

## Exact scope

The three endpoint theorems in [FullConvolutionBound.lean](FullConvolutionBound.lean),
namespace `DesertTargetAudit.V295`, have only the hypotheses
`x w : ℝ`, `256 ≤ x`, and `w = 2 ∨ w = 4`:

```text
fullWeighted_abs_le:
  |fullWeighted x w| ≤ 630 (1 + log(4x))²

combined_reader_abs_le:
  |Δ[x,w](Λ) + Σ(2 ≤ q ≤ Q(x,w)) Λ(q) lowerColumn(x,w,q)|
    ≤ 630 (1 + log(4x))²

compensated_combined_reader_abs_le:
  |Δ[x,w](Λ − 1) + Σ(2 ≤ q ≤ Q(x,w)) Λ(q) lowerColumn(x,w,q)|
    ≤ 630 (1 + log(4x))²
```

Here `log` is the natural logarithm and `Λ` is Mathlib's real von Mangoldt
function. No coefficient-mass or signed-prefix bound is assumed at these
endpoints: the development proves those bounds for the actual arithmetic objects.
The combined estimate does not separately bound either summand. `TwoWidthBound`,
the signed every-height obligation S, and moving-height I/RH remain open.
V200's existing uniform transfer and the actual-height connection remain
proved. This candidate adds no transfer or RH conclusion.

## Intended objects and finite identities

Write `*` for Dirichlet convolution, `δ` for its identity, and `1_arith(n)=1`
for positive integers (Lean `zetaAF`, zero at zero). Pointwise multiplication
and scalar multiplication are distinct from `*`. The actual coefficients are

```text
r(n) = 1/n²,  u(n) = μ(n)/n²,  P = u * 1_arith,
a = 1/Re(ζ(3)),  K = 1/(1−a),  λ = K−1,
F = K P − λ 1_arith.
```

The terminating proper-divisor recursion defines the unique inverse `c` of
this `F`, with `c(1)=1` and `c*F=F*c=δ`. The cutoff is literal:
`c_E(n)=c(n)` for `n≤E` and zero otherwise, `F_E=c_E*F`,
`G_E=c_E*1_arith`, and `C_E=Σ(1≤d≤E)|c(d)|`. Thus `F_E(n)=δ(n)`
through the cutoff, rather than through an assumed inverse identity.

The renewal chain uses `R=r−δ`, `h=μ*r`, and `H=P*c`:
`F=P*(δ−λR)`, `(δ−λR)*H=δ`, `H=δ+λ(R*H)`, `H(n)≥0`, and `c=h*H`.
Its finite prefix estimate supplies, for every natural cutoff E,
`C_E ≤ E(1+Nat.log2(E))`, where `Nat.log2` is the integer base-two logarithm.
The signed-prefix chain supplies `|Σ(1≤n≤floor(T)) F(n)|≤5` for every real
`T≥0`, and consequently the corresponding `F_E` prefix bound `5 C_E`.
These unconditional suppliers and the endpoints have passed the same complete
audit and independent intended-object review.

The reader is exactly V282's ceiling block
`B[x,w]={n∈ℕ : ceil(x)≤n<ceil(wx)}` and original kernel

```text
k[x,w](n) = (Σ(a∈B[x,w]) a^(−1/2) − sqrt(n) Σ(a∈B[x,w]) 1/a) / n,
Δ[x,w](g) = Σ(n∈B[x,w]) k[x,w](n) g(n).
```

All floors and ceilings here are the natural floor/ceiling used by the Lean
definitions. Put `E(x)=floor(sqrt(x))` and
`Q(x,w)=ceil(wx/(E(x)+1))−1`. Then

```text
lowerColumn(x,w,q) =
  Σ(E(x)<m<ceil(wx), qm∈B[x,w]) k[x,w](qm) F_E(x)(m),
fullWeighted(x,w) = Δ[x,w](Λ * F_E(x)).
```

The exact finite CONV identity, for every natural cutoff E, is

```text
Λ * F_E = D(F_E) − D(c_E)*F + (F_E + λ G_E)*Lr,
D(g)(n) = log(n) g(n),   Lr(n) = Λ(n)/n².
```

The exact DESCENT identity, for real `x≥256` and every real width w, is

```text
Δ[x,w](Λ) + Σ(2≤q≤Q(x,w)) Λ(q) lowerColumn(x,w,q)
  = fullWeighted(x,w).
```

The lower sum retains every prime power supported by Λ. Its finite bounds
discard no term; for the endpoint widths, `Q(x,w)<4sqrt(x)<x`. The compensated
corollary uses the exact zero kernel sum, so `Δ[x,w](Λ−1)=Δ[x,w](Λ)`.
CONV, the actual inverse and prefix bounds, and the finite kernel estimates
form the chain to the full630 bound; DESCENT then supplies the two combined
reader corollaries.

## Evidence boundary

The final-path preparation contains fifteen mathematical modules, seven exact
upstream sources, and `FullConvolutionAudit.lean`. The completed compiled audit
inventories all 329 owned constants, including private and generated declarations,
with exactly 329 transitive axiom records. The 1145 directly used external
constants cover 201 defining modules. Only `propext`, `Classical.choice`, and
`Quot.sound` occur.

The independent `ExpectedSurface` checks 45 explicit statements about the actual
objects, suppliers, and endpoint hypotheses. All 45 harness constants have
unique permitted axiom records; the candidate/harness identity union covers
211 modules. Independent review produced 25 successful final targets: the
23 original modules and two reviewer-owned harness modules. All 23 original
object and log hashes match the author run. One initial audit-harness parse
failure and the single corrected attempt are retained; the correction reused
24 successful builds with zero unchanged-module rebuilds. The exact correction
and reproduction paths are documented in [REPRODUCE.md](REPRODUCE.md).

Frozen mathematical sources, scripts, and logs remain immutable. Native author
plans retain historical absolute paths, source/object pins, and the accepted
compiled dependency-cache trust boundary. Portable reproduction relocates the
pinned project sources and builds fresh project objects; it does not assert
cross-platform object-byte identity or a fresh Mathlib source build. The review
and root acceptance close only the stated full/combined/compensated bound;
the separate-reader, S, I, and RH obligations remain open.
