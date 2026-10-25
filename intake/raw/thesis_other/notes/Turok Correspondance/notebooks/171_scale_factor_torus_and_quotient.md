# The scale-factor torus and its degree-two quotient

**2026-09-08 — correction found while comparing letter Section 5 with original §§4 and 4c.**

## What changes

Notebooks 02–03 correctly simplify the Legendre invariant to
$256(x-3)^3/(x-4)$, where $x=(1+m)^2/m$. They incorrectly call it the invariant
of the quartic parametrized by the full scale factor. These are generically
two-isogenous curves, not isomorphic curves.

The correct distinction is

$$
j_{\mathrm{time}}(x)=16\frac{(x+12)^3}{(x-4)^2},
\qquad
j_{\mathrm{quot}}(x)=256\frac{(x-3)^3}{x-4}.
$$

The second remains a meaningful invariant associated with the cosmological
solution, but its quotient operation must be stated. In particular, the
hexagonal quotient at $x=3$ is not the full time torus at that parameter.
The corrected Section 5 retains the CM comparison with this distinction.

## Source and construction

[Boyle–Turok, Two-Sheeted Universe, Analyticity and the Arrow of Time](https://arxiv.org/pdf/2109.06204),
equations (3), (5)–(7), gives the Friedmann quartic, the Jacobi solution and the
relation between $m$ and $x$. Page 2 states the periods of the full Jacobi
function as $4K(m)$ and $2iK(1-m)$. This period statement matters: replacing
the first by its half-period changes the torus on which the field is defined.

Set $u=\mathrm{sn}(z,m)$ and $v=du/dz$. The full curve is

$$E_{\mathrm{time}}:\quad v^2=(1-u^2)(1-mu^2).$$

The map

$$X=mu^2,\qquad Y=muv$$

satisfies

$$Y^2=X(X-1)(X-m).$$

It has generic degree two and identifies $(u,v)$ with $(-u,-v)$.
For nonsingular parameters $m\ne0,1$, this is a fixed-point-free involution
on the smooth curve and corresponds to translation by a nonzero two-torsion
point after a choice of origin. In the Jacobi parametrization it is the
half-period translation $z\mapsto z+2K$.

This quotient retains $u^2$, hence $a^2$, but not $u$ itself. It is not the
reflection $z\mapsto-z$, which sends $(u,v)$ to $(-u,v)$ and fixes the bang
point $u=0,v=1$. Nor does this mathematical distinction alone select the
physically appropriate quotient for the tetrad or other fields.

For an independent computation of the full invariant, the quartic is
birational to the Weierstrass curve

$$
\mathcal Y^2=\mathcal X^3+2(1+m)\mathcal X^2+(1-m)^2\mathcal X,
\quad
\mathcal X=\frac{2(v+1)}{u^2}-(1+m),\quad
\mathcal Y=\frac{2\mathcal X}{u}.
$$

The script checks this identity after clearing denominators. It computes
both Weierstrass invariants directly, verifies a degree-two isogeny from
the Legendre model to a curve with the full invariant, and independently
checks the binary-quartic invariant and the classical modular polynomial
$\Phi_2(j_{\mathrm{time}},j_{\mathrm{quot}})=0$.

These are exact algebraic tests, not numerical comparisons of period ratios.

## Consequences for the corner and cell claims

| $x$ | Full time-torus $j$ | Quotient $j$ | Full reduction mod 167 | Quotient reduction mod 167 |
|--:|--:|--:|--:|--:|
| $0$ | $1728$ | $1728$ | $58$ | $58$ |
| $3$ | $54000$ | $0$ | $59$ | $0$ |
| $63/16$ | $16581375$ | $-3375$ | $112$ | $132$ |
| $8$ | $8000$ | $8000$ | $151$ | $151$ |
| $36$ | $1728$ | $287496$ | $58$ | $89$ |
| $5$ | $78608$ | $2048$ | $118$ | $44$ |

The CM labels $54000\leftrightarrow-12$ and
$16581375\leftrightarrow-28$ are already in notebook 03's CM table.
The first five rows are supersingular at 167 on both sides; the last is
ordinary on both sides. The script checks these reductions independently.
Preserving supersingularity under a prime-to-167 isogeny does not preserve
the individual vertex or its flow outcome.

The flat square time torus survives. So does the separate calculation that
an isotropic spatial shape is the hexagonal corner in Hartnoll's variables.
These give two different moduli for the flat universe; they do not identify
space and time moduli for the whole family.

For the physical domain $\lambda r>0$, $x\geq0$, $x\ne4$,

$$j_{\mathrm{time}}(x)-1728=\frac{16x(x-36)^2}{(x-4)^2}\geq0.$$

Thus the full physical time-torus family lies on the $j\geq1728$ part of
the real modular locus, not on all three wall segments traced by the
quotient in notebook 83. Its only zero of $j$ occurs at the unphysical
parameter $x=-12$. It has $j=1728$ at both $x=0$ and $x=36$, so the flat
case is not the only square time torus in the family. A modular invariant
also forgets the sign of spatial curvature and cannot label the entire
physical solution by itself.

## Scope of the correction

- The rational identity computed in 02–03 stands **for the quotient**.
- The full-time-torus interpretation in original §§4 and 4c, notebook 80,
  notebook 83's wall itinerary, and notebook 86's $x$-to-cell assignment
  requires the distinction above.
- Canonical Chapter 4's “Three programmes on one modular curve” discussion
  and item (x) inherit that interpretation. An introductory correction
  now scopes those older passages without silently rewriting their receipts.
- The Brandt matrix, its CM vertex labels, the recorded flow outcomes and
  notebook 170's Gaussian boundary calculation are not changed by this correction.
- This calculation does not establish an equivalence of cosmological and
  BKL state spaces or their boundary actions.

## Reproducibility

The accompanying Sage script prints JSON; the saved output is
[_out/171_scale_factor_torus_and_quotient.json](_out/171_scale_factor_torus_and_quotient.json).
**29 named exact checks pass.** The sign inequality above follows from the
checked factorization and the stated real domain; it is not an independent
numerical test or a Lean proof.

Run from the project root with Sage's Python mode:

~~~sh
DOT_SAGE="$(mktemp -d /private/tmp/torus171.XXXXXX)" \
  /opt/homebrew/Caskroom/miniconda/base/bin/sage -python \
  'thesis_final/notes/Turok Correspondance/notebooks/171_scale_factor_torus_and_quotient.sage'
~~~
