# V146 — negative-epsilon admission law

This bundle classifies the four remaining negative-epsilon scalar-adjoint
components on every rational nonzero balanced outer

    b=(s,u,0,0,t,w,0,0),   s²+t²=2U,   U=u²+w².

Completed status requires the pinned fresh build, complete transitive axiom
audit and independent review recorded in `VALIDATION.json` and canonical
`rh-coordination/STATE.json`. Calculations supplied discovery, not proof premises.

## Exact law

Let τ have signs `(−1,δ,κ)` in the original field basis; true labels `+` in
the Lean Bool parameters. Write `v=u e1+w e5` and use the separate field product

    α=a·τ(v),            a=α·fieldConj(τ(v))/(2U).

The coordinate change is invertible whenever U≠0, and its **full** field product
satisfies

    α·fieldConj(α)=2U (a·fieldConj(a)).

No individual coordinate is divided out. For the actual normalized operator
`B=−M_a τ outer(b)/normSq(b)`, scalar-adjointness is equivalent to the complete
division-free coordinate equations in `negativeConstraints`. All s/t boundaries
and u/w zero coordinates remain in the domain. The complete kernel and full
unit equations are in [the source-derived discovery](discovery/DISCOVERY.md);
its separate rational descent and B5 one-axis interpretation remain paper.

A rational a with full FieldUnit(a) and scalar-adjoint B exists **if and only if**:

| Galois signs | Exact admission condition |
| --- | --- |
| `(−,+,+)` | s=0 |
| `(−,−,+)` | t=0 |
| `(−,+,−)` or `(−,−,−)` | s=0, or t=0, or `2U=z²+3x²`, or `2U=z²+6y²`, with rational labels |

The two interior conics retain all zero endpoints. They are equivalently
`U=6Y²+2Z²` or `U=3X²+2Z²`, by rational rescaling. This is a universal
existence criterion, not an empirical pattern or a claim that every U is admitted.
The Lean bundle proves complete multiplier support and full unit equations for
all twelve nonzero s/t strata; it does not infer these from generic ranks.

The symmetric scalar is retained explicitly. If the constraints hold, then

    <Bv,z> + <v,Bz>
      = [(-4t α0 − 4s κ α4)/normSq(b)] <v,z>.

For κ=− this need not vanish. This scalar-adjoint contribution is distinct
from ordered history signs and from a signed arithmetic sum.

## Proof and scope

- `NegativeCore`: literal sign maps, actual operator, alpha coordinates and constraints.
- `NegativeUnit`: invertibility, full product scaling and all kernel-family products.
- `NegativeKernel`: universal scalar-adjoint iff and the exact scalar.
- `NegativeBridge`: the balanced original-table and normalized operator bridges.
- `NegativeAdmission`: complete strata and the universal admission criterion.

The formal statements use the original star/field tables and physical norm.
General field results explicitly retain U≠0; the rational intended domain uses
nonzero balanced b. Coordinate t is not analytic height. Physical normSq and
the degree-eight field norm are distinct.

The independent review must inspect the complete public/private/generated
kernel inventory, named suppliers, preserved source/object hashes, a fresh
pinned default-limit build and identical output objects. Prior releases and
`branch/` are immutable. Evidence is linked from
[author validation](formalization/AUTHOR_VALIDATION.json),
[independent review](review/REVIEW.md), and [release validation](VALIDATION.json).

This closes the missing negative-epsilon **scalar-kernel/full-unit admission**
classification on the balanced full4 family. It does not prove that each admitted
operator has actual ordered factors, a complete original-lattice return law,
the full-profile-to-semilinear converse, or original-weight coverage.
The B5 rational four-conic union and u/w-axis mod3 exclusion in the discovery
report are separately labeled paper consequences; their algebraic suppliers
and the universal admission criterion do not silently promote those corollaries.

Three RH duties remain open: uniform actual H−G transfer, an independent signed
inequality with original arithmetic weights at every required height/cutoff,
and the exact moving-height implication to Mathlib RH. This classification
supplies structural input; it supplies no such estimate by itself.
