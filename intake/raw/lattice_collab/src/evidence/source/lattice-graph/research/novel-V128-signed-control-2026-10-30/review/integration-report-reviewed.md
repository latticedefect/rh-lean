# V128: decisions, retained branches and the complete signed output

2026-10-30. **Lean candidate undergoing independent review.** This release
studies a precise history-dependent mechanism. It supplies no original-weight
signed upper bound, modified-source calibration or RH proof.

## The objects and the decision

Let x and z range over the complete physical octavian shells of positive norms
m and n. The first factor x acts first. Write R_x for its normalized sphere
rotation, I for the physical unit-i rotation, and g_t for the existing actual
sphere clock at real height t. For every actual sphere input y, retain both
responses:

    O(x,z) = g_t(R_z R_x y),
    J(x,z) = g_t(R_z I R_x y),
    delta(x,z) = J(x,z) - O(x,z),
    tau(x,z) = (x star z)_0.

Tau is the octavian scalar coordinate; it is not a field embedding, energy
or a new root degree. Retaining the ordered pair (O,J) stores two possible
readouts of the same retained history. It does not assume quantum superposition
or give one scalar observable two simultaneous values.

Define a decision rule A_theta on each history: use J when tau<0, use O when
tau>0, and use (1-theta)O+theta J when tau=0. Theta may be any complex scalar
for the algebraic identity. Real theta in [0,1] describes a convex readout.
No choice is required to define or retain the joint state h -> (O_h,J_h).
Theta is an optional scalar projection, not a necessary collapse. A higher-level
operation could inspect joint information such as O_h times conjugate(J_h).
That operation and its relation to G would require their own proof. Keeping two
aggregate totals is weaker: complete-shell compensation already makes those
totals equal, while history-indexed joint information can still differ.

## Why the complete output changes

The actual shell involution x -> -x flips tau. Both O and J remain unchanged:
each transformed endpoint changes sign and the actual field norm is even.
Therefore the summed delta over tau<0 equals that over tau>0. V124's already
verified complete-shell unit-i compensation gives sum(delta)=0. Consequently,
writing Z=sum_(tau=0) delta, the exact boundary law is

    sum A_theta - sum O = (theta - 1/2) Z.

At theta=0 the change is -Z/2; at theta=1 it is +Z/2; at theta=1/2 it is zero.
This identifies the entire effect of the specified decision. It does not
estimate Z or say that every other continuation obeys this same law.

The formalization targets every positive m,n, every real t and every y in
the actual ClockSphere, with no enumeration premise. Probability normalization,
the literal forward-minus-reverse source and finite external shell-pair weights
are retained. Arbitrary path-dependent reweighting would need its own invariance
proof. The general Z includes inserted minus original; removing the original
zero-trace source requires a separate supplier.

## What the discovery calculations establish

The [history screen](history/REPORT.md) computed a nonzero complete zero-trace
response to Q squared at one actual input. It then reused all 576 saved
necessary-compatible coprime-six paths. After exact projective matrix grouping,
every insertion selector depending only on tau cancels on that saved support.
The independent rational [integration replay](integration_support_check.json)
confirms the trace-by-trace cancellation using the reviewed Prime multiplication
table. These are exact external results; cached shell completeness and universal
calibration have not been turned into Lean premises.

The [nearby-height screen](reader/REPORT.md) rejected a centered reader: its
preserving-return coefficient is zero, so a small remainder cannot recover G.
Its analytic asymptotic argument remains paper-level. Its finite rational phase
certificates do not prove an asymptotic or an RH bound.

## Remaining task

The decision identity explains a mechanism universally once its Lean release
is validated. The source experiment supplies no useful signed estimate yet.
A next candidate for this insertion must use information beyond scalar trace,
survive the complete compatible-path sum, and preserve a nonzero, exactly
identified coefficient of the original arithmetic readout. Test that calibration
before an expensive height scan or a new formalization campaign. An independently
bounded residual is then required, with every original prime power, weight,
taper, cutoff and actual height retained.

The uniform H-G transfer, independent signed inequality and exact moving-height
G-bound-to-RH implication remain separate open obligations. V127 P/T remains an
available fixed-source proof task; the user's priority is universal signed control.
