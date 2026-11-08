# The exact RH interface and the unresolved desert bridge

2026-10-29. Local-source audit; no web survey. This note does not assert
that the polylogarithmic gate implies RH, or that it cannot imply RH for
the actual von Mangoldt coefficients. It identifies the theorem that is
already formalized and the missing logical connection.

## The intended desert assertion

Write the literal V115 scalar gate as

    G(X,t) = sum_(2≤n≤floor X) Λ(n)n^(-1/2)
                         (1-log n/log X) cos(t log n).

The report `discovery-msm-2026-10-24/vision-V5/REPORT.md`, §4, states:
for every positive δ there is a constant C_δ such that

    G(X,t) ≤ (1/2)log(t/(2π)) + C_δ,
    t sufficiently large, 2≤X≤(log t)^(1/δ).             (G)

Equivalently, the cutoff exponent A=1/δ ranges over every positive real.
The interesting part is A>2. Constants may depend on A, but not on t or X.
The exact theorem needs an explicit lower height and the domain X≥2;
otherwise log X in the taper is not the intended analytic expression.
V115 `ActualGate.lean:28` defines exactly the finite Mangoldt gate above,
including all prime powers. It does not yet define or prove (G).

The V5 report marks its G⇔RH statement `[DERIV]`; its provenance also
calls the underlying subagent report unrefereed. This is not a Lean
theorem. Its separate one-fixed-height Landau sketch concerns an
all-cutoff lower bound for a Cesàro clock, a different quantifier pattern.

## What the local Lean declarations actually prove

`Generations/Gate.lean:36` defines `magnet`: the **prime-only, untapered**
sum. Its `magnet_le_iff_sineMass_ge` (`:52`) is an exact equivalence to
a weighted sine floor. `qal_trivial_range` (`:154`) proves a bound when
the full-alignment Chebyshev estimate already fits the budget. There is
no declaration there converting (G) into RH.

`Generations/MellinRH.lean:329` proves
`Generations.riemannHypothesis_of_twisted_bound`. Its hypothesis is:

    fix one real t;
    for EVERY ε>0, as x→∞,
    sum_(1≤n≤floor x) (Λ(n)-1)
        [n^(-(1/2+it)) + n^(-(1/2-it))] = O(x^ε).       (M)

The sum is untapered, compensated by Λ−1, and bounded in complex norm
(equivalently absolute value of its real sum). The implied constant and
threshold may depend on ε and the fixed t. It is a two-sided bound.
The conclusion is Mathlib's actual `RiemannHypothesis`, not an abstract
zero-set surrogate. The proof continues the compensated Mellin series,
extends an analytic differential equation for the product of two shifted
regularized zeta functions, and excludes an off-line zero by that ODE.
No zero-isolation estimate for a growing observation height is an input.

The same file's `false_of_twisted_bound_vonMangoldt` (`:402`) proves that
the analogous **uncompensated** fixed-height bound is false for t≠0 and
0<ε<1/2. Thus the compensation in (M) cannot simply be omitted.
`Generations/Compensated.lean:567` supplies a genuine upstream theorem
`CompTarget → RiemannHypothesis`, but its assumption is a bound for the
compensated analytic ratio in shrinking neighborhoods at fixed height,
with cutoff tending to infinity. It does not supply a G-to-(M) bridge.

`Generations/CrystalRH.lean:86` defines `PerfectCrystal` using the actual
zeta-zero ordinates in a window, with their analytic multiplicities.
`ETCConjecture` requires every window to have such a crystal at some
finite depth. `riemannHypothesis_of_ETC` (`:151`) implies RH from that
assumption for **any** clock. The same assumption also implies simple
zeros (`:185`). The Euler-clock specialization (`:205`) does not prove
the crystal assumption. It cannot be silently substituted for (G).

## The quantifier gap is consequential

An estimate at growing heights with x≤polylog(t) is not an all-cutoff
estimate at one fixed height. At fixed t the allowed x-range in (G) is
bounded. The one-sided tapered assertion also does not directly give the
two-sided, compensated, untapered assertion (M). These are four separate
changes: height quantifier, cutoff range, compensation, and sidedness.

There is an additional check on a proposed zero-detection proof. A fixed
off-line zero at a fixed ordinate contributes a decaying tail at growing
observation heights to the usual tapered exponential kernel. The exact
kernel theorem in `FixedHeightDefect.lean` proves, for δ≤1, X≥2, and
t≥2|γ|+1,

    |(exp((δ+i(γ-t))log X)-1)
        / ((δ+i(γ-t))² log X)|
       ≤ (4/log 2)(X+1)/t².                            (1)

On X≤(log t)^A its right side tends to zero, for every fixed A. This is
a theorem about the displayed kernel, **not** an assertion that an
explicit formula for actual zeta has been formalized, and not a
counterexample to RH or to an arithmetic implication for actual zeta.
It does show that the contribution of one fixed zero cannot itself
supply the missing unbounded-height contradiction by this kernel bound.

A proof of (G)→RH therefore needs a precisely stated additional argument,
for example one showing that any off-line zero forces violations at
arbitrarily large heights within the required polylogarithmic cutoffs.
No such declaration is present in the inspected local chain. It must not
be replaced by an assertion that a zero of largest real part can simply
be isolated: existence of a largest real part, uniformity, fixed low
ordinates, and the moving cutoff all need their own justified treatment.

## Formal verification record

`OriginalMellinRH.lean` is a byte-identical copy of the original module.
`MellinRHAudit.lean` imports it and prints the actual theorem types and
axioms; no hypothesis is weakened or replaced in an audit wrapper.
The fresh default-limit compile succeeded. `rh_target_final.log` prints
the literal Mellin-to-RH hypothesis and conclusion and reports only
`propext`, `Classical.choice`, and `Quot.sound`; it also audits the
uncompensated impossibility theorem. `fixed_height_defect_final.log`
records the clean kernel build with those same standard axioms. The
kernel module additionally proves the explicit eventual uniform
quantifier and its finite-sum version with arbitrary fixed complex
coefficients. It is not limited to separate pointwise limits in X.
Neither result proves the required signed bound.

The supplemental `HEIGHT_SOURCE_MAP.md` broadens this audit to the earlier
height-coupling work and additional actual-RH interfaces. In particular,
the exact same-height return was already obtained in V113 as a paper
proof and is fully formalized in V115; the issue here is the further
uniform-estimate and RH-implication chain, not a missing phase connection.
