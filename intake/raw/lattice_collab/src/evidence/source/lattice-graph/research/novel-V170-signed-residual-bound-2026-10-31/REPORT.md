# V170: a universal bound for the exact complementary signed residual

Release status is recorded in VALIDATION.json and the independent review.
There are nonnegative constants C₂ and C₃, chosen before every positive integer
return shell n, for which the existing V159 residual satisfies

    -C₂ n² / D_n ≤ e_n ≤ C₃ n² / D_n,
    D_n = V158.shellCard n * collisionNormalization n.

Consequently, a single K ≥ 0 gives |e_n| ≤ K n² / D_n for every n ≥ 1.
The same bound applies to the difference between the complete V158 signed
history coefficient and V159's symbolic preserving-profile baseline c_id.

The proof retains the two signed populations separately. For each fixed
positive outer shell m, complementaryAverage is exactly the full sum over
b : ShellIndex m of the unchanged V158.outerCount for nonpreserving b, zero
for preserving b, divided by the original shellCard m. Every summand is
nonnegative. V169 supplies a constant before all return shells for each
nonpreserving b. A finite choice and sum give a constant for this whole outer
population, still before every n. This is an exact finite sum, not a sampled
average or an empirical estimate.

Apply that result to m = 2 and m = 3. Their difference is the literal residual
numerator in V159.e_n. Nonnegativity bounds it below by -C₂ n² and above by
C₃ n². The proved positivity of both original denominator factors permits
division. K = max(C₂,C₃) bounds the absolute value without deleting either
sign or replacing the denominator.

All ordered pairs, shell elements, whole-profile predicates and multiplicities
remain. The inherited physical 1/12 scale and all integer shells, including
prime powers, are unchanged. The constants are existential and need not be
computable. The fixed-m aggregate does not supply one constant uniform over
arbitrarily varying outer shells.

This is a bound with the actual denominator retained. It does not establish
denominator growth, residual decay, convergence with the original prime-power
weights, a value or sign for c_id, reader calibration, or a height remainder.
The actual-height connection is preserved. Uniform transfer, independent
signed every-height control and the exact moving-height implication to RH
remain separate open obligations. See NEXT_TARGET.md.
