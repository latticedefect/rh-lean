# A prime-dependent norm rule for the separate-block carrier

12 September 2026. Tom Blackburn's proposed reciprocal coefficients;
mathematical development and computation prepared with AI assistance.

**Construction.** On the positive spectral support of each actual block
`K_(P,n)`, where `n=q^e`, let `kappa_(P,n)>0` be its least energy eigenvalue
relative to the Eichler metric. Define, independently of the test window,

\[
\boxed{\tau_{P,q^e}=\frac2q\,8\kappa_{P,q^e}
       =\frac{16\kappa_{P,q^e}}q.}
\]

Here q is the base prime. This is an explicit trial motivated by the ratio
`(1/(4q))/(1/8)=2/q`. It is not a derivation of this norm from Myers–Perry
geometry, nor an assertion that the orbit-trace numerator equals one at
every Hecke prime. The actual energy blocks and their logarithmic weights
are retained unchanged.

## 1. The finite inequality follows immediately

By the definition of the least positive eigenvalue, on the retained support,

\[
\langle u,K_{P,q^e}u\rangle_G
\ge\kappa_{P,q^e}\|u\|_G^2
=\frac q{16}\tau_{P,q^e}\|u\|_G^2
\ge\frac18\tau_{P,q^e}\|u\|_G^2.
\]

The last inequality uses `q>=2`. Summing preserves the one-eighth bound.
Empty positive supports are omitted, as in Sol's existing construction.
The rule is basis independent and uses the graph spectrum alone.

This is precisely an input to
`ToothResolvedCarrier.weightedNorm_le_toothResolvedPrimeEnergy` and
`ToothEnergyBlock.shift_posSemidef_of_gap`; the existing
`GoldenToothResolvedWindowLiftEstimates.ofEnergyBlocks` then constructs
the square-root adapter. No additional adapter identity has to be assumed.
The theorem above is a hand derivation; this note does not claim to have
implemented an all-level Brandt minimum-eigenvalue supplier in Lean.

## 2. Why this norm retains both ends of the spectrum

The least generalized eigenvalue of the n-th block is exactly `q/16`.
Thus all powers of 2 provide directions exactly at `1/8`, while blocks
whose base prime is large provide arbitrarily high generalized energies,
provided those blocks have nonempty positive supports.

There is a useful conditional finite-compression theorem. Suppose the
level family tends to infinity and all sufficiently large levels retain
nonempty positive supports for each fixed good prime power. For any fixed
finite covariance `V>0` and energy matrix `D` satisfying `D>=(1/8)V`,
the new carrier eventually admits an exact covariance-and-energy
compression at scale one.

**Proof.** Let `m=dim V` and diagonalize
`T=V^(-1/2) D V^(-1/2)=O diag(t_i) O^T`, where `t_i>=1/8`.
Choose m distinct powers of 2 to supply orthonormal low directions e_i
with generalized eigenvalue `a=1/8`. Choose m distinct sufficiently large
odd primes to supply orthonormal high directions h_i with eigenvalues
`b_i>max_j t_j`. The direct-sum structure makes all 2m vectors orthogonal.
Once the level contains these finitely many indices, set

\[
z_i=\sqrt{\frac{b_i-t_i}{b_i-a}}\,e_i
    +\sqrt{\frac{t_i-a}{b_i-a}}\,h_i.
\]

For the whitened carrier H, the resulting column matrix Z obeys
`Z^T Z=I` and `Z^T H Z=diag(t_i)`. Hence `Q=Z O^T` satisfies
`Q^T H Q=T`. If N is the graph norm matrix, then

\[
U=N^{-1/2}Q V^{1/2},\qquad U^T N U=V,\qquad U^T K U=D.
\]

This is the existing isometric-compression reduction from
`GOLDEN_WINDOW_SCOUT_2026-09-12.md`, here supplied with explicit low/high
mixing vectors. No sign assumption on a test function is used.

**Scope.** The condition `D>=(1/8)V` is essential. Establishing it for every
Pólya window space would already establish the target gap. Consequently
this finite-compression construction is not a way to assume away RH.
It also chooses a map for one finite span, not compatible maps on all
nested spans or a canonical geometric map. Those are separate obligations.

For genuine good-prime cuspidal blocks, strict positivity can be obtained
from the classical eigenvalue bounds stated in the scout. It is not
asserted by the abstract block interface merely by naming a golden level.

## 3. Test against Sol's saved data

The new experiment reuses the complete tooth spectra and all four target
spaces from Sol's existing 924-check receipt. It does not recompute or
certify that receipt's floating-point eigenvalues or target quadrature.
The rule is fixed before evaluating those targets and no target eigenvalue
is altered.

At fixed scale one:

| Level | Five compact bumps | Combined eleven-dimensional span |
|---:|---|---|
| 23 | passes numerical compression | fails; an additional shortage of low directions |
| 67 | passes numerical compression | lower endpoint below 1/8 in saved target |
| 107 | passes numerical compression | lower endpoint below 1/8 in saved target |
| 167 | passes numerical compression | lower endpoint below 1/8 in saved target |
| 383 | passes numerical compression | lower endpoint below 1/8 in saved target |

The combined target's saved minimum is approximately `0.12498901755`,
about `1.10e-5` below `1/8`. At levels 67–383 this is the binding
compression constraint for this rule. The previous shortage of upper
spectral spread at larger levels is removed. The polynomial and Gaussian
targets retain their previously recorded small lower-endpoint deficits.
None of these small discrepancies is a certified analytic conclusion.

At level 23 the combined test also requires a scale at most about 0.7447,
so its failure cannot be attributed only to target quadrature near 1/8.
At larger levels the growing supply of distinct power-of-two blocks
provides the missing low directions in this finite comparison.

## 4. The next obligation remains a fixed lift

The norm rule now has a definite all-level formula and an elementary
finite gap proof on supplied positive blocks. Its physical selection and
the geometric window lift are not thereby proved. The next independent
construction must define one linear `U_P` per level and establish both

\[
\sum_{q^e\le P}\tau_{P,q^e}\|(U_Pf)_{q^e}\|_G^2
\longrightarrow\operatorname{Var}_{\nu}(f),
\]
\[
\sum_{q^e\le P}\langle (U_Pf)_{q^e},K_{P,q^e}(U_Pf)_{q^e}\rangle_G
\longrightarrow\mathcal E_\Phi(f).
\]

The second target is the full Pólya energy, including its archimedean
component. Merely matching literal prime jumps does not supply that
component. Taking a separate square root of each test function's energy
also fails to define a linear lift; polarized cross terms must be matched.

[Experiment](sage/golden_prime_weight_rule_2026_09_12.py) and
[receipt](sage/_out/golden_prime_weight_rule_2026_09_12.json) record input
and source hashes, all weights, spectra, and binding compression indices.
Sol's active files and the canonical chapter text are unchanged.
