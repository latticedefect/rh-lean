# Golden RH end-to-end stitch

Date: 2026-09-12

Status: the finite algebraic chain is Lean-verified in separately compiled
modules. The final all-level Kerr/Hecke/window realization is not proved. This
document does not claim a proof of the Riemann hypothesis.

## The stitched chain

The construction now has one continuous mathematical path:

\[
(3,4,5)\text{ Kerr/FCC frame}
\longrightarrow SO(2)\text{ Weyl transport}
\longrightarrow \text{four mirror channels}
\longrightarrow \text{complete }Q^e\le P\text{ wave}
\longrightarrow -\tfrac18\text{ endpoint interference}
\longrightarrow \text{nonnegative golden-level Gram}
\longrightarrow \mathrm{RH}.
\]

The last arrow is already a Lean theorem. The only open arrow is the global
realization/limit immediately before it.

### 1. The known Pythagorean frame

Chapter 4 derives the framework constants from the fixed mode-count identity

\[
3^2+4^2=5^2.
\]

The arithmetic theorem is certified in
`lean/Framework/Substrate/Ch4/FCCPythagoras.lean:25-26` and again in
`lean/Framework/Substrate/FCCFromPythagoras.lean:63-65`. Chapter 4 assigns the
three-leg to out-of-plane FCC modes and the doubled in-plane count to the
four-leg at `04_substrate/chapter.md:6822-6848`. The derivation of that mode
count directly from the Kerr metric remains explicitly open at `:6849-6851`.

The fixed shares `9/25` and `16/25` are therefore reference multiplicities,
not a universal pointwise energy split.

### 2. Forced transport to the dynamic Weyl sectors

For the Weyl photon, the positive sector amplitudes are

\[
x(t,u)=\sqrt{\frac{\cosh(u/2)}{\cosh t+\cosh(u/2)}},\qquad
y(t,u)=\sqrt{\frac{\cosh t}{\cosh t+\cosh(u/2)}}.
\]

Lean proves `x^2+y^2=1` and defines

\[
c=\frac{3x+4y}{5},\qquad s=\frac{3y-4x}{5}.
\]

It then proves

\[
c^2+s^2=1,
\qquad
\begin{pmatrix}c&-s\\s&c\end{pmatrix}
\binom{3/5}{4/5}=\binom{x}{y},
\]

and that the same matrix preserves the norm of every two-sector vector. These
are the declarations at
`lean_rh_final/RHClose/GoldenInvolutionTowerWeyl.lean:148-239`.

The complete-wave lift is at `:241-275`. For arbitrary finite functions
`a(i),b(i)` and arbitrary weights `w(i)`, it proves exactly

\[
\sum_iw_i\bigl((Ra)_i^2+(Rb)_i^2\bigr)
=\sum_iw_i\bigl(a_i^2+b_i^2\bigr).
\]

The entries `a,b` may already contain the full coherent sums over every
`Q^e <= P`. Consequently the Weyl transport preserves, rather than
diagonalizes, their cross-prime interference.

### 3. The four mirror channels

The throat and ratio mirrors split those two sectors into four probabilities

\[
\frac{(e^t,e^{-u/2},e^{u/2},e^{-t})}
{2[\cosh t+\cosh(u/2)]}.
\]

Lean proves positivity, unit total probability, unit amplitude norm, and the
exact four-channel density factorization at
`lean_rh_final/RHClose/GoldenInvolutionTowerWeyl.lean:277-434`. Thus the
Pythagorean reference frame and the four Weyl branches are joined without a
fitted scalar.

### 3a. The four-channel square is exactly `Var/8`

The previously stated density match is now an explicit independent Lean
module.  Put

\[
\rho_\phi(w)=4\cosh(w/2)\phi(w),\qquad
x=t-u/2,\quad y=t+u/2.
\]

`GoldenWeylVarianceDensity.two_mul_cosh_midpoint_product` proves

\[
2\cosh(x/2)\cosh(y/2)=\cosh t+\cosh(u/2),
\]

and therefore

\[
\frac{\rho_\phi(x)\rho_\phi(y)}8
=\phi(x)\phi(y)[\cosh t+\cosh(u/2)].
\]

For the literal midpoint base

\[
b_{\phi,f}(t,u)=\sqrt{\phi(x)\phi(y)}[f(y)-f(x)],
\]

the module proves that the sum of the four normalized Weyl-channel squares is
exactly

\[
\frac18\rho_\phi(x)\rho_\phi(y)[f(y)-f(x)]^2.
\]

These are `endpointDensity_midpoint_product`,
`midpointVarianceBase_sq`, and
`midpointVariance_fourChannel_eq_endpointDensity` at
`lean_rh_final/RHClose/GoldenWeylVarianceDensity.lean:36-129`.
Specializing `phi := Phi` gives the actual Pólya density.  The base is the
same formula as `InvolutedBornWave.midpointJump` at
`InvolutedBornWave.lean:337-339`; the two large import stacks cannot presently
be loaded together under the required 4096 MiB cap, so this specialization is
recorded through the generic theorem rather than a separate wrapper.

The measure normalization is also now Lean-verified.  For any probability
measure `mu` and real `L²` function,

\[
\iint [f(x)-f(y)]^2\,d\mu(x)d\mu(y)=2\operatorname{Var}_\mu(f).
\]

Moreover the single orientation `x<y` equals the variance exactly; no
atomlessness assumption is needed because the squared jump vanishes on the
diagonal.  See `GoldenPairVariance.integral_pairSq_eq_two_variance` and
`setIntegral_lt_pairSq_eq_variance` at
`lean_rh_final/RHClose/GoldenPairVariance.lean:24-171`.

Consequently the four-channel carrier integrates to
`Var_mu(f)/8` over one endpoint orientation.  The determinant-one midpoint
change of variables from `(t,u)` with `u>0` to `(x,y)` with `x<y` remains to be
packaged as a Lean theorem; it introduces no scale factor.

### 4. Assemble first, square second

The complete Hecke wave is

\[
F_P=\sum_{Q^e\le P}c_{Q^e}T_{Q^e}\psi.
\]

It is defined at `lean_rh_final/RHClose/InvolutedBornWave.lean:37-49`. The
endpoint `T_P` commutes with every tooth (`:51-75`), so a terminal-odd seed
makes the entire coherent wave odd (`:77-89`). Lean then proves

\[
\langle F_P,T_PF_P\rangle_w=-\|F_P\|_w^2
\]

at `:96-111`. Because the norm is taken only after the sum is formed, its
expansion contains every `Q^e`--`R^f` cross term.

The window-valued version uses

\[
F_P(i,t)=\sum_{Q^e\le P}(T_{Q^e}\psi)(i)v_{Q^e}(t)
\]

and proves the same full interference identity at
`InvolutedBornWave.lean:176-235`. No one-scalar-per-level flattening occurs.

### 5. Project the packing wave to the Hecke wave

`KerrPackingHeckeRealization` stores one packing operator `K_n`, one fixed
projection `I_P`, the all-index intertwining law

\[
I_PK_n=T_n(P)I_P,
\]

the terminal involution, and all-index endpoint commutation. Its exact fields
are at `lean_rh_final/RHClose/KerrPackingInterference.lean:41-57`.

Lean proves that projection after the complete physical sum equals the complete
Hecke sum:

\[
I_P\left(\sum_{Q^e\le P}c_{Q^e}K_{Q^e}\psi\right)
=\sum_{Q^e\le P}c_{Q^e}T_{Q^e}(P)I_P\psi.
\]

This is `project_packingCompleteWave` at `:104-128`. Packing oddness and the
full endpoint-interference identity are at `:89-102` and `:148-164`.

### 6. The golden involution supplies exactly `1/8`

For conjugate golden roots `a,b` satisfying `z^2+z-1=0`, the already proved
orbit trace gives the exact phase `1/8`. Composed with the complete packing
wave, Lean proves

\[
\operatorname{orbitTraceCosSq}(a+b,2)\,\operatorname{PhotonLoad}(F_P)
=-\frac18\langle F_P,T_PF_P\rangle_w.
\]

See `KerrPackingInterference.lean:180-199`. The cell-by-window analogue is
`InvolutedBornWave.lean:251-270`.

This is the precise sense in which the terminal involution organizes the
cross-prime interference and the golden normalization extracts the `1/8`.

### 7. Across all golden levels, the finite Gram is nonnegative

`GoldenPrimeWaveFamily` records every golden level, every golden orbit copy,
the complete prime wave, its terminal sign, and the complementary cuspidal
sector at `lean_rh_final/RHClose/InvoluteQToP.lean:491-509`. The complete trace
decomposition is proved at `:545-584`.

The level Gram is the full double sum

\[
G_P=\sum_{m\le P}\sum_{n\le P}c_mc_n\,
\operatorname{heightGram}(v;m,n),
\]

defined at `:588-599`; its nonnegativity is theorem
`primeWaveGram_nonneg` at `:601-610`.

### 8. The analytic cutoff limit is already proved

The Pólya cutoff residual

\[
\mathcal R_{P,x}(f)=\mathcal E_{P,x}(f)-\frac18\operatorname{Var}(f)
\]

is defined at `InvoluteQToP.lean:704-713`. Along any cofinal sequence of golden
level primes, Lean proves that it tends to the full Pólya residual at
`:715-729`.

### 9. The one remaining theorem

What remains is not another local identity and not another normalization. For
every admissible Pólya window, construct the actual level-dependent inner
products, vectors, coefficients, and Kerr/Hecke realization so that

\[
G_{P_k}(f)-\mathcal R_{P_k,x}(f)\longrightarrow0
\]

across a surjective cofinal enumeration of all golden levels.

That statement is exactly `GoldenPrimeWaveResidualMatch`, not a paraphrase of
it: see `InvoluteQToP.lean:731-749`. It is where the geometric Weyl profiles
must become the actual window vectors and where the packing projection must be
constructed globally, rather than pulled back from pre-existing Hecke
matrices at one finite level.

Once this vanishing discrepancy is supplied, the existing theorem
`rh_of_golden_prime_wave_residualMatch` gives RH immediately
(`InvoluteQToP.lean:816-827`).

## Exact proof boundary

The following parts are now proved in Lean without `sorryAx` in their checked
public declarations:

- fixed `(3,4,5)` arithmetic;
- dynamic Pythagorean Weyl split;
- explicit `SO(2)` transport and complete-wave norm preservation;
- four-channel probability and density factorization;
- the exact pointwise identification of the four-channel square with one
  eighth of the ordered-pair Pólya-density jump;
- the complete-pair and one-orientation integral identities giving `2 Var`
  and `Var`, respectively;
- complete `Q^e <= P` wave oddness and cross-prime endpoint interference;
- packing-to-Hecke projection, conditional on a
  `KerrPackingHeckeRealization`;
- exact golden `1/8` normalization;
- finite complete-wave Gram nonnegativity;
- analytic Pólya cutoff convergence; and
- `GoldenPrimeWaveResidualMatch -> RH`.

The unresolved content is the existence of the global realization satisfying
the vanishing discrepancy for every window. The current finite `P=167`
pullback is evidence for compatibility, but because its packing operators were
obtained by pulling back the Hecke operators, it is not an independent
derivation from Kerr dynamics and does not establish the cofinal limit.

## Verification note

`GoldenInvolutionTowerWeyl.lean` was rechecked serially with
`LEAN_NUM_THREADS=2`, `-j2`, and the required `-M4096` cap. Its new
`rotateCompleteWave_weightedNorm` theorem reports only `propext`,
`Classical.choice`, and `Quot.sound`.

`GoldenWeylVarianceDensity.lean` and `GoldenPairVariance.lean` were checked
under the same serial command and memory cap.  All eleven printed declarations
report only `propext`, `Classical.choice`, and `Quot.sound`; none reports
`sorryAx`.

The two already compiled heavy modules cannot be imported together into a new
wrapper under the same 4096 MiB ceiling: Lean exits with an excessive-memory
exception during import. Their declarations therefore remain separately
compiled, with this file recording the typed seam and the exact source lines.
No unverified wrapper theorem was left in the tree.

## 10. The local cell involution now has an explicit modular projection

For the fixed-face signed-height cell, define

\[
p_N(s)=\frac{i}{\sqrt N}\frac{1+s}{1-s},\qquad |s|<1.
\]

The new module RHClose/GoldenFrickeScaleReflection.lean:74-221 proves exactly

\[
w_N(p_N(s))=p_N(-s),\qquad
v(p_N(s))=s,
\qquad v=\frac{\tau-i/\sqrt N}{\tau+i/\sqrt N},
\]

and hence the quotient coordinate is \(s^2\). It also proves

\[
p_N(\tanh(u/2))=\frac{i}{\sqrt N}e^u,
\]

so the horizon share imbalance already appearing in the four-channel Weyl
construction is exactly this Fricke branch coordinate. Chapter 4 receipt
186:49-103 supplies the independent geometric half: its explicit reflection sends the
vertex configuration C_s to C_{-s}, reverses \(6\mathcal V=-2s\), and
preserves the Gram data. Their composition is therefore an exact finite-cell
geometry-to-modular commuting square.

This is useful but local. It does not connect the finite-cell projection to the
separately verified sphere eversion, and it does not supply the complete
level-indexed Kerr/Hecke realization. In particular, it does not prove the
all-window vanishing discrepancy required by GoldenPrimeWaveResidualMatch.
The RH boundary in Section 9 is unchanged.

## 11. The S6 eversion and labelled Fricke equivariance are now Lean theorems

The copied sphere-eversion project is pinned to
commit `5b63797f94521b1d61586060455754d9740b109e`, whose Lean 4.28.0 toolchain
matches RHClose. Three new source modules extract the dimension-generic
h-principle seam, prove the explicit seven-dimensional octonionic cross-product
identity, and package the resulting rotation

\[
P_x+\cos(\pi t)P_{x^\perp}+\sin(\pi t)(x\times-).
\]

`OctonionicSphereEversion.sphere6_eversion` now proves the existence of a
jointly smooth regular homotopy $S^6\to\mathbb R^7$ from inclusion to the
antipodal immersion. The direct compiler and axiom audit is recorded in
`S6_OCTONIONIC_EVERSION_LEAN_2026-09-13.md`.

`FrickeParameterizedEversion.lean` now closes an exact labelled-path version
of that compatibility. A configuration is the certified pair $(t,f_t)$, its
reflection is $(1-t,f_{1-t})$, and its Cayley parameter satisfies
$p_N(1-t)=w_N(p_N(t))$. The reflection is Lean-proved involutive, the
midpoint is fixed at $i/\sqrt N$, and `exists_frickeEversion` packages the
commuting square with the actual octonionic immersion family.

What remains geometric is descent to **unlabelled** immersed maps. If the same
map occurs at two different times, its modular parameter must be independent
of the time label. The new `ProjectionDescends` definition records exactly
this fibre-constancy requirement; the h-principle gives no time-injectivity
statement. Even a successful descent would not replace the all-level,
all-window analytic supplier in Section 9, so the RH proof boundary is
unchanged.

## 12. Complex time supplies the Ricci-fiber quotient

The complex-time lift is now explicit in
`ComplexTimeRicciFiber.lean`:

\[
\rho(z)=e^z,\qquad
\tau_N(z)=\frac{i}{\sqrt N}e^z.
\]

Lean proves that the fiber scale is $\|\rho(z)\|=e^{\operatorname{Re}z}$,
fiber reflection is $\rho\mapsto\rho^{-1}$, and
$\tau_N(-z)=w_N(\tau_N(z))$. It also proves the projection is constant on
equal fiber states $e^z=e^w$, including the $2\pi i$ imaginary-time period.
Thus Fricke equivariance now descends to the intrinsic nonzero complex fiber
state without choosing a logarithm.

The stronger bare-immersion descent is reduced to one geometric field:
`RicciFiberClock` is a strictly collapsing fiber-scale observable of the
immersed map. Lean proves any such clock makes the real eversion path
time-injective and therefore closes `ProjectionDescends`. The present code does
not manufacture this observable from the h-principle output, so that
construction remains open. This affects the geometric packaging, not the
unchanged all-level and all-window RH supplier in Section 9.

## 13. Banach turns Ricci scaling into an exact RH closure criterion

The new `lean_rh_final/RHClose/BanachResidualClosure.lean` defines the actual
level discrepancy

\[
d_k=\operatorname{primeWaveGram}(P_k)-
    \operatorname{goldenPolyaCutoffResidual}(P_k).
\]

Lean proves that a uniform `|d_(k+1)| <= kappa |d_k|`, with
`0 <= kappa < 1`, supplies `GoldenPrimeWaveResidualMatch` and hence RH. It also
proves the literal Banach version: the same follows if the sequence is generated
by a strict contraction `T : R -> R` whose fixed point is exactly zero.

The complex-time stitch is sharper. If golden-rung advance has real time step
`Delta_k >= delta > 0`, and the whole discrepancy obeys

\[
d_{k+1}=e^{-\Delta_k}d_k,
\]

then `exp(-delta)` is the uniform contraction factor and RH follows. Thus the
remaining supplier is no longer an unnamed convergence limit: it is the exact
Ricci covariance law for the combined complete Hecke wave and Pólya residual.

The already proved normal-contraction property of Pólya energy is not this
law. It shrinks window amplitude and does not transport a fixed window from
one golden level to the next. The Ricci fiber itself also supplies only the
scale factor; its action on the complete arithmetic discrepancy remains to be
constructed.

Eleven selected declarations compile with the standard axiom trio and no
`sorryAx`. Full status and line references are recorded in
`GOLDEN_BANACH_RICCI_CLOSURE_2026-09-13.md`. RH is not yet proved.
