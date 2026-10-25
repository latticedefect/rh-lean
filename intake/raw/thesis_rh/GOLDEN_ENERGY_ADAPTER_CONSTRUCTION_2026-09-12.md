# Constructing the golden energy adapter

12 September 2026. Tom Blackburn's thesis construction; the derivation and
verification below were prepared with AI assistance.

**Theorem-grade mathematical result.** The finite adapter equality can be
derived from positive matrix square roots. It need not remain a hypothesis
of the window-lift interface. The construction works in a nonorthonormal
Eichler basis and with a singular shifted form.

## Construction and proof

Let \(K\) be the symmetric positive definite energy Gram matrix on a finite
golden block, \(N\) its norm Gram matrix, and \(\alpha\) a scale fixed before
choosing a window. Assume the finite shifted Gram is positive semidefinite:
\[
D=\alpha K-\tfrac18N\ge0.
\]
The previous golden polynomial calculation discharges this condition for
the unscaled weighted carrier; other scales must meet the stated condition.
Set
\[
R=\sqrt K,\qquad Q=\sqrt D,\qquad
\boxed{S=R^{-1}Q.}
\]
These are ordinary positive symmetric matrix square roots. Since \(K>0\),
\(R\) is invertible. Thus \(RS=Q\), and
\[
\boxed{
S^\top KS
=S^\top R^\top RS
=(RS)^\top(RS)
=Q^\top Q
=D
=\alpha K-\tfrac18N.}
\]
No commutation of \(K\) with \(N\) is required. In general \(S\) is not
symmetric; this does not affect its congruence identity.

For any fixed linear window map \(U\), define \(v[f]=SUf\). Then \(v\) is
linear and
\[
\boxed{
v[f]^\top K v[f]
=\alpha(Uf)^\top K(Uf)-\tfrac18(Uf)^\top N(Uf).}
\]
This is precisely the finite adapter equality, now obtained from the
matrices rather than asserted separately.

## The matrices come from the actual carrier

For the existing tower \(T_n\) and Eichler weights \(w_i>0\), put
\[
N_{\rm full}=\operatorname{diag}(1/w_i),\qquad
(K_n)_{ij}
=d_{P,n}\frac{\delta_{ij}}{w_i}-\frac{(T_n)_{ij}}{w_i},
\qquad
K_{\rm full}=\sum_{1\le n\le P}\frac{\Lambda(n)}{\sqrt n}K_n.
\]
Expanding the finite sums gives, exactly,
\[
z^\top N_{\rm full}z=\operatorname{eichlerNormSq}(z),\qquad
z^\top K_{\rm full}z=\operatorname{primePowerWaveEnergy}(z).
\]
For a block embedding \(J\), define rather than assume
\[
N=J^\top N_{\rm full}J,\qquad K=J^\top K_{\rm full}J.
\]
The full Brandt output is \(JSUf\), and the identity becomes
\[
E_P(JSUf)=\alpha E_P(JUf)-\tfrac18\|JUf\|_G^2.
\]
The restriction to a positive block matters: the full carrier has a photon
kernel, so its square root cannot be inverted on the full vertex space.

## Connection to the golden diagonal

On a golden block \(B^2+B=I\), self-adjoint in \(N\), the existing weighted
identity gives
\[
\beta_2N(3I-B)-\tfrac18N
=\tfrac{\beta_2}{2}(B-\tfrac12I)^\top N(B-\tfrac12I)
+\tfrac{19\beta_2-1}{8}N.
\]
For \(\beta_2=\log2/\sqrt2\ge1/4\), this is positive definite. Adding the other
positive prime-power Gram matrices preserves positivity. Consequently both
\(K>0\) and \(K-\tfrac18N\ge0\) follow for this finite carrier.

The construction above takes that finite conclusion as its input. It does
not infer a continuum norm or energy scale from finite positivity. In
particular, choosing a scale that makes a graph gap equal to \(1/8\) is not a
proof that this scale matches the Pólya energy.

## Implementation

Three new modules supply the construction, imported by the production
RHClose.lean umbrella:

- [GoldenEnergyAdapter.lean](lean_rh_final/RHClose/GoldenEnergyAdapter.lean):
  constructs \(S\), its linear action, and the congruence and energy identities.
  It reuses Mathlib's Analysis/Matrix/Order.lean and CFC.sqrt.
- [HeckeEnergyGram.lean](lean_rh_final/RHClose/HeckeEnergyGram.lean):
  defines the actual carrier and norm matrices and derives their finite
  quadratic-form identities, including rectangular block embeddings.
- [GoldenWindowAdapter.lean](lean_rh_final/RHClose/GoldenWindowAdapter.lean):
  EnergyBlock.ofEmbedding derives the block's energy and norm representation;
  ofEnergyBlocks constructs the existing GoldenWindowLiftEstimates with
  its adapter field proved. It retains the two analytic convergence inputs.

The caller must still supply the arithmetic tower, positive block embeddings,
fixed scale, and an unshifted window map whose actual scaled energies and norms
have the required limits. No continuum window map or all-window limit is
constructed by this finite adapter.

**Subsequent scout:** the [window-lift analysis](GOLDEN_WINDOW_SCOUT_2026-09-12.md)
derives an obstruction to satisfying both limits with the literal through-level
carrier on purely cuspidal images and one scalar per level. This is a narrower
proposal than the general EnergyBlock interface. The finite adapter proved here
remains valid; its analytic inputs cannot be inferred from its existence.

## Exact computational verification

[Sage source](sage/golden_energy_adapter_2026_09_12.sage) and
[receipt](sage/_out/golden_energy_adapter_2026_09_12.json):
**30 exact checks pass** over rational and real algebraic number fields.

The test uses the actual level-167 Hecke matrices at indices \(2,3,4,167\)
with disclosed rational control coefficients all equal to one. These control
coefficients are not substituted for the von Mangoldt weights in any analytic
claim. In the chosen nonorthogonal golden basis,
\[
N=\begin{pmatrix}2&4\\4&26\end{pmatrix},\qquad
K=\begin{pmatrix}36&66\\66&426\end{pmatrix}.
\]
Here \(KN\ne NK\), so a hidden simultaneous-diagonalization assumption would
be detected. The test checks the constructed square roots, the full 15-vertex
energy identity for symbolic inputs, and all cross terms after a test-space
map. It also checks the normalized boundary case where \(D\) has rank one.

**Lean verification status:** all three modules compile, and the production
RHClose.lean import check passes. The ten selected declarations report only
the standard axioms propext, Classical.choice, and Quot.sound; none depends
on sorryAx. Compilation ran serially with two workers, using 4096 MiB for
the matrix core and 6144 MiB for the existing analytic import stack.
The [consolidated Lean receipt](lean_rh_final/RHClose/verification/September12GoldenEnergyAdapter/receipt.json)
records source hashes, commands, successful logs, and the exact axiom lists.
Earlier failed elaboration attempts are retained separately and are not the
verification evidence for the final sources.
