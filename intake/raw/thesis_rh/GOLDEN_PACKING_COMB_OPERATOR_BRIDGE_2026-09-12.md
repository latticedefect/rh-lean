# Golden packing / photon / comb operator bridge

12 September 2026.

## Result

The arithmetic coefficient bridge can be stated directly on the packing's
theta-shell matrices. If

\[
r_{P,n}(i)=\sum_j B_n(P)_{ij}
\]

is the photon row profile, then at every good index

\[
r_{P,n}(i)=\sigma_1(n).
\]

Consequently

\[
\boxed{
\sum_{ab=n}\Lambda(a)\,r_{P,b}(i)
=((\log)*\mathrm{id})(n).}
\tag{1}
\]

For a prime level `P`, (1) remains exact for **every** `0 < n <= P`,
including `n=P`. At the ramified endpoint the factorisations are `(1,P)` and
`(P,1)`. The possibly anomalous row `r_{P,P}` is multiplied by
`Lambda(1)=0`; the surviving term uses `B_1=I`. Thus the degree-one endpoint
does not spoil the von-Mangoldt convolution.

This gives an exact meaning to “walk every `Q^e` up to `P`”: the complete
through-level photon profile determines the same prime-power ledger used by
the Pólya form. It is not a fitted coefficient list.

## What is now in Lean

The new module is
`lean_rh_final/RHClose/GoldenPackingCombOperator.lean`.

1. `homShell_card_eq_brandt` assembles all 225 literal norm-two shell
   certificates at `P=167`:

   \[
   |S_{ij}(2)|=2w_jB_2(167)_{ij}.
   \]

   See `GoldenPackingCombOperator.lean:52-70`.

2. `normTwoShell_photon_row` divides by the exact automorphism factor and
   proves the construction-specific coefficient relation

   \[
   \sum_j\frac{|S_{ij}(2)|}{2w_j}=3=\sigma_1(2)
   \]

   for every class `i`; see `:76-100`.

3. `heckePhotonRow_eq_sigma` promotes the existing Ward theorem to the real
   row profile at every good Hecke index; see `:106-116`. The underlying
   prime-power and all-index Ward proofs are
   `RHClose/HeckeLOperator.lean:100-157`.

4. `combShellPhotonLedger_eq_logId` proves (1) at every good index by
   composing the row theorem with the already verified
   `Lambda * sigma_1 = log * id`; see `:118-158` and
   `RiemannHypothesis/CombBridge.lean:20-30`.

5. `combShellPhotonLedger_eq_logId_at_level_prime` proves the ramified
   endpoint case; see `:186-210`.

6. `combShellPhotonLedger_eq_logId_through_prime_level` and
   `involutedCombShellPhotonLedger_eq_logId_through_level` prove the complete
   `0<n<=P` statement, including every prime power; see `:212-237`.

The targeted build succeeds. All seven printed declarations in the new
module depend only on `propext`, `Classical.choice`, and `Quot.sound`; none
depends on `sorryAx`.

## Proof tier

There are two separate tiers and they must not be merged.

- The `n=2`, `P=167` shell statement is literal and construction-specific:
  Lean enumerates the saved finite quaternion-lattice shells and proves their
  normalized counts equal the entries and photon row of `B_2(167)`.
- The through-level convolution is a theorem for any supplied
  `HeckeTower`. The repository still has no kernel construction of the
  complete all-index `HeckeTower 15 167`; the finite Sage receipt supplies
  all 52 supported prime-power matrices at `P=167`, but not a Lean inhabitant
  of the infinite tower.

The convolution uniqueness theorem already in
`RiemannHypothesis/DirichletCancel.lean` says that `Lambda` is the unique
arithmetic function whose convolution with `sigma_1` is `log * id`. Thus the
new statement really does recover the comb coefficients from the photon row
profile; it does not merely verify a second formula for preselected weights.

## Correction to the finite packing receipt

The `P=167` three-mode receipt remains exact, but its status is narrower than
some earlier prose suggested. Its projection sends the constant face mode to
the photon and the two transverse modes to the two-dimensional Fricke-odd
space (`sage/golden_kerr_packing_walk_2026_09_12.sage:100-138`). However each
`K_n` is then **defined** by pulling the already computed `T_n` back through
that selected basis (`:140-149`). This proves an exact algebraic realization
and all its interference identities; it does not independently derive the
shell operators from Kerr dynamics.

The exact pulled-back metric is

\[
G_3=\operatorname{diag}(83/6,2,2),
\]

as recorded in
`sage/_out/golden_kerr_packing_walk_2026_09_12.json:29-45`. Its photon entry
is the level-167 Eichler mass `(P-1)/12=83/6`. This explains why keeping a
fixed number of transverse modes is a dangerous cofinal ansatz: the photon
mass grows with the level while that particular finite block does not.

There is also an existing decisive parity warning. The receipt
`sage/_out/138_golden_block_fricke_parity.json:1-6` records that the claim
“every golden `T_2` block is Fricke-odd” is false. For example the golden
block is Fricke-even at `P=23` (`:10-23`), `P=67` (`:55-68`), and `P=199`
(`:165-178`). The cofinal construction therefore cannot identify the fixed
`T_2` golden eigenspace with the full endpoint-odd carrier at every rung.

## What this resolves and what remains

This resolves the **arithmetic-family/coefficient** part of the proposed
spectral-triple re-entry:

\[
\text{theta shell counts}
\longrightarrow B_n(P)
\longrightarrow \sigma_1(n)
\xrightarrow{\text{Dirichlet cancellation}}\Lambda(n).
\]

It uses no Deligne bound and no local-circle assertion.

The arbitrary window factor has now also been removed. The Lean module
`lean_rh_final/RHClose/GoldenPackingLogShift.lean` defines the literal tooth

\[
q_n(f,t)=\sqrt{\frac{\Lambda(n)}{\sqrt n}}\,
\sqrt{\Phi(t-\tfrac12\log n)\Phi(t+\tfrac12\log n)}
\bigl[f(t+\tfrac12\log n)-f(t-\tfrac12\log n)\bigr].
\]

It then proves three construction identities which were previously only in
prose:

1. `polyaLogShiftTooth_mul` retains every cross-tooth term with coefficient
   `sqrt(beta_m) * sqrt(beta_n)` (`GoldenPackingLogShift.lean:53-62`).
2. `integral_midpointJump_sq_eq_weightedJump` proves the exact translation
   from the centered throat coordinate to the existing `weightedJump`, and
   `integral_polyaLogShiftTooth_sq` gives

   \[
   \int_{\mathbb R}q_n(f,t)^2dt
   =\frac{\Lambda(n)}{\sqrt n}
     \operatorname{weightedJump}(\Phi,f,\log n)
   \]

   (`:64-89`).
3. Summing those identities over every integer `1 <= n <= P` gives

   \[
   \boxed{\sum_{n\le P}\int q_n(f,t)^2dt
   =\mathcal D_{\mathrm{prime},P}(f)}
   \]

   exactly, including all prime powers; this is
   `diagonalPackingThroatEnergyTo_eq_fullWeightedPrimeEnergyTo`
   (`:91-107`).

The same module forms the joint cell-by-throat wave

\[
\Psi_{P,f,\psi}(i,t)=
\sum_{n\le P}q_n(f,t)(T_n(P)\psi)(i).
\]

For an even window and a Fricke-odd seed it proves that this wave is odd under
each factor separately and fixed by the product
`W_P tensor (t -> -t)` (`:109-144`). The targeted build succeeds. All eight
printed declarations depend only on `propext`, `Classical.choice`, and
`Quot.sound`; none depends on `sorryAx`.

It does **not** yet prove the RH-strength comparison. The arithmetic diagonal
and its normalization are now fixed, rather than conjectural. The remaining
bridge is entirely in the coherent off-diagonal and level direction: start
from the actual joint action

\[
T_n(P)\otimes\tau_{\log n},
\qquad
(\tau_{\log n}f)(x)=f(x+\log n),
\]

and derive a complete-square decomposition whose fixed throat diagonal stays
equal to `D_prime,P`, while the genuine cross-level/horizon part supplies
`D_arch - Var/8` plus a nonnegative remainder.

The literal same-level Petersson covariance cannot supply that term: its
Pólya tooth mass decays super-exponentially and the classical
Petersson--Weil--Bessel majorant forces the covariance to zero. Nor does a
finite diagonal stack of golden eigenpackets presently give a `1/8` frame
bound. Therefore another per-level scalar weight or same-level covariance is
not the next object. A surviving construction must contain a nontrivial
operator in the **level/horizon direction**, and it must leave the exact
throat diagonal above unchanged.

The next construction should therefore use the full diagonal
`(P, Q^e<=P, log Q^e)` carrier with an actual inter-level incidence or boundary
operator, not a fixed three-mode truncation, not a level-only scalar sum, and
not another abstract adapter.

## Update: the surviving inter-level coordinate is horizon-relative

The inter-level analytic leg has now been identified and Lean-connected.  The
coordinate is not the absolute `log Q^e` written above but

\[
u_{P,Q^e}=\log(P/Q^e).
\]

With

\[
\omega_{P,n}=\frac{\Lambda(n)}{\sqrt{nP}\,[1-(n/P)^2]},\qquad n<P,
\]

the literal lower-shell sum converges, along every cofinal endpoint sequence,
to the compact tapered Pólya archimedean energy.  Adding the fixed prime
diagonal converges to prime plus archimedean energy.  The theorem is applied
directly to the existing `GoldenPrimeWaveFamily.levelPrime` sequence in
`RHClose/GoldenHorizonRelativeKernel.lean:490-513`.  The untapered kernel is
identified exactly with `fullWeightedLevyEnergy` at `:515-561`.

Accordingly, replace the former target `(P,Q^e,log Q^e)` by the joint carrier
`(P,Q^e,log(P/Q^e))`.  The remaining RH-strength step is not discovery of the
radial limit; it is the endpoint-involution decomposition of the complete
prime-plus-radial Born square into `Var/8` plus a nonnegative remainder,
together with the taper exhaustion and the actual Kerr/Hecke realization.
Full derivation and status:
`GOLDEN_HORIZON_RELATIVE_RADIAL_KERNEL_2026-09-12.md`.
