# The golden tooth-resolved carrier

12 September 2026. Tom Blackburn's thesis construction; mathematical and
computational exploration prepared with AI assistance.

**Result.** Keeping every prime-power Hecke block as a separate orthogonal
coordinate removes the specific scalar-flatness obstruction that applies when
all blocks act on one common vector. The resulting finite energy is positive
without Deligne, retains every \(Q^e\le P\), and has a growing carrier even when
each individual golden block is only two-dimensional. Production Lean now
types this carrier, its positivity, its exact toothwise Pólya interface, its
weighted-norm gap addition, its finite square-root adapter constructor, and its
conditional connection to RH.

The finite compression experiment is encouraging but not a proof. With the
actual Brandt matrices and prime-power weights at five golden levels, the raw
tooth-resolved spectrum passes Fan--Pall feasibility for one combined
eleven-dimensional span of all three saved Pólya test families. After enforcing
the \(1/8\) shifted positivity through a particular saturated toothwise norm,
the compact-bump family still passes, while the combined span is unresolved:
its uncertified numerical target has a least Ritz value about \(1.1\times10^{-5}\)
below \(1/8\), and at the larger levels the saturated norm also needs more upper
spectral spread. Tooth-dependent norm weights can increase that spread while
preserving the lower gap, but a canonical all-level choice and its convergence
are not yet proved.

## 1. Do not sum the teeth before the lift

At golden level \(P\), let \(V_P\) be the full golden subspace, including every
copy of \(T^2+T-1\). For each prime power \(n=Q^e\le P\), put

\[
 K_{P,n}=\frac{\Lambda(n)}{\sqrt n}
   \bigl(d_{P,n}I-T_n\bigr)\bigm|_{V_P},
 \qquad
 d_{P,n}=\begin{cases}\sigma_1(n),&n<P,\\1,&n=P.\end{cases}
\]

The obstructed carrier forms the sum \(A_P=\sum_nK_{P,n}\) on one copy of
\(V_P\). The replacement is the orthogonal direct sum

\[
 \mathcal K_P^{\oplus}=\bigoplus_{n\le P}K_{P,n},\qquad
 u=(u_n)_{n\le P},\qquad
 \mathcal E_P^{\oplus}(u)=\sum_{n\le P}\langle u_n,K_{P,n}u_n\rangle_G.
 \tag{1}
\]

On the diagonal subspace \(u_n=v\), equation (1) is exactly the old energy
\(\langle v,A_Pv\rangle_G\). Off that subspace the lift may assign different
vectors to different logarithmic shifts. Therefore the scalar degree masses
are no longer forced to accumulate on the same vector. This does not contradict
the previous obstruction; it strictly enlarges its carrier.

Each summand is nonnegative from nonnegative Hecke entries, the Ward row sum,
Eichler reversibility, and the nonnegative von Mangoldt coefficient. No
Ramanujan--Petersson or Deligne bound occurs in this positivity proof.

## 2. The non-scalar norm is part of the construction

Let \(\tau_{P,n}\ge0\) be a graph-fixed weight and define

\[
 \mathcal N_P^{\oplus}(u)
 =\sum_{n\le P}\tau_{P,n}\lVert u_n\rVert_G^2.
 \tag{2}
\]

If every tooth satisfies

\[
 \frac18\tau_{P,n}\lVert u_n\rVert_G^2
 \le \langle u_n,K_{P,n}u_n\rangle_G,
 \tag{3}
\]

then summing gives the exact finite shifted inequality

\[
 \boxed{\frac18\mathcal N_P^{\oplus}(u)
 \le\mathcal E_P^{\oplus}(u).}
 \tag{4}
\]

On the positive spectral support of a tooth, the saturated intrinsic choice is

\[
 \tau_{P,n}=8\lambda_{\min}^{+}(K_{P,n}).
 \tag{5}
\]

Smaller positive \(\tau_{P,n}\) increases that tooth's generalized spectral
values while preserving (3). This is the available non-scalar normalization
freedom. It is fixed by the graph and tooth, not fitted separately to a window.
A proof still has to select one all-level rule whose combined norm converges to
Pólya variance.

## 3. What is now in Lean

[`RHClose/ToothResolvedCarrier.lean`](lean_rh_final/RHClose/ToothResolvedCarrier.lean)
contains the following exact statements:

- `toothResolvedPrimeEnergy` and `toothResolvedWeightedNormSq` define (1)--(2)
  at lines 30--45;
- `toothResolvedPrimeEnergy_nonneg` proves unconditional finite positivity at
  lines 47--58;
- `toothResolvedPrimeEnergy_const` identifies the old summed carrier with the
  diagonal subspace at lines 60--66;
- `weightedNorm_le_toothResolvedPrimeEnergy` proves the sum of the toothwise
  gaps, including (4), at lines 68--82;
- `ToothResolvedPrimeJumpRealization` and
  `toothResolvedPrimeEnergy_eq_fullWeightedPrimeEnergyTo` give the exact
  tooth-by-tooth Pólya prime-energy interface at lines 84--107;
- `rh_of_golden_toothResolvedDirichletMatch` proves that a vanishing cofinal
  discrepancy for this positive carrier implies RH at lines 111--154;
- `ToothEnergyBlock`, `ToothEnergyBlock.shift_posSemidef_of_gap`, and
  `tooth_block_adapter_identity` package a finite positive tooth block, turn its
  all-vector one-eighth inequality into shifted matrix positivity, and prove
  its exact square-root adapter identity at lines 156--216;
- `GoldenToothResolvedWindowLiftEstimates` records one fixed linear map per
  level with tooth-dependent coordinates and norm weights at lines 218--248;
- `GoldenToothResolvedWindowLiftEstimates.ofEnergyBlocks` constructs that
  interface from represented positive blocks, so `adapter_identity` is not an
  independent hypothesis, at lines 250--294;
- `rh_of_golden_toothResolvedWindowLiftEstimates` connects its two convergence
  limits to RH at lines 296--348.

The module builds, the production `RHClose.lean` import builds, and all ten
printed declarations report only `propext`, `Classical.choice`, and
`Quot.sound`. There is no `sorry`, `admit`, or `sorryAx` in the module. These
conditional close theorems do not assert their convergence hypotheses.

## 4. Finite compression test

The [Sage source](sage/golden_tooth_resolved_compression_2026_09_12.sage)
uses the actual Brandt matrices, reciprocal Eichler metric, full golden kernel
of \(B_2^2+B_2-I\), every prime power \(Q^e\le P\), the ramified degree-one
endpoint, and the literal coefficient \(\log Q/\sqrt{Q^e}\). It discards only
zero-energy directions before applying the positive compression test.

For covariance matrix \(V>0\) and target energy \(D\), Fan--Pall interlacing is
the necessary and sufficient finite spectral test for an isometry \(Q\) with

\[
 V^{-1/2}DV^{-1/2}=Q^T(\alpha N^{-1/2}KN^{-1/2})Q.
 \tag{6}
\]

The combined target is the single span of the saved polynomial, Gaussian, and
compact-bump families, not three unrelated fitted maps. Its retained covariance
rank is eleven.

| Level \(P\) | Prime-power teeth | Positive direct-sum dimension | Feasible raw scale interval for the combined span |
|---:|---:|---:|---:|
| 23 | 13 | 24 | [0.0201172, 0.0379805] |
| 67 | 28 | 54 | [0.00738660, 0.0429153] |
| 107 | 38 | 76 | [0.00528139, 0.0436026] |
| 167 | 52 | 104 | [0.00402571, 0.0436026] |
| 383 | 95 | 190 | [0.00231166, 0.0436026] |

Thus the raw direct-sum carrier passes this finite energy-and-norm compression
gate at all five levels, whereas the summed carrier and the six tested positive
profiles did not. This is a genuine change in finite spectral geometry.

The shifted test is stricter. With the saturated norm (5), every generalized
tooth spectrum begins exactly at \(1/8\). The saved compact-bump target remains
shift-admissible at all five levels. The polynomial, Gaussian, and combined
targets do not: their saved floating-point minima are respectively about
\(0.1249900\), \(0.1249910\), and \(0.1249890\), below \(1/8=0.125\). The same
receipt labels those values exploratory and uncertified, so the discrepancy
cannot be interpreted as a counterexample. At levels 107, 167, and 383 the
saturated combined spectrum also tops out below the target's largest Ritz
value; decreasing selected \(\tau_{P,n}\) removes that upper-spread issue while
retaining (4).

**924 checks passed.** Exact checks cover golden invariance and Eichler
self-adjointness of every tooth. The generalized spectra and Fan--Pall tests are
floating-point because their saved Pólya target is based on uncertified
quadrature. The machine-readable
[receipt](sage/_out/golden_tooth_resolved_compression_2026_09_12.json) records
the complete tooth spectra, scale intervals, input hashes, and limitations.

## 5. The remaining proof target

This experiment rescues the carrier architecture, not RH. The next target is
now specific:

1. define an all-level arithmetic rule for the represented positive blocks and
   weights \(\tau_{P,n}\), retaining every golden copy and proving the finite
   Gram matrices satisfy the positive-definite and norm-semidefinite inputs and
   the represented carrier satisfies the all-vector one-eighth inequality;
2. construct one fixed linear tooth-dependent lift \(U_P\) before the window is
   chosen;
3. prove
   \[
   \mathcal N_P^{\oplus}(U_Pf)\to\operatorname{Var}_{\nu}(f),\qquad
   \mathcal E_P^{\oplus}(U_Pf)\to D_\Phi(f);
   \]
4. combine those limits with (4), the exact golden \(1/8\), and the existing
   Lean consumer.

Unlike the profile route, this candidate is not already forced to scalar
covariance. The unproved part is the canonical lift and its two all-window
limits—not finite positivity, tooth indexing, or the logical RH connection.
