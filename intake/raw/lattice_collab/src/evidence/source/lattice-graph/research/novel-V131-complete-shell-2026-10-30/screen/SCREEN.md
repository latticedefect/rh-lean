# V131 complete joint-source screen

2026-10-30. **Bounded source reconciliation and paper unpacking; no new Lean
claim, experiment or scan.** This screen selects one optional scalar reader
of the complete indexed joint state. It identifies an exact calibration
specification and a scoped obstruction, not a signed gain. Root owns task
packet and release integration. The V131 complete-n-shell formalization is
separate.

## Complete source and selected reader

Use physical complete shells `S_m`, `r_m=|S_m|`, normalized actual left
rotations `R_b`, sphere probability `μ`, `Q=sphereFieldNorm`, and
`g_t=exp(-it log(Q)/8)` with the existing total-log convention. Let `H=R_i`
for V124's physical `unitI`. Retain every index

    h=(ε,x,z) ∈ {+,-} × S_2 × S_3,
    W_+=R_z R_x,       V_+=R_z H R_x,
    W_-=R_x R_z,       V_-=R_x H R_z,
    sign(+)=1,         sign(-)=-1.

The record retains both maps, sign, order and physical factors; no quotient,
deduplication or cancellation changes that state. Every reader contribution
keeps the original factor `1/(r_2 r_3)`.

For `n≥1`, let `T_ij=R_j R_i` for **all** ordered `i,j∈S_n`, and let
`L_n=collisionNormalization n`. Choose the mixed joint reader

    F_n(t) = exp(-it log n)/(r_2 r_3 r_n L_n)
      Σ_h sign(h) Σ_i,j ∫ conjugate(g_t(W_h y)) g_t(T_ij V_h y) dμ(y).   (1)

This applies the unchanged complete n-shell return to the inserted endpoint
and compares it with the original endpoint. Its n-shell normalization is
`1/(r_n L_n)`, **not** `1/(r_n² L_n)`. The carrier `exp(-it log n)` is the
physical scale factor from `NaturalReturn.physicalEndpoint_phase_ae`; the
literal physical n-shell endpoint is `n T_ij`, and `Q` has degree eight.
Any literal log-of-ratio formulation needs the existing almost-everywhere
nonzero argument. Formula (1) itself uses phases and their conjugates.

Read it with the original arithmetic data only:

    U(X,t)=Re Σ_(n∈Icc 2 floor_nat(X)) w_X(n) F_n(t),
    w_X(n)=Λ(n) n^(-1/2) (1-log(n)/log(X)).                         (2)

Every prime power remains. Neither `J=9 fieldNormPoly` nor a diagnostic
ratio is identified with this outer gate index n.

## The coefficient is a measure before it is arithmetic

For each retained `(h,i,j)`, define the real-valued phase

    ℓ_hij(y)=(log Q(T_ij V_h y)-log Q(W_h y))/8.

Let `ν_n` be the finite signed measure obtained by summing `(ℓ_hij)_* μ`
with exactly the coefficients `sign(h)/(r_2 r_3 r_n L_n)`. Then (1) is

    F_n(t)=exp(-it log n) ∫ exp(-it u) dν_n(u).                    (3)

This definition uses actual maps and sphere measure, not the desired return.
It assigns no discrete integer frequency to an individual path. The exact
full-profile coefficient available for calibration is the finite count

    a_n=1/(r_2 r_3 r_n L_n) Σ_h,i,j sign(h)
          1_[Q∘T_ij∘V_h = Q∘W_h].                              (4)

Equality here means the whole sphere profile, equivalently its homogeneous
degree-eight polynomial, not agreement at selected inputs. Split the
indexed sum into those identical profiles and all remaining profiles. This
defines an explicit off-profile signed measure `η_n` and gives

    ν_n=a_n δ_0+η_n,
    F_n(t)=exp(-it log n)(a_n+η̂_n(t)).                           (5)

The finite split is mechanical. Calling `a_n` the entire zero-frequency atom
additionally uses the fact that a nonidentical analytic profile ratio has
no positive-measure level set. V114's fixed-word limit supplies the relevant
paper argument, not a new universal Lean estimate here. Normalized rotations
have equal integrals of Q, so a constant positive profile ratio must be one.

V121 already has an actual **arithmetic** coefficient:

    rootCutCoefficient(D,d,N,k)
      = Σ_(a,b∈[1,N]; ab=k^d; d|v_p(a),d|v_p(b) for p∉D)
          rootColor(D,d,a).

`FullCorrelation.shiftedRootCorrelation_eq`, `_pow_cutoff` and `_real_readout`
prove its complete restored-height expansion. Those perfect-power fibers,
two factor cuts, and color coefficients are explicit. There is no inspected
map equating them with (4), `Λ(n)`, `A_n(t)` or `L_n`. Importing that expansion
does not discretize `ν_n` or calibrate (1).

## What this reader forgets, and an immediate obstruction

The sphere invariance already proved in `SphereMeasure` gives a useful
paper reduction of this particular reader. Write a history as inner `a`,
outer `b`, so `W=R_b R_a` and `V=R_b H R_a`. Changing variables first by
`R_a` and then by `R_b` removes a from its integrated phase distribution.
Literally, for each fixed ordered pair i,j the integral in (1) becomes

    ∫ conjugate(g_t(R_b u)) g_t(T_ij R_b H u) dμ(u)
      = ∫ conjugate(g_t(v)) g_t(T_ij R_b H R_b⁻¹ v) dμ(v).

Each substitution uses `sphereRotation_measurePreserving` (the correlation
form is `rotation_correlation_change`); it does not commute or reassociate
octavian factors. These are compositions of actual linear rotations with
the displayed parentheses. In V114's convention `U_R f=f∘R⁻¹`, the last
integral is `ω_t(U_((T_ij R_b H R_b⁻¹)⁻¹))`, with that inverse retained.
Put `A_b=R_b H R_b⁻¹` and

    ℓ_(n,i,j,b)(y)=(log Q(T_ij A_b y)-log Q(y))/8.

The complete measure is therefore

    ν_n=1/(r_n L_n) Σ_i,j [
          (1/r_3) Σ_z∈S_3 (ℓ_(n,i,j,z))_*μ
        - (1/r_2) Σ_x∈S_2 (ℓ_(n,i,j,x))_*μ ].                   (6)

Accordingly (4) is the same shell-3 minus shell-2 average of the literal
tests `Q∘T_ij∘A_b=Q`. This does not replace the retained history record;
it shows that the chosen scalar reader cannot exploit its inner-factor
correlations. Conjugated unit responses already occur in V114's nontracial
word state, so their existence is not a new discovery. Equation (6) is not
the old fixed-(2,3) endpoint-profile P/T problem.

Each pushforward has mass one, and both sign classes have `r_2 r_3` paths.
Thus `ν_n(ℝ)=0` and `F_n(0)=0`. The exact original normalized return is

    R_n(t)/L_n = fullNormRatioReturn(n,t)/L_n,
    R_n(0)/L_n = r_n/L_n > 0.

Consequently **(1) cannot equal `κ R_n(t)/L_n` for every real t with any
nonzero constant κ**. Exact identification with `κ exp(-it log n)` also
fails at zero. An explicit defect is unavoidable: in (5),
`η_n(ℝ)=-a_n`. This obstructs only this reader's exact all-height
identification. It does not disprove a large-height calibration, another
joint reader, or the user's richer state.

V124 complete-shell compensation preserves each separate original/inserted
clock sum. It does not establish preservation of the correlation in (1):
outer-J reindexing also changes the paired original endpoint, which needs
its own joint law. No nonzero complete response is asserted. V128's 576 records
are insufficient for (4): 24 negative outer-J images leave that restricted
population. Their nonzero cross moment and ratio histogram are diagnostics,
not complete coefficients. V128's scalar-trace selector obstruction applies
to its specified reader/support, not automatically to (1).

## Additional input and decisive next check

For this single reader to retain the original cosine gate with one fixed
coefficient, a concrete sufficient arithmetic target is

    ∃ κ≠0, ∀ n≥2 with Λ(n)≠0, a_n=κ.                          (7)

The sign of the final reader may be fixed once to make κ positive. Formula
(4), or its reduced literal count in (6), defines `a_n` independently of
that target. No such law has been located or established. A varying `a_n`
changes the prime-power weights; dividing by it requires a new calibrated
reader and its own uniform cost, not a silent replacement in (2).

Even (7) would leave the exact original-weight remainder

    U(X,t)=κ G(X,t)+
      Re Σ_(n∈Icc 2 floor_nat(X)) w_X(n) exp(-it log n) η̂_n(t).  (8)

A useful route still needs a uniform bound on this displayed remainder for
every required height and `2≤X≤(log t)^a`, plus an independent upper bound
on U. Fixed-word convergence, positive energy, total variation, and the
finite cross moment supply neither. Recovering H also retains its separate
uniform actual H−G transfer obligation.

**First useful bounded theorem:** formalize (6) with the complete shells,
probability measure, literal order and both normalizations; preserve the
indexed joint state separately. This is a mechanical source screen, not the
missing arithmetic input. **Decisive arithmetic check before any larger
experiment:** assess the full-profile counts in (6) for a selected pair of
actual prime powers (for example 2 and 4). A zero coefficient rules out
nonzero (7); unequal coefficients rule out its constant calibration. Equal
nonzero values would only pass this necessary test. Use structural profile
identities or complete certified counts, never the 576 subset or sampled
polynomial values. No such check or successor work was run here.

## Evidence and handoff

Exact inspected endpoints, relative to `lattice-graph/research/`:

- V115 `NaturalReturn.lean`: `physicalEndpoint`, `fullShellReturn`,
  `fullNormRatioReturn_eq`, `fullNormRatioReturn_zero`;
  `ActualGate.lean`: `actualReturnGate`, `actualReturnGate_eq`;
  `CollisionNormalization.lean`: `collisionNormalization`, its positivity;
  `SphereMeasure.lean`: `sphereRotation_measurePreserving`,
  `rotation_correlation_change`.
- V120 `discovery/CutCoefficients.lean`: exact `rootCutPairs`,
  `rootCutCoefficient`, `rootCutCoefficient_clock`; V121
  `PairRegrouping.lean` and `FullCorrelation.lean` supply the complete family.
- V124 `formalization/UnitCompensation.lean`:
  `unitI_intertwines`, `shellUnitJ`,
  `probabilityShell_clock_commutator_insertion`; its `REPORT.md`.
- V128 `joint/REPORT.md`, `history/REPORT.md`, `reader/REPORT.md`;
  V129 `sign-fiber/REPORT.md`; V114 `returns/WORD_STATE.md`;
  V130 `NEXT_PROOF.md` and `screen/SCREEN.md`.

Search was bounded to these task suppliers and their local definitions; no
whole-corpus novelty claim. Recovery passed 17 manifests / 753 unchanged
files. The read-only dispatch re-render encountered the root's already-active
`running` packet; its previously saved packet/worker-note contents were read.
No frozen source, packet, canonical coordinator file or other owner's path
was edited. **No live jobs.** Root may assess this scoped candidate and the
proposed next check; no successor was started. Complete calibration, the
independent signed inequality, uniform transfer and exact RH implication
remain open.
