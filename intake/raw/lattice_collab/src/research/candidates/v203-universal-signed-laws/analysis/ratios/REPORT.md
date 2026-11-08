# V203 actual clock ratios and the sign-sector reciprocity screen

2026-11-01. **Paper deductions from inspected, accepted Lean suppliers. No new Lean theorem, numerical claim, shell enumeration, signed-height estimate or RH result.** Recovery passed 89 manifests / 7,413 unchanged files. No computation or successor jobs remain.

The bounded candidate was a universal pairing between the complete positive and negative phase distributions, possibly by reciprocal ratios. It fails for every sufficiently large return index: the two sectors have unequal masses at phase zero. Same-sector reversal survives, but reverses the operator order. The useful ratio estimate below is a corollary of the existing V174/V199/V201 estimates; it is not a new independent signed-control mechanism.

## Actual object and normalization

Write Q=sphereFieldNorm, g_t=exp(-it Real.log(Q)/8), r_m=shellCard m, L_n=collisionNormalization n. Every h=(epsilon,x,z) in Bool × ShellIndex 2 × ShellIndex 3 and every ordered i,j in ShellIndex n remains in the source. Put O_h=originalMap h and E_hij=returnMap n i j composed with insertedMap h. Define the total real phase

    p_hij(y) = [Real.log Q(O_h y) - Real.log Q(E_hij y)]/8.

This agrees in sign with V179.compositePhase after changing variables by O_h. Let mu_n^+ and mu_n^- be the sums of its sphere-probability pushforwards over the indicated sign, each weighted by exactly 1/(r_2 r_3 r_n L_n). No endpoint quotient or history deletion is made. Each measure has mass r_n/L_n, not 1. Their difference mu_n has total mass zero and

    Z_n(t) := carrier(n,t)^(-1) mixedShell(n,t)
            = integral exp(it u) dmu_n(u).

The literal full-profile coefficient is

    a_n := V158.signedHistoryCoefficient n hn
         = V159.c_id + V159.e_n n hn.

It is not c_id alone. MixedShell.mixedShell_eq gives Z_n=a_n+offProfile_n exactly. The original carrier exp(-it log n), prime powers, weights, cutoff and taper remain in mixedGate.

## Reversal preserves the sign label and reverses the order

For any actual measure-preserving invertible map R, put p_R(y)=[log Q(y)-log Q(Ry)]/8 using total logs. Then

    p_(R inverse)(Ry) = -p_R(y)

pointwise, including Q=0. Thus the inverse-map phase law is the reflection of the original phase law. This identity requires no division by Q and no zero-stratum omission.

After the original-map change of variable, R=R_j R_i A_b, with A_b=R_b H R_b inverse. Its inverse is

    A_b inverse R_bar(i) R_bar(j).

Because A_b squared=-Id and Q is even, the profile of this inverse is the profile of A_b R_bar(i) R_bar(j). Reindexing i,j by conjugation and reversal stays within the same complete return shell and the same sign sector. It gives the outer-after-return distribution, not the original return-after-outer distribution. At operator level it exchanges K D_n with D_n K. Therefore the carrier still sees

    Re(carrier Z_n) = cos(t log n) Re Z_n + sin(t log n) Im Z_n.

No vanishing or nonvanishing of the complete clock commutator follows. Neither mu_n being reflection-even nor either individual sector being reflection-even is decided by the obstruction below.

## A universal ratio law, with exact quantifiers

The inspected accepted suppliers are:

* V174.abs_signedHistoryCoefficient_sub_baseline_le_inv: there is one C>=0 before every positive n with |a_n-c_id|<=C/n.
* V201.actual_c_id_le_neg_five_div_168: c_id<=-5/168.
* V199.actual_offProfile_cutoff_bound: there is one K>0 before every X>=2, every positive n<=X, and every real |t|>=1, with |offProfile_n(t)|<=K n^4 (X^16/|t|)^(1/7681).

Consequently, the same C works for every n>=1:

    |a_n/c_id - 1| <= (168 C/5)/n.                         (1)

For every n>=max(1,336 C/5), in the real-valued inequality on n,

    a_n <= -5/336.                                        (2)

Indeed a_n<=c_id+C/n<=-5/168+5/336. These are direct scalar corollaries, not independently discovered arithmetic estimates.

Set alpha=1/7681. Taking X=n in the V199 supplier, the same C,K work simultaneously for every integer n>=2 and every real |t|>=1:

    |Z_n(t)/c_id - 1|
      <= (168/5)[ C/n + K n^4 (n^16/|t|)^alpha ]
       = (168/5)[ C/n + K (n^30740/|t|)^alpha ].           (3)

The exponent is exactly 4*7681+16=30740. This is a complex-modulus estimate: it retains and bounds the imaginary contribution, rather than deleting it. Equation (3) implies Z_n/c_id tends to 1 whenever n tends to infinity and |t|/n^30740 tends to infinity. For every a>0, it is uniform on any range N(t)<=n<=(log|t|)^a with N(t) tending to infinity. Fixed small n retain a_n-c_id.

There is a concrete no-cancellation consequence. For n>=max(2,336 C/5) and

    |t| >= max(1, (672 K/5)^7681 n^30740),

one has

    Re Z_n(t) <= -5/672 < 0.                              (4)

This is an eventual negative **uncarried** shell amplitude. It is not a lower or upper bound for the original prime sum. No sign for Re(carrier Z_n) follows without controlling the original carrier.

## Falsified strengthening: pairing the complete sign sectors

A full-profile term contributes delta_0. Every nonmatching term has no phase atoms. To see the latter at paper level, remove the null sets where either Q profile is zero (sphereFieldNorm_ae_pos plus actual measure preservation). A positive-measure level set p_R=c forces the homogeneous polynomial Q-exp(8c) Q composed with R to vanish on a positive-measure subset of the sphere. A nonzero homogeneous polynomial has a null sphere zero set, so it must vanish identically. Rotation invariance and positive integral of Q then force exp(8c)=1, hence c=0 and the original whole-profile match, a contradiction. The total-log values remain the actual definitions; nullity is only used to identify atoms.

Thus the only possible atom is at zero and

    mu_n({0}) = a_n,    mu_n(R without {0}) = -a_n.

V131 already records this atom reduction as a paper fact. The new screen combines it with the later universal negative gap (2): for every such n,

    mu_n^+({0}) - mu_n^-({0}) <= -5/336.

Therefore neither mu_n^+=mu_n^- nor mu_n^+=reflection_*mu_n^- is possible. In particular no measure-preserving, normalization-preserving sign-swapping bijection of the complete histories plus sphere input can pair all total phases with either equal or opposite phases. The signed measure is not reflection-odd. Its off-zero mass is >=5/336; its total variation norm is >=5/168. With each sector divided by r_n/L_n to make probabilities, the supremum-over-events distance, also after reflecting one sector, is at least (5/336)L_n/r_n.

This does not exclude a pairing with an explicit residual, a restricted population, an asymmetric transport, or a new reader. It does not establish the imaginary part is nonzero. The atom argument extends the previous zero-total-mass screen; it does not replace or rerun the V132 finite coefficient test.

## Novelty, evidence and handoff

Inspected prior scope: V111 Mellin/height coupling; V112 invariant spectrum and all-degree twisted shell transport; V113 binary-family reciprocal two-block square; V114 WORD_STATE nontraciality; V131 complete source/zero-mass/atom screen; V132 exact finite coefficient failure; V202 actual KD_n and carrier-order audit. No source inspected contains (1)-(4) or the later all-large-n reciprocal sign-sector exclusion. They are nevertheless deductions from accepted estimates, not an independent missing signed law. No broad audit, cached count replay or numerical height sample was run.

If root deliberately selects a small formal consequence, the first useful actual-object theorem is eventual negativity (2), using the exact supplier names above. To exclude complete actual-clock cancellation without introducing a signed-measure development, formalize (3) or directly (4) from MixedShell.mixedShell_eq and V199.actual_offProfile_cutoff_bound. These need no new shell enumeration and no hypothesis replacing the target. A full phase-measure statement additionally needs the atom identification formalized. No Lean task is started here.

Still missing: independently prove, for every a>0, some D_a>=0,T_a>1 before every t>=T_a and 2<=X<=(log t)^a,

    mixedGate(X,t) >= c_id*(log(t/(2*pi))/2) - D_a.

Equations (1)-(4) leave the cosine/sine carrier sum unchanged and supply no such estimate. The exact growing-height RH implication remains separate. Root should retain this screen and pursue an independent signed source/height idea; no follow-up scan is requested.
