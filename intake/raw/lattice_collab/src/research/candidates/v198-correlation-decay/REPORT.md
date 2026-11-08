# V198 uniform original off-profile outer-correlation decay

Status: `lean_candidate`; author verification PASS. Independent intended-object review is pending.

`CorrelationDecay.lean` proves one C>0 selected before all positive n,m,
every actual b:ShellIndex m, every ordered i,j:ShellIndex n satisfying
NOT V158.outerProfileMatch, and every nonzero real t, such that

```
norm(V177.outerCorrelation n hn m hm b i j t)
  <= C * (m^16 * n^16 / abs(t))^(1/7681).
```

The requested abs(t)>=1 endpoint is a separate explicit theorem. Both use
the original independently defined V177 sphere integral; no replacement
correlation, restricted sphere, pointwise nonzero condition, per-triple
constant or assumed analytic-decay premise is introduced.

The only new algebra helper chooses, for positive s and u,

```
a = (s^2/u)^(1/7681),    epsilon = a^3840/s > 0.
```

Pinned Real.rpow_inv_natCast_pow proves a^7681=s^2/u;
Real.pow_rpow_inv_natCast proves (a^3840)^(1/3840)=a.
Exact field and ring identities then give epsilon^2*u*a=1, so

```
(s*(2*epsilon))^(1/3840) = 2^(1/3840)*a,
(K/epsilon^2)/u = K*a.
```

All positivity and nonzero side conditions are discharged in Lean. Taking
s=m^8*n^8 and u=abs(t), with s^2=m^16*n^16, balances the exact error terms.
V191.actual_outerCorrelation_bound_by_escapeCost supplies one L>0 before
all shells and ordered whole-profile nonmatches. The accepted
V197.actual_composite_uniform_escape_cost supplies one K>0 before all
shells, ordered triples and every positive epsilon. Hence the single
universal C=L*2^(1/3840)+K is positive and establishes the stronger
nonzero-height endpoint; abs(t)>=1 implies t!=0 for the requested result.
There is no epsilon<=1 obligation because V197 holds for every epsilon>0.

Unchanged imports retain physical k/12, both appearances of b, both inverse
norms, literal return-after-outer order, complete shell domains, total-log
phase orientation and original probability sphereMeasure. Whole-profile
nonmatch is exactly V191's existing hypothesis. Zero-profile and stationary
strata remain in the entire original integral; nothing is removed pointwise.
The new proof consumes the accepted analysis without reauthoring IBP,
localization, sublevel estimates or derivative bounds.

The standalone checker builds21 genuine INPUTS supplier modules plus
CorrelationDecay and Audit, totaling23 fresh targets. It verifies251
unchanged baseline source/object/log identities and43 immutable pins.
The44th pin is historical NEXT_TASK navigation, excluded from compiler
enforcement and separately checked at freeze. The offline image pins
Lean4.28.0 and Mathlib8f9d9cff6bd728b17a24e163c9402775d9e6a365. The checker
has no owner-driver dependency; author writes and builds were externally
guarded by successful driver checks.

Final fresh combined validation passed at default limits:

```sh
python3 research/candidates/v198-correlation-decay/check.py --output .build/v198-author-final --upstream .build/source-rebuild-final-2026-10-31 --docker
```

Before that final build, two affected iterations used fully verified V197
supplier outputs. The first proved the cutoff algebra but hit one addition
inequality orientation error. Replacing add_le_add_left with add_le_add
le_rfl resolved it; the second proof and complete audit passed. The checker
Docker directory string was corrected before final invocation. No changes
to proof, audit or checker occurred after final validation. All21 supplier
source/object/log triples equal the accepted V197 outputs; both owned
triples equal the successful affected iteration. Final logs are clean.
Commands, both iteration results/logs, comparison and preservation evidence
are retained. A Docker socket sandbox denial was followed by successful
automatic escalation for the authorized offline build; no review rejection.

The defining-module audit covers all three constants, across every namespace:
three public, zero private and zero generated. Each depends only on
propext, Classical.choice and Quot.sound. No admissions, custom axioms,
native shortcuts or raised proof limits occur. FREEZE.json pins the complete
author package. No author jobs remain live.

This unit does not prove original-weight or prime-power summation,
composite-to-pair transfer, baseline sign, independent signed-height control,
uniform H-G transfer or the exact RH implication. The actual-height
connection remains proved. The three RH obligations stay distinct; no
successor is started and no canonical claim is promoted by this author.
