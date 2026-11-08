# V194 uniform actual profile jets

Status: `lean_candidate`, awaiting independent intended-object review.

`ActualProfileJets.lean` proves one positive constant L chosen before every
positive n,m, every actual b:ShellIndex m and ordered i,j:ShellIndex n, and
every original ClockSphere point. L bounds all six quantities: the values
of actual P,Q, their first ambient Frechet derivatives, and their second
ambient derivatives in iterated continuous-linear-map operator norm.
The stronger closed unit ball theorem is also explicit. There is no
nonmatch, nonzero-profile, per-triple constant or assumed derivative bound.

The functions are exactly `euclideanPolynomial` of V180's unchanged
`orthonormalCompositePolynomial (physicalVec b.1) (physicalVec i.1)
(physicalVec j.1)` and `orthonormalInputPolynomial`. Physical vectors retain
k/12. The transported linear operator is exactly
`coordinateEquiv ∘ V151.collisionLinear b i j ∘ coordinateEquiv.symm`.
Its underlying physical action remains

```
(normSq i)^(-1) • star j (star i
  ((normSq b)^(-1) • star b (star V134.h (star (octConj b) v))))
```

Both b appearances, both inverse norms and literal return-after-outer order
are therefore retained. V151's norm theorem, weigh/unweigh identities and
positive physical-shell norms prove that this exact map U is a Euclidean
linear isometry. Exact V180 evaluation proves P=Q∘U on the entire ambient
space. Smoothness is discharged by the existing polynomial theorem.
The first derivative transports by composition with U. The full nested
second derivative is proved to act as `d2Q(Uv)(Ua)(Ub)`, and two applications
of the operator norm bound prove its norm is at most `norm(d2Q(Uv))`.
Thus no conversion to an unproved Hessian or bilinear norm is deferred.

Compactness applies only to the one fixed Q on the closed unit ball, and
to its actual first and second ambient derivatives. Their continuous norm
bounds C0,C1,C2 give L=1+abs(C0)+abs(C1)+abs(C2). U preserves that ball,
so this same L works before every positive physical shell and ordered
triple. The final theorem directly specializes the six bounds to the
original ClockSphere and keeps the ambient derivatives.

The final fresh default-limit command passed:

```sh
python3 research/candidates/v194-actual-profile-jets/check.py --output .build/v194-author-final --upstream .build/source-rebuild-final-2026-10-31 --docker
```

Exactly five targets compile: unchanged V177 OuterCorrelation, V179
CompositePhase, V180 CompositePolynomial, new ActualProfileJets, and Audit.
There is no V181–V193 chronological compiler chain. The offline pinned image
uses Lean 4.28.0 and Mathlib 8f9d9cff6bd728b17a24e163c9402775d9e6a365.
The checker verifies 251 unchanged upstream source/object/log identities and
15 immutable source/context pins. NEXT_TASK is historical navigation and
also matched at freeze. The standalone checker needs no parent driver;
author workspace mutations/builds were individually guarded.

Exhaustive defining-module enumeration audits all 15 constants across all
namespaces: 12 public, zero private, and three generated declarations.
Only propext, Classical.choice and Quot.sound occur transitively. There are
no admissions, native shortcuts, custom axioms, raised limits or final
warnings. Source/object/log hashes, exact command evidence, all audit names,
prior elaboration diagnostics and preservation checks are retained under
`evidence/`. The final proof source/object/log match the successful affected
build. FREEZE.json pins the author artifacts for independent review.

Independent review and root release integration remain. This unit supplies
no C/DC product estimates, original ordered coefficient/frame/divergence
bound, V191 uniform integral cost, epsilon optimization, original-weight
sum or height transfer. The proved actual-height connection remains.
Uniform actual H-G transfer, independent signed every-height control and
exact RH implication remain distinct open obligations. No successor runs.
