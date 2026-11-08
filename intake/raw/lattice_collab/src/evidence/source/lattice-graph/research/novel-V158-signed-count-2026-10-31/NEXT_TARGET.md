# Next: exact preserving-profile baseline and residual

After V158's independent validation, continue with one bounded known-paper
formalization. Reuse the completed historical reconciliation and V158's exact
coefficient/count theorem. No additional local family classification or numeric
lookup-key proof is needed for this step. Restore one nonauthor coordinator and
verify current frozen sources before dispatch.

Use V158's actual `outerMap`, `outerCount`, `shellCard` and
`signedHistoryCoefficient`. For m≥1 define

    I_m(b) := ∀ y : ClockSphere, Q(A_b y)=Q(y),
    c_id := (1/r₃) Σ_(b∈S₃) 1_[I₃(b)]
            − (1/r₂) Σ_(b∈S₂) 1_[I₂(b)],
    e_n := (r_n L_n)⁻¹ [
       (1/r₃) Σ_(b∈S₃) (if ¬I₃(b) then C_n(b) else 0)
       − (1/r₂) Σ_(b∈S₂) (if ¬I₂(b) then C_n(b) else 0)].

Prove over the complete actual source, for every n,m≥1:

    I_m(b) → C_n(b)=r_n L_n,
    a_n=c_id+e_n.

Preserving a profile means Q∘A_b=Q; it does not require A_b to be the identity
operator. Derive invariance under A_b⁻¹ using its actual bijection. Combine
V158's ordered lookup with the actual conjugate-shell permutation and the
existing profile/collision bridge. Retain all ordered factors, both source
signs, multiplicities, and the original L_n. Do not change the definition of
clockCollision or assume a computed list is complete.

Already proved suppliers; do not rederive them:

- V115 `SphereCollisions.lean`, `clockCollision_iff_sphereProfiles` (including
  the homogeneous sphere/full-profile extension in its proof).
- V115 `NaturalReturn.lean`, `shellRotation_inverse`, and
  `OctavianLattice.lean`, `shellConjEquiv`.
- V115 `CollisionNormalization.lean`: L_n is the original matching-pair count
  divided by r_n, and positivity is proved for n≥1.
- V116 `OscillatoryPairs.lean`, `collision_indicator_count`: the full subtype
  double indicator sum equals the original matching-pair cardinality.
- V158's `outerProfileMatch_lookup`, `signedHistoryCoefficient_eq` and exact
  complete finite-source definitions.

No numerical value, nonzero property or sign of c_id is part of this target.
The V132 values 280, 548 and −727/15120 remain exact external evidence pending
their separate Lean certification. Do not import them as assumptions or rerun
the scan. This task is a universal symbolic identity, not a decay estimate.

Completion requires full intended-object Lean proofs, fresh default-limit
combined build, source-matched standard-only axiom/dependency audit and fresh
independent review, then minimal map update. No admissions, custom axioms,
native shortcuts or raised limits. Preserve branch/ and prior releases.

The subsequent quantitative discovery target is a universal law for this
specific residual e_n over every required prime power—for example a sufficient
bound |e_n|≤K/n with one K. V132 proposes per-profile counts C_n(C)≤K_C n²
together with an actual shell-size lower bound as one possible supplier, not
as an established law or the only route. The off-profile actual-height
remainder and independently bounded, correctly oriented reader remain separate.
No quantitative task or successor is launched by this handoff.
