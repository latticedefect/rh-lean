# V159 — preserving-profile baseline and exact residual

31 October 2026. **Independently Lean verified.**
This formalizes the known V132 symbolic split over the complete actual source.

With V158's actual sphere map A_b and full ordered-pair count C_n(b), define

    I_m(b) := ∀y : ClockSphere, Q(A_b y)=Q(y),
    c_id := (1/r₃) Σ_(b∈S₃) 1_[I₃(b)] − (1/r₂) Σ_(b∈S₂) 1_[I₂(b)],
    e_n := (r_n L_n)⁻¹ [(1/r₃) Σ_(b∈S₃) 1_[¬I₃(b)] C_n(b)
                       − (1/r₂) Σ_(b∈S₂) 1_[¬I₂(b)] C_n(b)].

The universal endpoints are

    I_m(b) → C_n(b)=r_n L_n      for all n,m≥1,
    a_n=c_id+e_n                for all n≥1.

Profile preservation does not require A_b to be the identity operator. Its
actual bijection gives inverse-profile preservation. V158's ordered lookup
then becomes the original collision relation between j and the conjugate of i.
The actual conjugate-shell permutation preserves the full ordered count; the
existing V116 indicator-count theorem identifies it with r_n L_n.

The baseline and residual use the two complete outer shells. Both signs,
original endpoint histories, all ordered factors, multiplicities and exactly
one inverse r_n remain. Whole sphere profiles are used, with no sampled test
or shell-enumeration premise. The residual is defined from the complementary
counts, independently of a_n−c_id.

No numerical value, sign or nonzero property of c_id is assumed. V132's finite
values remain exact external evidence. This symbolic identity is not a residual
estimate, a mixed-reader height estimate, a signed bound or an RH implication.
The proved actual-height connection is preserved.

The endpoints in [ProfileBaseline.lean](formalization/ProfileBaseline.lean) are
`outerCount_of_preservingProfile` and
`signedHistoryCoefficient_eq_baseline_add_residual`. The module has ten public
declarations, one private scalar lemma and sixteen generated constants; all
27 constants are included in the environment inventory and transitive audit.

The combined default-limit Lean 4.28.0 build passes four modules: the unchanged
V116 `OscillatoryPairs` supplier, the new mathematical module, Inventory and
Audit. All 53 distinct axiom audits (63 raw outputs) use only `propext`,
`Classical.choice`, `Quot.sound`. Seventeen imported source/object pairs match
preserved manifests. The V116 source is manifest-verified and freshly compiled
because its historical manifest does not capture its object hash; no prior
source or object is overwritten. The independent fresh build reproduces all
four objects and the complete audit log byte for byte, with no admissions,
custom axioms, native shortcuts or raised limits. All 115 reviewed inputs and
37 review artifacts match their frozen hashes.
[Independent review](review/REVIEW.md),
[review evidence](review/REVIEW_VALIDATION.json),
[release validation](VALIDATION.json).

The [next target](NEXT_TARGET.md) is quantitative discovery for this exact
residual over every required prime power. The proposed pointwise rate and any
shell-size lower-bound supplier remain open; direct original-weight correction
control is another possible route.
