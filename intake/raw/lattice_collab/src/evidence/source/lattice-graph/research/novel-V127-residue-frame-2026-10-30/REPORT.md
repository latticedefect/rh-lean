# V127: actual norm-three parity from profiles

2026-10-30. All four proof bundles pass a fresh combined Lean build and
independent semantic review. Full scalar integrality (P), signed
calibration (T) and RH remain open.

## Main result

For actual x in shell 2 and z in shell 3, in the order x then z, compatibility
with any actual equal-shell return profile of positive norm n coprime to 6
forces z to have original lattice coefficients with even coefficient c1.
The theorem quantifies over every such return norm and every actual source
and return factor; no cached shell enumeration or empirical premise occurs.
See `coprime_return_norm_three_outer_even` in
[assembly/NormThreeParity.lean](assembly/NormThreeParity.lean).

The chain is now entirely in Lean at that scope:

    compatible profile → all-input integrality → actual quadratic congruences
    → seven coefficient residues modulo 3 → five frame coordinates divisible by 3
    → even c1 at norm three.

Even c1 is not yet integer scalar part of x⋆z. A separate mixed modulo-2 trace
identity is still needed. The reverse source order also needs the transported
modulo-3 restrictions and the norm-two residue condition.

## Exact identities and restrictions

[ProfileCongruence](bridge/ProfileCongruence.lean) proves the original coefficient
norm multiplicative and identifies actual shell membership with its integer
norm. It expresses nine times each normalized profile as the actual lattice
integer form divided by the fourth powers of the factor norms. Thus integrality
at norm 2 or 3 is exactly divisibility of the three quadratic forms by 2 or 3;
for a positive norm product of 6 it is exactly divisibility by 6. The complete
physical-input equivalences and both outer-factor corollaries are included.

[IntegerFrame](frame/IntegerFrame.lean) proves the explicit identities

    sum_i D_i(c)^2 = 8 N(c),       D_i(c) ≡ c1 (mod 2),

and exact reconstruction in both raw and coefficient coordinates. Its general
finite-sum inequality states that k nonzero integer multiples of m contribute
at least k*m² to the square sum, in any finite dimension. Five odd multiples
of 3 would contribute at least 45; norm three permits only 24. The same frame
also proves that norm two with the seven specified even coefficients is one
of sixteen signed axes. That residue premise remains explicit.

[NormThreeResidue](residue/NormThreeResidue.lean) proves, from the original
integer product and quadratic forms, the seven residues

    0, ±e6, ±e7, ±(e3−e5+e6−e7).

The modular product and every reduced polynomial have proved bridges to the
actual definitions. Ordinary kernel decisions in 27 blocks of 243 cases cover
all 3^8 inputs. The generator and saved external tables supply no assumptions.
The final assembly applies the frame bound and discharges its five-coordinate
premise for the standalone norm-three profile.

## Validation and next step

The frozen sources contain 143 public declarations: 98 theorems and 45
supporting definitions/abbreviations. The combined audit covers all of them
and the substantive suppliers; [validation](VALIDATION.json) and the
[independent review](REVIEW-proof.md) record exact source hashes and scope.
There are no admissions, custom unproved axioms, native-decision shortcuts
or proof-limit overrides. The small finite decisions are part of Lean proofs,
not statistical evidence. Prior validated releases remain unchanged.

The [next proof task](NEXT_PROOF.md) is the mixed modulo-2 trace identity,
plus the norm-two nonzero-residue and actual scalar-row suppliers. These
would combine with the new parity theorem to close forward-order P. For the
reverse order, first discharge the norm-two residue premise, then prove the
eight transported modulo-3 predicates and their sign invariance. T and the
three distinct RH obligations follow only with their remaining inputs proved.
