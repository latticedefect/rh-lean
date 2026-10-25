# Twelve kissing directions, seven rotation invariants, and a 137-dimensional complement

12 September 2026. An exact finite calculation prompted by Tom Blackburn's
proposal that the 144 cavity modes arise from the kissing configuration and
seven are blocked. This note supplies a natural rank-seven symmetry projection.
It does not yet identify that projection with physical blocking, alpha, or RH.
No claim of novelty in representation theory is made. No Lean build was run.

## 1. The actual space and action

Let V be the twelve vertices obtained by permuting (0, ±1, ±1). These are
the cuboctahedral contact directions of an FCC packing, up to normalization.
The kissing number here is the three-dimensional 12, not the E8 kissing
number 240.

Let H = C^V with its uniform inner product. The space End(H) of all complex
pair-correlation matrices has complex dimension 12² = 144. Its Hermitian
part has real dimension 144. A single wave in H still has only twelve complex
amplitudes; a rank-one intensity matrix is not a general independent element
of this 144-dimensional operator space.

Let G be the 24 determinant-positive signed coordinate permutations, acting
on V by permutation matrices P_g. Define

    T(X) = (1/24) sum_{g in G} P_g X P_g^*.

Group averaging makes T a self-adjoint idempotent for the Hilbert–Schmidt
inner product. Its image consists exactly of the matrices commuting with
every P_g. Equivalently, entries are constant on G-orbits of ordered pairs
(v,w). Thus its rank is the number of these orbits.

## 2. A short exact proof that the rank is seven

For a permutation P_g, the trace on H is the number f(g) of fixed vertices.
The trace of conjugation on End(H) is f(g)². Of the 24 proper rotations:

* the identity fixes 12 vertices;
* six half-turns about axes through opposite cuboctahedron vertices fix two;
* the remaining seventeen rotations fix no vertices.

Consequently

    rank(T) = (12² + 6·2²)/24 = 7,
    rank(I − T) = 144 − 7 = 137.

The seven ordered-pair orbits have sizes 12, 12, 24, 24, 24, 24, 24.
Their normalized indicator matrices are an explicit orthonormal basis of
the invariant sector. For an orbit O, averaging sends the O-block of X to
the constant value |O|^{-1} sum_{(i,j) in O} X_ij.

Hence this is a specified operator with a proved rank, not just the integer
subtraction. The complete Hilbert–Schmidt square decomposes exactly:

    ||X||² = ||T(X)||² + ||(I − T)(X)||².

This equality alone does not specify which summand carries propagating light.

## 3. Chirality and coherence are material, testable choices

Including all 48 signed coordinate permutations, including orientation
reversals, changes the invariant rank to five, with complement 139. The
proper-rotation result therefore cannot be silently replaced by full
octahedral symmetry.

The word "chiral" here means exclusion of spatial orientation reversals
from the averaging group. It does not by itself establish the physical
time orientation or a dynamically selected handed vacuum.

Also, the subgroup fixing an oriented [111] vector has order three. Averaging
over this group gives invariant rank 48, complement 96. An aligned vacuum
does not automatically justify averaging over all 24 proper rotations:
one must distinguish frame covariance or an orientational ensemble from
the stabilizer of one physical background.

For proper rotations the real symmetric matrices have invariant dimension
six, whereas the real skew-symmetric matrices have invariant dimension one.
Therefore on Hermitian matrices X = S + iA there are 6 + 1 = 7 real
invariants, giving a 137-dimensional real complement. If all imaginary
coherences are discarded and only real symmetric matrices are retained,
the ambient dimension is 78 and the complement has dimension 72, not 137.

## 4. What would turn this into the proposed mechanism?

The next concrete question is whether the existing packing propagation or
observable removes T(X), retains (I − T)(X), or does something else. T is
derived from the contact geometry; identifying I − T with transmission is
not yet derived.

In particular, the invariant sector contains the identity and the uniform
photon intensity |1><1|. Removing it would remove these background quantities.
That may be appropriate for a background-subtracted response, but cannot be
called propagation of the photon itself without an explicit observable.
Moreover I − T is generally not a positivity-preserving map on density
matrices; its outputs are fluctuation/response matrices, not automatically
physical density matrices.

The seven here are rotation-invariant pair patterns. They have not been
identified with seven Krein-negative Brandt modes, seven Fano lines, or the
older monopole-plus-six-A2 harmonic proposal. Equality of dimensions does not
identify those spaces. The existing letter records why the older mirror
argument does not prove seven blocked harmonics:
`../notes/Turok Correspondance/8_letter_to_send.md`, around lines 2338–2356.

Likewise, the existing 144-root central class belongs to the five-shell
[I|phi I] projection. It is not the 120+120 two-shell Elser–Sloane fold.
The framework walk-polynomial trace 144 is also not automatically a
144-dimensional physical mode space. A correspondence is needed before
those counts can be used interchangeably.

For RH this supplies a finite, geometry-defined candidate for separating
background correlations from fluctuations. It does not identify the
resulting norm with the complete Weil form or establish the required
all-window limit. No new abstract RH adapter is introduced.

## 5. Reproducibility

Script: `sage/kissing_pair_rotation_projection_2026_09_12.py`.
Receipt: `sage/_out/kissing_pair_rotation_projection_2026_09_12.json`.

The standard-library calculation enumerates the actual vertices and actions,
checks group closure, obtains all pair orbits, verifies the character count,
and proves the orbit-averaging coefficients and block idempotence using exact
fractions. It also checks the reflection, fixed-[111], and real-symmetric
controls above. No numerical rank tolerance is used.
