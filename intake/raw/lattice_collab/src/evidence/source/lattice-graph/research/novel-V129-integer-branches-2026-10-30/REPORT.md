# V129: signed branches, integer outputs and continuation

2026-10-30. The intended-object Lean proofs passed independent semantic review
and a fresh pinned Lean 4.28 build: 60 public declarations and 33 supplier
audits, with only standard axioms. Calculations guided discovery; the claims
below are established by the frozen proofs. RH remains open.

## What the investigation distinguishes

The user's question is whether both signs retained in higher-level structure
can manifest multiple integers. The answer depends on the actual state and
the integer observable. We distinguish character signs, cubic orientation,
and the positive/negative labels of ordered histories. They are not interchangeable.

The existing root-family construction retains many integer indices. Flipping
its character sign changes a coefficient at a fixed integer, not that integer
itself. V120 already gives the exact integer fibers and multiplication carries;
V121 already gives the complete shifted-family integer-frequency expansion at
the original height. The [source screen](sign-fiber/REPORT.md) records these
suppliers and their exact cutoff conditions. This is reuse, not a new discovery.

## Two integer outputs of one quarter-data class

For an actual lattice point write its field modulus as (n,b,c,d). Fix

    n, B2=n^2-2b^2, B3=n^2-3c^2, B6=n^2-6d^2.

The integer C=36bcd retains the orientation. The scaled field norm J=9N_field
has the form

    J=A+12nC,

where A and C^2 are fixed by those quarter data and are integral on represented
lattice fibers. Thus the only possible integer outputs in that fiber are

    A+12n|C| and A-12n|C|.

This is at most two outputs. The theorem does not assume that both orientations
are physically represented in every fiber. The original norm-three example
has n=3, (B2,B3,B6)=(17/2,26/3,15/2), A=349 and |C|=3. Its actual lattice
fiber realizes exactly {241,457}. The existing V110 paper identified this
mechanism and its witnesses; V129 supplies the universal actual-lattice Lean
classification and full exact-fiber statement.

These are integers of the specified norm observable. The statement concerns
a class of lattice points with common lower-level data, not one fully specified
vector having two values of the same scalar function. Both represented branches
can be retained together without selecting or averaging them. These integers
have not been identified with the index n in the RH gate.

## Present integer data does not determine future integer data

The [continuation probe](continuation/REPORT.md) uses actual lattice inputs

    u=1+sqrt2+sqrt3, v=i*u (field multiplication).

Both have full modulus (6,2,2,2) and J=576, so even their signed modulus data
agree. In fact the complete actual quarter fiber has only the present integer
576: the formal alternative is -40896, excluded by nonnegativity of the field
norm. The same ordinary left octavian multiplier a=1+sqrt2+i, of norm four,
gives actual norm-24 outputs with

    J(a star u)=112896, J(a star v)=1329408.

The resulting impossibility statement rules out a function of the input's
full modulus tuple that computes the next J for every actual lattice input,
even for that fixed multiplier. Any sufficient state for these operations
must distinguish the two inputs. Their field phase is a concrete distinction
lost by the modulus map. This does not prove phase alone is sufficient, full
history is necessary, or a minimal dimension/state count.

This tests ordinary common continuation of inputs with equal field moduli.
V124 instead concerns equal full endpoint operators and interior insertion;
its exterior-context invariance is unaffected.

## Next actual-object obligation

Retain phase-sensitive information in the signed shell state, specify the
allowed operations and prove the state update law. Then identify its complete
per-integer output with the original shell return, preserving multiplicities,
all prime powers, original weights, taper, exact cuts and height. Existing
root-frequency identities remain available but do not supply that identification.

The independent signed bound, uniform H-G transfer and exact moving-height
RH implication remain separate open obligations. The present results identify
integer branching and an insufficient state description; they do not bound G.
