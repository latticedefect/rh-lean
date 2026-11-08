# Restricted supported-pair screen (exact external discovery)

`supported_pair.py` exhaustively enumerates original-lattice vectors at norms
5 and 7 **only in the union of the six V205 necessary support subspaces** for
nontrivial linked signs. Original inverse-basis membership is checked exactly.
All 108 coefficients of the three normalized CM quadratic forms are compared
using integers; no floating-point agreement or sampled input is used.

The union contains 324 lifts at norm 5 and 448 at norm 7, with 113 and 217
profile keys. Their only common key is the identity-profile key (8 and 16
members respectively). No nonidentity match occurs in this restricted domain.
The all-positive branch outside these subspaces is not enumerated, so this is
not a full-shell or universal coprime-norm classification.

Run from the repository root:

```sh
python3 research/candidates/v206-profile-realization/arithmetic/supported_pair.py
```

The script records its exact source pins and domain in `supported_pair.json`.
It uses a 12-process CPU pool for exact bounded integer arithmetic; GPU rounding
does not enter. The selected Lean theorem is proved independently from the
actual quadratic identities and original lattice, not from this enumeration.
