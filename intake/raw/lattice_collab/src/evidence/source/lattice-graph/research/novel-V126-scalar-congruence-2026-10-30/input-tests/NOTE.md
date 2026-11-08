# Additional-input and residue tests

Exact external discovery only. These scripts preserve prior releases and do
not repeat the29million-path scan. Tests use exact integer/rational CPU
arithmetic, not statistical inference.

`probe.py/json/log` applies28pair sums of the eight original lattice basis
vectors to the144full matrices in V124's retained certificate. Every matrix
passes. It also tests single normalized factors at all eight basis inputs:
16cached norm2 and18cached norm3 factors pass. Those survivors also pass the
28pair sums. These cache results are not canonical-shell completeness proofs
or a proof of integrality at every lattice input.

`mixed_mod2.py/json/log` instead works in the original lattice-coefficient
algebra modulo2. The integer multiplication table comes from the original
basis/star table, through `structure/residue2.json`. It checks both orders
for all256x-residues and256z-residues, retaining N(x)=0 and N(z)=1 modulo2.
The three quadratic residues Q,C,E of every output are tested on the eight
basis inputs and28pair sums. Every passing pair is independently tested on
all256input residues. These are finite exact checks, not Lean theorems.

For each order240pairs pass both tests:176have even trace and64odd trace.
The zero x-class accounts for120even cases; removing it leaves56even and64odd.
Thus the all-input dyadic condition still permits odd trace. Basis-only and
full-input dyadic predicates happen to coincide on these pairs; the stronger
test adds no exclusion. Do not substitute either for the full coprime6 condition.

A useful exact residue identity survives: for all120passing pairs with
nonzero x-class, in either order, the trace parity equals original lattice
coefficient1 of z. In the saved frame this coefficient controls whether all
frame coordinates are integers or all are half-integers. Forward order has
one nonzero x-class per odd-norm z-class; reverse order always has x=e7.
These finite identities and their intended-object lifting still need Lean.

The new outer-factor extraction and norm-form congruences are separately
formalized in this run. Their proofs do not assume any of these calculations.
The structural paper route using these residue facts is in `../structure/NOTE.md`.
