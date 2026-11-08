# Preliminary V135 semantic review

Reviewer /root/v135_reviewer authored none of these mathematical sources.

Read all of Swap.lean, LatticeSlice.lean and Arithmetic.lean and the complete
discovery argument. No semantic blocker found. Final PASS requires explicitly
communicated author freeze, independent fresh build, source and object equality,
and complete source/private/generated/upstream axiom coverage.

The swap uses B=M_a A_b and j=B(conj i), with the minus sign on output h.
All represented formulas retain the literal L_j L_i order. The normalization
requires nonzero b/i only where division must express a represented operator;
the generic ring numerator and norm identities include degeneracies. The
primitive lattice iff is stronger than the balanced intended application:
it needs gcd(s,t)=1, D>0 and primitive circle, but no balance or nonzero u.
Balance supplies the norm and the scoped even-shell theorem. That theorem
uses actual physicalVec_norm_shell n, never the scaled field-norm integer J.

The paper nonprimitive reduction, valuation/index and joint-primitivity
arguments are coherent. The four-coordinate gcd law is separately paper;
its norm-one and norm-625 witnesses do not alone prove minimality. Source
replay and independent reconstruction remain to be recorded.
