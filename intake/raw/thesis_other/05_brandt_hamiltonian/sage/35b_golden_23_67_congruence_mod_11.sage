"""
35b_golden_23_67_congruence_mod_11.sage — 2026-09-07. Receipt 35 found one nontrivial pair among the golden forms: (23, 67) with
congruence ideal of norm 11 for q <= 100. Here: q <= 500; the prime of Z[phi] above 11 that divides every a_q(f_23) - a_q(f_67);
the residual eigenvalues mod that prime; and the same test for the Galois conjugate of f_67 (the other prime above 11).
Outputs: _out/35b_*.txt / .json
"""
import json, os
os.makedirs('_out', exist_ok=True)
out = open('_out/35b_golden_23_67_congruence_mod_11.txt', 'w'); J = {}
def P(*a):
    s = ' '.join(str(x) for x in a); print(s); out.write(s + '\n'); out.flush()
K.<phi> = NumberField(x^2 - x - 1); OK = K.ring_of_integers(); sig = K.hom([1 - phi])
def golden_aq(p, qs):
    BM = BrandtModule(p); B2 = BM.hecke_matrix(2).change_ring(K)
    ker = (B2 - (phi - 1)).right_kernel(); assert ker.dimension() == 1
    v = ker.basis()[0]; i0 = next(i for i in range(len(v)) if v[i] != 0)
    return {q: (BM.hecke_matrix(q).change_ring(K)*v)[i0]/v[i0] for q in qs if q != p}
qs = [q for q in prime_range(3, 501)]
a23 = golden_aq(23, qs); a67 = golden_aq(67, qs)
common = [q for q in qs if q not in (23, 67)]
diffs = [a23[q] - a67[q] for q in common]
I = OK.ideal(diffs); P('q <= 500:', len(common), 'primes; congruence ideal norm', I.norm(), '; factorisation', I.factor())
J['norm'] = int(I.norm()); J['ideal'] = str(I.factor())
diffs2 = [a23[q] - sig(a67[q]) for q in common]
I2 = OK.ideal(diffs2); P('against the Galois conjugate of f_67: ideal norm', I2.norm(), ';', I2.factor())
P('11 in Z[phi]:', OK.ideal(11).factor())
# residual eigenvalues mod the prime
Pr = [f for f, e in I.factor()][0] if I.norm() > 1 else None
if Pr is not None:
    F = OK.residue_field(Pr); P('residue field of the congruence prime:', F, ' size', F.order())
    P('a_q mod P for q = 3..47:  q: f_23 | f_67')
    for q in common[:14]:
        P(f'   {q:3d}: {F(a23[q])} | {F(a67[q])}')
    J['residual'] = {str(q): [str(F(a23[q])), str(F(a67[q]))] for q in common[:40]}
# the other golden pairs' minimum sanity: how many q agree exactly
P('exact equalities a_q(f_23) = a_q(f_67), q <= 500:', sum(1 for d in diffs if d == 0))
json.dump(J, open('_out/35b_golden_23_67_congruence_mod_11.json', 'w'), indent=1); out.close()
