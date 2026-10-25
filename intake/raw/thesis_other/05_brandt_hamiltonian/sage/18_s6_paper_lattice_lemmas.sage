"""
18_s6_paper_lattice_lemmas.sage — 2026-08-23

Integer linear algebra of Refs/_inbox/s6.pdf ("A compact complex threefold fibred
by tori over the projective line, and the six-sphere"), §2 and Appendix A, checked
on the printed matrices. V = Z^4 with basis (gamma, u, w, delta) = (e0, e1, e2, e3);
matrices act on column vectors; Lambda = V^* with the dual basis.

Checks: orders and determinants of T1, T2; T0 = (T1 T2)^-1 = I + N, N^2 = 0,
ker N = im N = <gamma, u>; dual matrices A_j = (T_j^-1)^t, M0 = (T0^-1)^t,
A1 A2 M0 = I, gamma o A_j = gamma; Lambda_tor = ker(M0 - I) = im(M0 - I) = <w^, d^>;
the induced B0 on Lambda/Lambda_tor and its determinant; fixed lattices
Lambda^{A_j}; the space of G-invariant alternating forms on V, the generator Q0,
and b(x,y) = Q0(x, N y) on V / ker N; Smith form of [T1 - I | T2 - I]; coinvariants;
invariants of T0 on the exterior powers; the wedge-pairing Gram matrices of
(Lambda^2 V)^{T_j}; H1(S_j) relation vectors; the fixed-point criterion of Prop 5.6
for the twist vectors; the value of 12 l0 - 4 l1 - 3 l2 at (0,1,-1) and (0,1,1).

Output: _out/18_s6_paper_lattice_lemmas.{txt,json}
"""
import json, os
from itertools import combinations

here = os.path.dirname(os.path.abspath(__file__))
outdir = os.path.join(here, "_out")
os.makedirs(outdir, exist_ok=True)
base = os.path.join(outdir, "18_s6_paper_lattice_lemmas")

I4 = identity_matrix(ZZ, 4)
T1 = matrix(ZZ, [[1, 0, -6, 2], [0, -1, 1, 1], [0, -1, 0, 1], [0, 0, 0, 1]])
T2 = matrix(ZZ, [[1, 6, 0, -3], [0, 0, -1, 1], [0, 1, 0, 0], [0, 0, 0, 1]])
gamma, u, w, delta = [vector(ZZ, r) for r in I4.rows()]

R = {}
R["T1_order"] = int(min(k for k in range(1, 13) if T1**k == I4))
R["T2_order"] = int(min(k for k in range(1, 13) if T2**k == I4))
R["det_T1"], R["det_T2"] = int(T1.det()), int(T2.det())
R["T1_images"] = {"gamma": list(T1 * gamma), "u": list(T1 * u), "w": list(T1 * w), "delta": list(T1 * delta)}
R["T2_images"] = {"gamma": list(T2 * gamma), "u": list(T2 * u), "w": list(T2 * w), "delta": list(T2 * delta)}
T0 = (T1 * T2).inverse().change_ring(ZZ)
N = T0 - I4
R["T0"] = [list(r) for r in T0.rows()]
R["N_squared_zero"] = bool(N**2 == 0)
R["N_images"] = {"gamma": list(N * gamma), "u": list(N * u), "w": list(N * w), "delta": list(N * delta)}
kerN = N.right_kernel()
imN = N.column_space()
R["ker_N_basis"] = [list(v) for v in kerN.basis()]
R["im_N_basis"] = [list(v) for v in imN.basis()]
R["ker_N_eq_im_N_eq_span_gamma_u"] = bool(kerN == imN and sorted(map(tuple, kerN.basis())) == sorted([tuple(gamma), tuple(u)]))
R["T1T2T0_is_identity"] = bool(T1 * T2 * T0 == I4)

A1 = (T1.inverse()).transpose().change_ring(ZZ)
A2 = (T2.inverse()).transpose().change_ring(ZZ)
M0 = (T0.inverse()).transpose().change_ring(ZZ)
R["A1"] = [list(r) for r in A1.rows()]
R["A2"] = [list(r) for r in A2.rows()]
R["M0"] = [list(r) for r in M0.rows()]
R["M0_eq_I_minus_Nt"] = bool(M0 == I4 - N.transpose())
R["A1A2M0_is_identity"] = bool(A1 * A2 * M0 == I4)
gam_fn = vector(ZZ, [1, 0, 0, 0])   # the functional gamma in dual coordinates
R["gamma_o_A1_eq_gamma"] = bool(gam_fn * A1 == gam_fn)
R["gamma_o_A2_eq_gamma"] = bool(gam_fn * A2 == gam_fn)

Ltor_ker = (M0 - I4).right_kernel()
Ltor_im = (M0 - I4).column_space()
R["Lambda_tor_ker_basis"] = [list(v) for v in Ltor_ker.basis()]
R["Lambda_tor_im_basis"] = [list(v) for v in Ltor_im.basis()]
R["Lambda_tor_ker_eq_im"] = bool(Ltor_ker == Ltor_im)
# B0: (M0 - I) on classes of gamma^ = (1,0,0,0), u^ = (0,1,0,0), expressed in (w^, d^) = coordinates 2,3
img_g = (M0 - I4) * vector(ZZ, [1, 0, 0, 0]); img_u = (M0 - I4) * vector(ZZ, [0, 1, 0, 0])
B0 = matrix(ZZ, [[img_g[2], img_u[2]], [img_g[3], img_u[3]]])
R["B0_matrix_in_(w^,d^)_coords"] = [list(r) for r in B0.rows()]
R["det_B0"] = int(B0.det())

eps = vector(ZZ, [1, 2, -4, 0]); epsp = vector(ZZ, [1, 3, -3, 0]); dhat = vector(ZZ, [0, 0, 0, 1])
fixA1 = (A1 - I4).right_kernel(); fixA2 = (A2 - I4).right_kernel()
R["Lambda_A1_basis"] = [list(v) for v in fixA1.basis()]
R["Lambda_A2_basis"] = [list(v) for v in fixA2.basis()]
R["eps_in_Lambda_A1"] = bool(eps in fixA1); R["dhat_in_Lambda_A1"] = bool(dhat in fixA1)
R["epsp_in_Lambda_A2"] = bool(epsp in fixA2); R["dhat_in_Lambda_A2"] = bool(dhat in fixA2)
R["rank_Lambda_A1"], R["rank_Lambda_A2"] = int(fixA1.rank()), int(fixA2.rank())
R["gamma(eps)"], R["gamma(epsp)"] = int(eps[0]), int(epsp[0])
common = fixA1.intersection(fixA2)
R["Lambda_G_basis"] = [list(v) for v in common.basis()]

# invariant alternating forms: Q antisymmetric with T^t Q T = Q for T = T1, T2
pairs = list(combinations(range(4), 2))
rows = []
for T in (T1, T2):
    for (i, j) in pairs:
        # coefficient of q_{ab} in (T^t Q T)_{ij} - Q_{ij}, with Q = sum q_ab (E_ab - E_ba)
        row = []
        for (a, b) in pairs:
            Eab = matrix(ZZ, 4, 4); Eab[a, b] = 1; Eab[b, a] = -1
            row.append((T.transpose() * Eab * T - Eab)[i, j])
        rows.append(row)
Msys = matrix(ZZ, rows)
sol = Msys.right_kernel()
R["invariant_alternating_forms_rank"] = int(sol.rank())
q = sol.basis()[0]
Q0 = matrix(ZZ, 4, 4)
for (a, b), val in zip(pairs, q):
    Q0[a, b] = val; Q0[b, a] = -val
if Q0[0, 3] < 0:
    Q0 = -Q0
R["Q0"] = [list(r) for r in Q0.rows()]
R["Q0(gamma,delta)"], R["Q0(u,w)"] = int(gamma * Q0 * delta), int(u * Q0 * w)
R["Q0_other_pairs"] = {"(g,u)": int(gamma * Q0 * u), "(g,w)": int(gamma * Q0 * w), "(u,d)": int(u * Q0 * delta), "(w,d)": int(w * Q0 * delta)}
R["Q0_invariant_T1"] = bool(T1.transpose() * Q0 * T1 == Q0); R["Q0_invariant_T2"] = bool(T2.transpose() * Q0 * T2 == Q0)
bmat = Q0 * N
R["b_symmetric"] = bool(bmat == bmat.transpose())
R["b_Gram_on_(w,delta)"] = [[int(w * bmat * w), int(w * bmat * delta)], [int(delta * bmat * w), int(delta * bmat * delta)]]
R["b_vanishes_on_kerN"] = bool(all(int(x * bmat * y) == 0 for x in (gamma, u) for y in (gamma, u, w, delta)))
R["b_det"] = int(matrix(ZZ, R["b_Gram_on_(w,delta)"]).det())

Smith = block_matrix(ZZ, [[T1 - I4, T2 - I4]]).smith_form()[0]
R["smith_form_[T1-I|T2-I]"] = [int(Smith[i, i]) for i in range(4)]
SmithL = block_matrix(ZZ, [[A1 - I4, A2 - I4]]).smith_form()[0]
R["smith_form_[A1-I|A2-I]"] = [int(SmithL[i, i]) for i in range(4)]

def ext_power_matrix(T, k):
    idx = list(combinations(range(4), k))
    return matrix(ZZ, [[T.matrix_from_rows_and_columns(list(r), list(c)).det() for c in idx] for r in idx]), idx
inv_ranks = {}
for k in (1, 2, 3):
    Tk, idx = ext_power_matrix(T0, k)
    inv_ranks[str(k)] = int((Tk - identity_matrix(ZZ, len(idx))).right_kernel().rank())
R["rank_(Lambda^q V)^{T0}_q=1,2,3"] = inv_ranks
# wedge pairing on Lambda^2 V: (e_i ^ e_j) ^ (e_k ^ e_l) = sign * e0^e1^e2^e3
idx2 = list(combinations(range(4), 2))
def wedge_sign(p, r):
    if set(p) & set(r):
        return 0
    perm = list(p) + list(r)
    return Permutation([x + 1 for x in perm]).sign()
Wpair = matrix(ZZ, [[wedge_sign(p, r) for r in idx2] for p in idx2])
grams = {}
for name, T in (("T1", T1), ("T2", T2)):
    T2k, _ = ext_power_matrix(T, 2)
    K = (T2k - identity_matrix(ZZ, 6)).right_kernel()
    Bm = matrix(ZZ, [list(v) for v in K.basis()])
    G = Bm * Wpair * Bm.transpose()
    grams[name] = {"rank": int(K.rank()), "Gram": [list(r) for r in G.rows()], "det": int(G.det())}
R["wedge_Gram_(Lambda^2V)^{T_j}"] = grams
# also the T0-invariant Lambda^2 lattice as in Prop 7.12: rank 4 (computed above)

psi1 = vector(ZZ, [0, 2, 1, 3]); psi2 = vector(ZZ, [0, 1, 1, 2])   # psi_1 = 2u + w + 3 delta, psi_2 = u + w + 2 delta (as elements of V)
def fixed_space(T):
    return (T - I4).right_kernel()
R["V^T1_basis"] = [list(v) for v in fixed_space(T1).basis()]
R["V^T2_basis"] = [list(v) for v in fixed_space(T2).basis()]
R["V^T2^2_basis"] = [list(v) for v in fixed_space(T2**2).basis()]
R["psi1_in_V^T1"] = bool(psi1 in fixed_space(T1)); R["psi2_in_V^T2"] = bool(psi2 in fixed_space(T2))
v1 = eps; v2 = -epsp
rel1 = [int(v1 * gamma), int(v1 * psi1), -3]; rel2 = [int(v2 * gamma), int(v2 * psi2), -4]
R["H1(S1)_relation_(gamma(v),psi1(v),-m1)"] = rel1; R["H1(S2)_relation"] = rel2
R["H1(S1)_torsion_free"] = bool(gcd(rel1) == 1); R["H1(S2)_torsion_free"] = bool(gcd(rel2) == 1)
# Prop 5.6 fixed-point criterion: (g^log)^k has a fixed point iff phi(k v / m) in Z for all phi in V^{T^k}
def has_fixed_point(T, m, v, k):
    Fk = fixed_space(T**k)
    return all(((k * (phi * v)) % m) == 0 for phi in Fk.basis())
R["free_action_j1_v1"] = bool(not any(has_fixed_point(T1, 3, v1, k) for k in (1, 2)))
R["free_action_j2_v2"] = bool(not any(has_fixed_point(T2, 4, v2, k) for k in (1, 2, 3)))
R["free_action_j2_plus_epsp"] = bool(not any(has_fixed_point(T2, 4, epsp, k) for k in (1, 2, 3)))
R["nonfree_examples"] = {"j1_v=3*eps": bool(any(has_fixed_point(T1, 3, 3 * eps, k) for k in (1, 2))),
                         "j2_v=2*epsp": bool(any(has_fixed_point(T2, 4, 2 * epsp, k) for k in (1, 2, 3)))}
def p_of(l0, l1, l2):
    return 12 * l0 - 4 * l1 - 3 * l2
R["p_(0,1,-1)"], R["p_(0,1,1)"] = int(p_of(0, 1, -1)), int(p_of(0, 1, 1))

with open(base + ".json", "w") as fh:
    json.dump(R, fh, indent=1, default=str)
lines = ["18_s6_paper_lattice_lemmas — 2026-08-23", ""]
for k, v in R.items():
    lines.append("%-45s %s" % (k, v))
txt = "\n".join(lines)
with open(base + ".txt", "w") as fh:
    fh.write(txt + "\n")
print(txt)
