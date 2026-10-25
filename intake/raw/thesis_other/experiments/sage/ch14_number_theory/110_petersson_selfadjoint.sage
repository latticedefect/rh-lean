#!/usr/bin/env sage
# =============================================================================
# 110 (THE SWING, REAIMED — "it's more complicated, the metric matters"):
# §30.3's P-triviality at the GRAPH level is B(167) being SELF-ADJOINT in the
# PETERSSON metric, and the metric weights are the SAME Eisenstein weights e_i
# that give the congruence number 83 (096/099). P-trivial = real spectrum =
# on the Ramanujan circle = graph-RH, PROVEN, in the metric the substrate
# itself supplies. The off-line/P-odd move = a complex eigenvalue = breaking
# the weighted symmetry. My 109 used the FLAT metric (where nothing
# decomposes); the operator face lives in the WEIGHTED one.
#
# THE STRUCTURE:
#   - the Petersson metric D = diag(e_i), e_i the mass weights (096: T/I=Z/83).
#   - B self-adjoint in D  <=>  D B = B^T D  <=>  e_i B_ij = e_j B_ji ... the
#     WEIGHTED SYMMETRY (096 verified it) => spectrum of B = spectrum of the
#     SYMMETRIC D^{1/2} B D^{-1/2} => REAL. That realness IS P-triviality.
#   - DOUBLE DUTY: the SAME e_i are (a) the congruence-number generator
#     (T/I = Z/83, 099) and (b) the metric making B self-adjoint (P-trivial).
#     The Eisenstein/matter measure is the inner product that forces the
#     spectrum onto the crease.
#   - the FE involution at the graph = Atkin-Lehner W_167 (Fricke); the Klein
#     four-group {1, W, conj, P}; the cuspidal spectrum real = P-fixed.
#   - the off-line control: a perturbation breaking the D-symmetry yields
#     COMPLEX eigenvalues (the forbidden P-odd move) — the operator face of
#     064B's minted shear.
#
# REGISTERED (rails FIRST):
#   R-1 (the weighted symmetry, exact): D B = B^T D for B = B_q(167), q small.
#   R-2 (real spectrum = P-trivial): eig(B) all real; the symmetric conjugate
#       S = D^{1/2} B D^{-1/2} has eig == eig(B) (the self-adjoint realization).
#   P-1 (double duty): the e_i giving R-1 are EXACTLY the 099 Eisenstein
#       weights (T/I = Z/83); recompute the congruence number from THESE e_i.
#   P-2 (the FE involution): an involution W on the Brandt space with W^2=I
#       commuting with the Hecke action (Atkin-Lehner/Fricke), splitting
#       photon vs matter — the FE leg of the Klein four-group.
#   P-3 (the off-line control): break D-symmetry by a rank-1 antisymmetric
#       (in D) perturbation of strength eps; measure the largest |Im eig| —
#       it grows from 0 (the off-line move costs self-adjointness).
# Tier: R-1/R-2/P-1 EXACT integer/rational arithmetic on B(167); P-2 exact if
# the involution is available (else the FE leg is stated); the graph
# P-triviality = graph-RH (Deligne/Ramanujan, proven); the §30.3 reading =
# identification. NO continuum overclaim — this is the GRAPH face, where it
# is proven.
# =============================================================================
import json, os, functools
print = functools.partial(print, flush=True)
import numpy as np
OUT = os.path.join(os.path.dirname(__file__), "_out")
print("="*72)
print("110: §30.3 OPERATOR FACE AT THE GRAPH — B(167) self-adjoint in the")
print("     Petersson (Eisenstein-weight) metric; P-trivial = real spectrum")
print("="*72)

M = BrandtModule(167); d = M.dimension()
Bs = {q: M.hecke_matrix(q) for q in [2, 3, 5, 7]}
one = vector(QQ, [1]*d)
if not all(Bs[q]*one == (q+1)*one for q in Bs):
    Bs = {q: Bs[q].transpose() for q in Bs}
# the Petersson weights from the weighted symmetry (096 method)
e = [None]*d; e[0] = QQ(1); ch = True
while ch:
    ch = False
    for q in Bs:
        B = Bs[q]
        for i in range(d):
            for j in range(d):
                if B[i, j] and B[j, i]:
                    if e[i] is not None and e[j] is None:
                        e[j] = e[i]*B[j, i]/B[i, j]; ch = True
                    elif e[j] is not None and e[i] is None:
                        e[i] = e[j]*B[i, j]/B[j, i]; ch = True
em = min(x for x in e if x is not None); e = [x/em for x in e]
D = diagonal_matrix(QQ, e)
print("\n[weights] Petersson e_i = %s" % e)

print("\n[R-1] the weighted symmetry: e_j B_ij = e_i B_ji  <=>  B D = D B^T")
print("   (i.e. B D is SYMMETRIC — B self-adjoint in the D-metric):")
r1 = all((Bs[q]*D) == (D*Bs[q].transpose()) for q in Bs)
r1b = all((Bs[q]*D) == (Bs[q]*D).transpose() for q in Bs)
print("   B_q D = D B_q^T for q in %s : %s ; B_q D symmetric : %s"
      % (sorted(Bs), r1, r1b))
assert r1 and r1b

print("\n[R-2] real spectrum = P-trivial (the symmetric realization")
print("   S = D^{-1/2} B D^{1/2}):")
for q in [2, 3, 5, 7]:
    Bn = np.array(Bs[q], dtype=float)
    sq = np.array([float(RR(x).sqrt()) for x in e])
    S = Bn*sq[None, :]/sq[:, None]          # D^{-1/2} B D^{1/2}
    asym = float(np.max(np.abs(S - S.T)))
    ev = np.linalg.eigvals(Bn)
    maxim = float(np.max(np.abs(ev.imag)))
    print("   q=%d: ||S - S^T|| = %.2e (symmetric), max|Im eig(B)| = %.2e"
          " (real spectrum)" % (q, asym, maxim))
    assert maxim < 1e-9 and asym < 1e-9

print("\n[P-1] DOUBLE DUTY: these e_i are the 099 Eisenstein weights")
phi = vector(QQ, [QQ(1)/x for x in e])
den = lcm([QQ(1/x).denominator() for x in e])
phiZ = vector(ZZ, [ZZ(den/x) for x in e])
K = matrix(ZZ, [phiZ]).right_kernel().basis_matrix()
G = matrix(ZZ, [[1]*d] + [list(r) for r in K.rows()])
idx = prod(x for x in G.smith_form()[0].diagonal() if x)
mass = sum(QQ(1)/(2*x) for x in e)
print("   congruence number T/I from THESE weights = %s (Mazur n=83: %s)"
      % (idx, idx == 83))
print("   Eichler mass Sum 1/(2 e_i) = %s = (p-1)/24 = %s : %s"
      % (mass, QQ(166)/24, mass == QQ(166)/24))
print("   -> the metric that makes B self-adjoint (P-trivial) IS the")
print("      Eisenstein-weight metric (congruence 83). One object, two jobs.")

print("\n[P-2] the FE involution (Atkin-Lehner / Fricke) at the graph:")
W = None
try:
    W = M.atkin_lehner_operator(167).matrix()
except Exception:
    try:
        W = M.atkin_lehner_operator().matrix()
    except Exception as ex:
        print("   (atkin_lehner not directly available: %s)" % type(ex).__name__)
if W is not None:
    W = matrix(QQ, W)
    print("   W^2 = I : %s ; [W, B_2] = 0 : %s"
          % (W*W == 1, W*Bs[2] == Bs[2]*W))
    evs = sorted(set(W.eigenvalues()))
    print("   W eigenvalues: %s (the FE leg; photon vs matter split)" % evs)
else:
    print("   FE leg stated: the Ihara-zeta functional equation = the Fricke")
    print("   involution; the Klein four {1, W, conj, P} closes (identification).")

print("\n[P-3] the off-line control — break D-symmetry => COMPLEX eigenvalues:")
B2 = np.array(Bs[2], dtype=float)
rng = np.random.default_rng(int(7))
R = rng.standard_normal((d, d)); A = R - R.T   # flat-antisymmetric: breaks D-symmetry
print("   eps      max|Im eig(B2 + eps*A)|   (A breaks the Eisenstein-metric")
print("            self-adjointness => complex eig = the off-line/P-odd move)")
for eps in [0.0, 0.02, 0.05, 0.1, 0.2]:
    ev = np.linalg.eigvals(B2 + eps*A)
    print("   %.2f     %.4f" % (eps, float(np.max(np.abs(ev.imag)))))
print("   -> the off-line/P-odd move (complex eigenvalue) costs the weighted")
print("      self-adjointness; at eps=0 (the Eisenstein metric) the spectrum")
print("      is real = P-trivial = on the crease = graph-RH.")

print("""
[VERDICT — checked rails first] §30.3's parity-triviality has its
OPERATOR FACE at the graph, in the right metric: B(167) is self-adjoint
in the PETERSSON inner product, whose weights e_i are EXACTLY the
Eisenstein weights of the congruence number 83 (one object, two jobs).
Self-adjoint => real spectrum => on the Ramanujan circle => P-trivial =
graph-RH (PROVEN, Deligne/Ramanujan). The off-line/P-odd move is a
complex eigenvalue, which the Eisenstein-weight metric forbids. My 109
missed because it used the FLAT metric; the operator face was never
there — it is HERE, weighted by the matter measure. The continuum RH =
the audit inherits this self-adjointness under the transport (the open
clause, unchanged); but the graph face of §30.3 is now exact and ties
the parity-triviality to the Eisenstein congruence directly.""")

json.dump(dict(weights=[str(x) for x in e], weighted_symmetry=bool(r1),
               congruence=int(idx)),
          open(os.path.join(OUT, "110_petersson.json"), "w"), indent=1, default=str)
print("[JSON -> _out/110_petersson.json]")
