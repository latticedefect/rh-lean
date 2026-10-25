"""
13_four_force_spectral_block.sage
=================================
Spectral invariants of the Hecke operator B_q = T_q on BrandtModule(167)
for all primes q <= 30. Tests whether q in {2,3,5,7} (the four forces) form a
distinct framework-integer block that q >= 11 leaves.

Per q: Perron (q+1), sigma_1 = Tr(B_q), sigma_2 = Tr(B_q^2),
orbit-a restriction trace Tr(a_q), Hashimoto discriminant Delta_q = Tr(a_q)^2 - 4q,
cos^2(theta_q) = Tr(a_q)^2 / (4q), Krein signature (n_+, n_-, n_0).

Date: 2026-06-30
"""

import json, os

OUT = "/Users/tbids/Projects/New Physics/thesis_final/05_brandt_hamiltonian/sage/_out"
os.makedirs(OUT, exist_ok=True)

FW = {1:"1", 2:"s1b", 3:"n_c", 4:"sigma1", 5:"S", 6:"Z_B", 7:"b", 8:"rankE8",
      9:"hvF4", 10:"moddeg", 11:"beta0", 12:"Z_A", 13:"N+", 14:"dimG2",
      15:"H167", 16:"sigma1^2", 17:"H197", 18:"hE7", 19:"m6", 20:"s1*S=NB2",
      23:"H263", 24:"2Z_A", 26:"2N+", 29:"H349", 30:"hE8", 34:"sigma3",
      48:"PhiF4", 50:"sigma2", 56:"E7fund", 72:"as^-2", 144:"Z_A^2"}
def lab(n):
    n = int(n)
    return FW.get(n, FW.get(-n, "") and "-"+FW[-n] or "")

p = 167
M = BrandtModule(p)
H = M.dimension()
I = identity_matrix(QQ, H)
B2 = matrix(QQ, M.hecke_matrix(2))

# orbit-a (golden) right-eigenspace: kernel of B2^2 + B2 - I (roots of T^2+T-1)
Va = (B2*B2 + B2 - I).right_kernel()
assert Va.dimension() == 2, "orbit-a eigenspace not 2-dimensional"
abasis = Va.basis()

txt = os.path.join(OUT, "13_four_force_spectral_block.txt")
fh = open(txt, "w")
def emit(s):
    print(s); fh.write(s + "\n"); fh.flush()

emit("# B_q = T_q on BrandtModule(167), primes q <= 30")
emit("# q  q+1  sig1  sig2  Tr(a_q)  |Delta|  cos2=Tr^2/4q  (n+,n-,n0) idx   force?   labels")

rows = []
forces = {2:"EM", 3:"YM", 5:"weak", 7:"gravity"}
for q in prime_range(2, 31):
    Bq = matrix(QQ, M.hecke_matrix(q))
    s1 = ZZ(Bq.trace())
    s2 = ZZ((Bq * Bq).trace())
    # restrict Bq to the (Hecke-invariant) orbit-a eigenspace
    R = matrix(QQ, [Va.coordinate_vector(Bq * b) for b in abasis]).transpose()
    tr_aq = ZZ(R.trace())
    disc = tr_aq**2 - 4*q
    absdisc = ZZ(abs(disc))
    cos2_num = ZZ(tr_aq**2)
    cos2_den = ZZ(4*q)
    # Krein signature: Brandt eigenvalues are real; use CDF, take real parts
    eigs_c = Bq.change_ring(CDF).eigenvalues()
    max_imag = max(abs(e.imag()) for e in eigs_c)
    eigs = sorted(e.real() for e in eigs_c)
    tol = 1e-7
    npos = sum(1 for e in eigs if e > tol)
    nneg = sum(1 for e in eigs if e < -tol)
    nzero = H - npos - nneg
    idx = npos - nneg
    force = forces.get(int(q), "")
    labels = "s1=%s s2=%s |D|=%s" % (lab(s1), lab(s2), lab(absdisc))
    emit("%4d %4d %5d %6d %8d %8d %8s %s(%d,%d,%d) %+3d  %-8s %s"
         % (q, q+1, s1, s2, tr_aq, absdisc, "%d/%d" % (cos2_num, cos2_den),
            "", npos, nneg, nzero, idx, force, labels))
    rows.append(dict(q=int(q), perron=int(q+1), sig1=int(s1), sig2=int(s2),
                     tr_aq=int(tr_aq), disc=int(disc), absdisc=int(absdisc),
                     cos2_num=int(cos2_num), cos2_den=int(cos2_den),
                     n_plus=int(npos), n_minus=int(nneg), n_zero=int(nzero),
                     idx=int(idx), max_imag=float(max_imag), force=force))

fh.close()
with open(os.path.join(OUT, "13_four_force_spectral_block.json"), "w") as jf:
    json.dump(rows, jf, indent=2)
print("\nsaved:", txt)
