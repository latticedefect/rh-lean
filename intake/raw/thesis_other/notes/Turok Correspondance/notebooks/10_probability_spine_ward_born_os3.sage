# 10_probability_spine_ward_born_os3.sage  (2026-09-03)
# Re-verifies write-up §2c on the operator (thesis receipts 11_qm_brandt_arithmetic/sage/21, 50):
# row sums B_2(p) 1 = (q+1) 1 at p in {167, 197, 263, 349}; P = B/(q+1) stochastic (entries >= 0,
# rows sum to 1); reflection positivity P_s^{2k} = (P_s^k)^T P_s^k psd for the weight-symmetrised
# P_s (k = 1, 2, 3) and the failure of symmetry for raw P; Born normalisation sum_j |<j|U|i>|^2 = 1
# for U = exp(-iSt); the magic-angle identities sec^2 = q+1, cot^2 = 1/q, cos^2 = 1/(q+1) at
# q = 2, 3, 5, 7 and the values 1/4, 1/12 at q = 3, 11.  Numbers only.
from sage.all import *
import numpy as np

def weights(T):
    n = T.nrows(); w = [None]*n; w[0] = QQ(1); ch = True
    while ch:
        ch = False
        for i in range(n):
            if w[i] is None: continue
            for j in range(n):
                if w[j] is None and T[i,j] != 0 and T[j,i] != 0:
                    w[j] = w[i]*T[j,i]/T[i,j]; ch = True
    m = min(w); return [a/m for a in w]

for p in [167, 197, 263, 349]:
    B = BrandtModule(p); T = B.hecke_matrix(2); n = T.nrows()
    rows = set(sum(T[i,j] for j in range(n)) for i in range(n))
    cols = set(sum(T[i,j] for i in range(n)) for j in range(n))
    nonneg = all(T[i,j] >= 0 for i in range(n) for j in range(n))
    P = T/3
    w = weights(T); wn = np.array([float(a) for a in w]); Bn = np.array(T, dtype=float)
    S = np.diag(1/np.sqrt(wn)) @ Bn @ np.diag(np.sqrt(wn)); S = (S + S.T)/2
    Ps = S/3; Pr = Bn/3
    psd = []
    for k in (1, 2, 3):
        M = np.linalg.matrix_power(Ps, 2*k); M = (M + M.T)/2
        psd.append(float(np.min(np.linalg.eigvalsh(M))))
    raw_sym = float(np.max(np.abs(Pr - Pr.T)))
    # the OS-3 form: is P^{2k} a Gram matrix (P^k)^T P^k ?  exact for symmetric P_s, fails for raw P
    gram_defect_sym = [float(np.max(np.abs(np.linalg.matrix_power(Ps, k).T @ np.linalg.matrix_power(Ps, k) - np.linalg.matrix_power(Ps, 2*k)))) for k in (1,2,3)]
    gram_defect_raw = [float(np.max(np.abs(np.linalg.matrix_power(Pr, k).T @ np.linalg.matrix_power(Pr, k) - np.linalg.matrix_power(Pr, 2*k)))) for k in (1,2,3)]
    raw_min = [float(np.min(np.linalg.eigvalsh((lambda M: (M + M.T)/2)(np.linalg.matrix_power(Pr, 2*k))))) for k in (1,2,3)]
    ev, V = np.linalg.eigh(S); t = 0.9
    Ut = V @ np.diag(np.exp(-1j*ev*t)) @ V.T
    born = np.sum(np.abs(Ut)**2, axis=0)
    print("p = %d: row sums %s ; column sums %s ; entries >= 0: %s ; P stochastic: %s" % (
        p, sorted(rows), sorted(cols), nonneg, rows == {3} and nonneg))
    print("   weight-symmetrised P_s: min eig of P_s^{2k}, k=1,2,3 = %s (psd: %s)" % (
        ["%.3e" % v for v in psd], all(v > -1e-12 for v in psd)))
    print("   Gram-form defect ||(P^k)^T P^k - P^{2k}||: symmetrised %s ; raw %s" % (["%.1e" % v for v in gram_defect_sym], ["%.3f" % v for v in gram_defect_raw]))
    print("   raw P: symmetry defect %.3f ; min eig of the symmetric part of P^{2k} = %s" % (raw_sym, ["%.3e" % v for v in raw_min]))
    print("   Born: max |sum_j |<j|U|i>|^2 - 1| = %.2e" % float(np.max(np.abs(born - 1))))

print()
print("magic angle theta = arctan(sqrt q):")
for q in [2, 3, 5, 7, 11]:
    th = atan(sqrt(q))
    print("  q = %2d: sec^2 = %s = q+1 ; cot^2 = %s = 1/q ; cos^2 = %s = 1/(q+1)" % (
        q, (1/cos(th)**2).simplify_full(), (1/tan(th)**2).simplify_full(), (cos(th)**2).simplify_full()))
print("  cos^2 at q = 3:", 1/QQ(4), " at q = 11:", 1/QQ(12))
