# pl_rows.sage p NMAX OUTDIR : the photon (trivial-character) CM row S0(n) = sum_{a,b} theta_{ab}(n) of the Brandt level p, the
# three CM(-108) cells found exactly as positive_chase/pB_rows.sage. Gate: S0(n)/6 = coefficients of
# zeta_K(s)(1 + 2 4^-s)(1 - 3^-s + 3 9^-s) for n < N0 = p//108 + 1 (brandt_rows step 1). Writes OUTDIR/rows0_<p>.npz.
import sys, time
import numpy as np
p = int(sys.argv[1]); NMAX = int(sys.argv[2]); OUT = sys.argv[3]
t0 = time.time()
Br = BrandtModule(p); Lid = Br.right_ideals(); H = len(Lid); orders = [I.left_order() for I in Lid]
cells = []
for i in range(H):
    O = orders[i]; b = O.basis()
    Q = QuadraticForm(ZZ, matrix(ZZ, 4, 4, lambda r, s: (b[r] * b[s].conjugate()).reduced_trace()))
    sv = Q.short_vector_list_up_to_length(37)
    for v in sv[36]:
        x = sum(ZZ(v[k]) * b[k] for k in range(4))
        if x.reduced_trace() == -6 and not any((x / d) in O for d in [2, 3]):
            cells.append(i); break
assert len(cells) == 3, cells
S0 = np.zeros(NMAX + 1, dtype=np.int64)
for a in range(3):
    for b in range(3):
        t = Lid[cells[a]].multiply_by_conjugate(Lid[cells[b]]).theta_series_vector(NMAX + 1)
        S0 += np.array([int(x) for x in t[:NMAX + 1]], dtype=np.int64)
N0 = p // 108 + 1
def r(m): return sum(kronecker_symbol(-3, d) for d in divisors(m))
h = {1: 1, 3: -1, 9: 3, 4: 2, 12: -2, 36: 6}
e0 = [0] + [sum(c * r(n // m) for m, c in h.items() if n % m == 0) for n in range(1, N0 + 1)]
gate = all(S0[n] == 6 * e0[n] for n in range(1, N0))
print("p=%d H=%d cells=%s N0=%d gate(n<N0)=%s S0(N0)-6e0(N0)=%d  %.1fs" % (p, H, cells, N0, gate, S0[N0] - 6 * e0[N0], time.time() - t0))
assert gate
np.savez_compressed(OUT + "/rows0_%d.npz" % p, S0=S0, NMAX=NMAX, N0=N0, H=H)
