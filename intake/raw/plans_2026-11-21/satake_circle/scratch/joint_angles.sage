# Quick test (Tom 2026-11-21: "if you look at the circle and satake angles the more prime you put on the circle it needs to
# go up a level in pair and they exchange"). RH.PinnedReading reads a zeta zero gamma against a Brandt level one prime at a
# time: gamma*log q = +-theta_q + 2 pi k, i.e. cos(gamma log q) = lambda_q / (2 sqrt q) for a mass-zero Brandt eigenvector.
# Here: at prime level p, the best simultaneous fit over the cusp eigenforms of the Brandt module,
#   D_k(p) = min_f max_{i<=k} |lambda_{q_i}(f)/(2 sqrt q_i) - cos(gamma log q_i)|,   q_1..q_k = the first k primes != p,
# and the lowest level reaching D_k < eps, as k grows. Controls: a non-zero gamma (15.0, 20.0) in place of a zero.
import numpy as np
gammas = [('zero1', 14.134725141734693), ('zero2', 21.022039638771555), ('zero3', 25.010857580145688),
          ('ctrl15', 15.0), ('ctrl20', 20.0)]
Q = [2, 3, 5, 7, 11, 13, 17, 19]
levels = [p for p in prime_range(11, 1100)]
rng = np.random.default_rng(int(1))
data = {}
for p in levels:
    B = BrandtModule(p)
    qs = [q for q in Q + [23, 29] if q != p][:len(Q)]
    T = {q: np.array(B.hecke_matrix(q), dtype=float) for q in qs}
    A = sum(rng.normal() * T[q] for q in qs)
    w, V = np.linalg.eig(A)
    V = np.real_if_close(V)
    forms = []
    for j in range(V.shape[1]):
        v = V[:, j]; i = int(np.argmax(abs(v)))
        lam = {q: float(np.real((T[q] @ v)[i] / v[i])) for q in qs}
        if abs(lam[qs[0]] - (qs[0] + 1)) < 1e-6: continue   # the Eisenstein (photon) vector
        forms.append([lam[q] / (2 * np.sqrt(float(q))) for q in qs])
    data[p] = (qs, np.array(forms))
print('levels', levels[0], '..', levels[-1], ' count', len(levels), ' max dim', max(len(f) for _, f in data.values()))
for name, g in gammas:
    print('==', name, g)
    for k in range(1, len(Q) + 1):
        best = []
        for p in levels:
            qs, F = data[p]
            if len(F) == 0: best.append(9); continue
            tgt = np.array([np.cos(g * np.log(float(q))) for q in qs[:k]])
            best.append(float(np.min(np.max(np.abs(F[:, :k] - tgt), axis=1))))
        best = np.array(best)
        first = {eps: next((levels[i] for i in range(len(levels)) if best[i] < eps), None) for eps in (0.2, 0.1, 0.05)}
        print(f'  k={k}  first level with D_k<0.2: {first[0.2]}  <0.1: {first[0.1]}  <0.05: {first[0.05]}  '
              f'best D_k over all levels {best.min():.4f} at p={levels[int(best.argmin())]}')
