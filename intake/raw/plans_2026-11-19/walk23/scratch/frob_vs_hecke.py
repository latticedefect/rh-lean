"""Quick test (not a receipt): Grams that hold each power and its dual, at the 23 walk.

Tom, 2026-11-19: "I don't think you twisted the grams", "they are the same thing", "Yes, build them" (vectors that hold each
integer and its dual). twisted_gram.py: linear_gram's Fricke-twisted Gram is orthogonal to the η form; its vectors are Hecke
vectors B(n)P, whose Gram is the mean square of the L-series and sees the archimedean part, not the comb.

At the walk (B₂(23), the golden pair with α = √2 e^{±iθ}), two Grams on the lengths 0 … L:
  Frobenius  the graphs of the powers F^m paired with the transposes of the graphs of F^n: intersection numbers
             Γ_m · Γ_nᵗ = N_{|m−n|} (closed walks), the photon part 2^{|m−n|} + 1 taken off and the sign flipped (Hodge index):
             W[m, n] = −((N − photon)/2^{k/2}) with the zero-side sign, i.e. c(m − n) = Σ 2 cos((m − n)θ)  — the walk's Weil form;
  Hecke      the vectors T(2^m)P (the Brandt walk of length m on the cusp part), the Eichler Gram:
             H[m, n] = Σ_f a_f(2^m) a_f(2^n) / 2^{(m+n)/2} = Σ_f U_m(cos θ_f) U_n(cos θ_f), U the Chebyshev polynomial
             (T(2^m) = Σ_{i+j=m} F^i V^j: every power and its dual, symmetrised).
For each L: the distance d(W, cH) after the best scalar, the inertia of each, and whether each is the walk's form.
Run (repo root): sage -python intake/raw/plans_2026-11-19/walk23/scratch/frob_vs_hecke.py
"""
import numpy as np
from sage.all import BrandtModule, QQ, RealField

R = RealField(80)
B = BrandtModule(23).hecke_matrix(2).change_ring(QQ)
gold = [float(l) for l in B.charpoly().roots(ring=R, multiplicities=False) if abs(float(l) - 3) > 1e-9]
th = [np.arccos(l / (2 * np.sqrt(2))) for l in gold]


def U(k, x):
    a, b = 1.0, 2 * x
    if k == 0: return a
    for _ in range(k - 1): a, b = b, 2 * x * b - a
    return b


# closed walks from B₂ (as walk23.py): N_k = tr P_k(B₂)
P = [2 * np.eye(3), np.array(B, dtype=float)]
for k in range(2, 41): P.append(P[1] @ P[-1] - 2 * P[-2])
Nk = [np.trace(p) for p in P]
c = [(Nk[k] - 2 ** k - 1) / 2 ** (k / 2) for k in range(41)]
print('closed walks N_k:', [int(round(v)) for v in Nk[:10]], '; photon 2^k + 1 off, scaled: c(k) =', [round(v, 4) for v in c[:6]])
print('zero side 2cos(k theta) summed:', [round(sum(2 * np.cos(k * t) for t in th), 4) for k in range(6)])
for L in (2, 3, 4, 6, 8, 12):
    W = np.array([[c[abs(m - n)] for n in range(L + 1)] for m in range(L + 1)])
    H = np.array([[sum(U(m, np.cos(t)) * U(n, np.cos(t)) for t in th) for n in range(L + 1)] for m in range(L + 1)])
    s = float(np.sum(W * H) / np.sum(H * H))
    d = float(np.linalg.norm(W - s * H) / np.linalg.norm(W))
    iw = np.linalg.eigvalsh(W); ih = np.linalg.eigvalsh(H)
    print(f'L {L:2d}: d(Frobenius Gram = Weil form, best scalar times Hecke Gram) = {d:.3f} (scalar {s:+.3f});  '
          f'Weil form min eig {iw.min():+.2e}, rank {int(np.sum(iw > 1e-9))};  Hecke Gram min eig {ih.min():+.2e}, rank {int(np.sum(ih > 1e-9))}')
# the Hecke vector holds each power and its dual: U_m(cos θ) = Σ_{i=0}^{m} e^{i(m − 2i)θ}
t = th[0]; m = 5
print('U_5(cos theta) =', round(U(m, np.cos(t)), 10), ' = sum_i e^{i(5-2i)theta} =', round(sum(np.cos((m - 2 * i) * t) for i in range(m + 1)), 10))
