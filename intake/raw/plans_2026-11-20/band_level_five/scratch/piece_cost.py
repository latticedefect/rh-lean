"""Quick test (not a receipt): the cost of the block's tau-part at x = 5, T = 560, J = 625, three ways, with the model that
matched level 4 (cost.out). X_ik = int_0^T c_i(tau) c_k(tau) l(tau) dtau, c_i = int P_2i(u) cos(a tau u) du.
(1) global Taylor in tau (the level-4 design): X = (KA) H (KA)^T, rank N; precision P ~ e^{2 T a}.
(2) the same with the two crude constants replaced: the Taylor remainder by Cauchy-Schwarz (||P_2i||^2 = 2/(4i+1), no
    sum_j |legC_ij|) and int|l| <= sqrt(T int l^2) (exact from the pieces) for T sup|l|.
(3) per piece in tau: on each piece a local Taylor of order M; X = sum_q G_q H_q G_q^T, total rank Q M.
Kernel products ~ J N^2 + J^2 N for (1), (2); Q (J M^2 + J^2 M) for (3)."""
from math import log, lgamma, sqrt
L10 = log(10)
x, T, J = 5, 560, 625
a = log(x) / 2; Ta = T * a
lKA = Ta                          # sum_n |Khat| ~ e^{Ta}
def N_for(extra):                 # smallest N with (Ta)^{2N}/(2N)! * e^{extra} < 1e-20
    return next(n for n in range(10, 20000) if 2 * n * log(Ta) - lgamma(2 * n + 1) + extra < -20 * L10)
N1 = N_for(J * log(3 + 2 * 2 ** .5) + lKA + log(T) + T * log(x))     # LA, KA, T sup with sup ~ e^{T log x}
N2 = N_for(lKA + log(sqrt(T * T * 9)))                                # Cauchy-Schwarz, int|l| <= sqrt(T * T * 3^2)
PW = int(2 * lKA / log(2) + 130)
for name, N in (("(1) global, as built", N1), ("(2) global, two constants sharpened", N2)):
    prod = J * N * N + J * J * N
    MB_km, MB_y = J * N * (PW + lKA / log(2)) / 3.32 / 1e6, J * N * (2 * PW + lKA / log(2)) / 3.32 / 1e6
    print(f"{name}: N = {N}, P = 2^{PW}, {prod / 1e9:.2f}e9 products, Km {MB_km:.0f} MB + Y {MB_y:.0f} MB of tables")
for ah, M in ((2, 40), (4, 60), (8, 90)):
    Q = int(Ta / ah) + 1
    prod = Q * (J * M * M + J * J * M)
    print(f"(3) per piece, a*h = {ah}, M = {M}: Q = {Q} pieces, total rank {Q * M}, {prod / 1e9:.2f}e9 products (small numbers)")
print(f"for scale: the band-limited content of c_i on [0, T] is ~ 2 T a / pi = {2 * Ta / 3.14159:.0f} functions")
