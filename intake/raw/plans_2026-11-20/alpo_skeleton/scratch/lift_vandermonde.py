# Quick test (scratch, not a receipt): the integer-point Vandermonde as lifted rows (Lift.LiftAux).
# Rows v_i = (1, i, i^2, ..., i^(N-1)), i = 1..N. Measures (1) log|det V| = sum_{d<N} (N-d) log d (exact formula),
# (2) the Hadamard bound sum_i log ||v_i||, (3) the near-orthogonality margin min_i (G_ii - sum_{j!=i} |G_ij|) / G_ii
# of the Gram matrix G = V V^T (LiftAux.nearOrth needs it > 0), with exact integers.
import math
def run(N):
    logdet = sum((N - d) * math.log(d) for d in range(1, N))
    rows = [[i ** k for k in range(N)] for i in range(1, N + 1)]
    lognorm = [0.5 * math.log(sum(a * a for a in r)) for r in rows]
    G = [[sum(a * b for a, b in zip(rows[i], rows[j])) for j in range(N)] for i in range(N)]
    margin = min((G[i][i] - sum(abs(G[i][j]) for j in range(N) if j != i)) / G[i][i] for i in range(N))
    return logdet, sum(lognorm), margin
print("N  log|det V|  Hadamard sum log||v_i||  loss  loss/(N^2 log N)  Gram margin (needs > 0)")
for N in [5, 10, 20, 40, 80]:
    ld, hs, mg = run(N)
    print(N, round(ld, 2), round(hs, 2), round(hs - ld, 2), round((hs - ld) / (N * N * math.log(N)), 4), round(mg, 4))
