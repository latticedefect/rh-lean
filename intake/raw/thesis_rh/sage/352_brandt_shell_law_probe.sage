r"""
Which Brandt laws hold at the level of shell counts (2026-09-15).

T_n[i][j] = r_ij(n) / (2 w_j),  r_ij(n) = #{x in L_ij : Nrd(x) = n N(I_i) N(I_j)}.

Tests, for n and pairs (m,n) in range:
  (H) Hecke composition   T_m T_n = sum_{d | gcd(m,n)} d * T_{mn/d^2}
  (W) Ward / row sums     sum_j T_n[i][j] = sigma_1(n)
  (E) Eichler symmetry    w_j T_n[i][j] = w_i T_n[j][i]
  (C) commutation         T_m T_n = T_n T_m
"""
import json, os, time

NMAX = 24
OUT = os.path.join("_out", "352_brandt_shell_laws.jsonl")
os.makedirs("_out", exist_ok=True)

M = BrandtModule(167)
w = [ZZ(x) for x in M.order_weights()] if hasattr(M, "order_weights") else None
T = {}
t0 = time.time()
for n in range(1, NMAX + 1):
    if gcd(n, 167) != 1:
        continue
    T[n] = M.hecke_matrix(n)
print("built T_n for n <= %d in %.1fs; dim = %s" % (NMAX, time.time() - t0, T[1].nrows()))
print("weights:", w)

rows = []
def rec(**kw):
    rows.append(kw)

# (W) row sums
for n in sorted(T):
    got = set(sum(T[n][i][j] for j in range(T[n].ncols())) for i in range(T[n].nrows()))
    rec(law="ward", n=int(n), ok=bool(got == {sigma(n, 1)}), value=str(sorted(got)),
        expected=str(sigma(n, 1)))

# (E) symmetry, using the diagonal weights if available
if w is not None:
    for n in sorted(T):
        ok = all(w[j] * T[n][i][j] == w[i] * T[n][j][i]
                 for i in range(T[n].nrows()) for j in range(T[n].ncols()))
        rec(law="eichler", n=int(n), ok=bool(ok))

# (H) Hecke composition and (C) commutation
for m in sorted(T):
    for n in sorted(T):
        if m * n > NMAX:
            continue
        rhs = sum(d * T[m * n // (d * d)] for d in divisors(gcd(m, n)) if m * n // (d * d) in T)
        rec(law="hecke", m=int(m), n=int(n), ok=bool(T[m] * T[n] == rhs))
        rec(law="commute", m=int(m), n=int(n), ok=bool(T[m] * T[n] == T[n] * T[m]))

with open(OUT, "w") as fh:
    for r in rows:
        fh.write(json.dumps(r) + "\n")

for law in ["ward", "eichler", "hecke", "commute"]:
    sel = [r for r in rows if r["law"] == law]
    bad = [r for r in sel if not r["ok"]]
    print("%-9s %3d checks, %d failures %s" % (law, len(sel), len(bad), bad[:3] if bad else ""))
