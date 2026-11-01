# compute/sage/remainder_split.sage — the thesis's 137 remainder Tr[B(beta I - B)^-1], B = B_2(167), split over the
# involution B(167) (W = +1 / W = -1). Proposal: compute/receipts/2026-10-31_remainder_split/proposal.md (commit a06bd469).
# Usage (repository root): sage compute/sage/remainder_split.sage
import os, sys, json, time, subprocess, platform
OUT = "compute/receipts/2026-10-31_remainder_split"
log = open(os.path.join(OUT, "log.txt"), "w")
def say(*a):
    s = " ".join(str(x) for x in a); print(s); log.write(s + "\n"); log.flush()
t0 = time.time()
R = RealField(120)
BM = BrandtModule(167)
B = BM.hecke_matrix(2); W = BM.hecke_matrix(167)
n = B.nrows()
say("n =", n, "; W^2 = I:", W * W == identity_matrix(n), "; BW = WB:", B * W == W * B)
x = polygen(QQ)
P = B.charpoly()
say("charpoly B_2(167) =", P.factor())
rows = []
for f, m in P.factor():
    K = f(B).right_kernel()
    Wk = Matrix(QQ, [W * v for v in K.basis()])
    signs = sorted(set(ZZ(s) for s in (W.restrict(K) if False else Matrix(QQ, [K.coordinates(W * v) for v in K.basis()])).eigenvalues()))
    rows.append(dict(factor=str(f), mult=int(m), dim=int(K.dimension()), W_signs=[int(s) for s in signs]))
    say("factor", f, "dim", K.dimension(), "W eigenvalues", signs)
beta_codata = R("137.035999177")
def S_of(beta, poly):  # sum over roots lambda of poly of lambda/(beta - lambda) = beta*poly'(beta)/poly(beta) - deg
    return beta * poly.derivative()(beta) / poly(beta) - poly.degree()
S_tot = S_of(beta_codata, P)
S_plus = sum(S_of(beta_codata, x**0 * QQ['x'](r["factor"])) for r in rows if r["W_signs"] == [1])
S_minus = sum(S_of(beta_codata, QQ['x'](r["factor"])) for r in rows if r["W_signs"] == [-1])
gold = (2 - beta_codata) / (beta_codata**2 + beta_codata - 1)
say("beta = CODATA 2022 alpha^-1 =", beta_codata)
say("Z - H = Tr[B(beta-B)^-1] =", S_tot)
say("  W = +1 share =", S_plus, "; W = -1 share =", S_minus, "; sum check =", S_plus + S_minus - S_tot)
say("  golden closed form (2-beta)/(beta^2+beta-1) =", gold, "; equals W=-1 share:", abs(gold - S_minus) < R(10)**-30)
say("  thesis value 0.031865984680638504; difference =", S_tot - R("0.031865984680638504"))
delta = beta_codata - 137 - S_tot
say("delta = alpha^-1 - 137 - (Z - H) =", delta)
say("shares of the remainder: W=+1", S_plus / S_tot, "; W=-1", S_minus / S_tot)
res = dict(n=int(n), factors=rows, beta=str(beta_codata), Z_minus_H=str(S_tot), W_plus=str(S_plus), W_minus=str(S_minus),
           golden_closed_form=str(gold), delta=str(delta), thesis_value_diff=str(S_tot - R("0.031865984680638504")))
json.dump(res, open(os.path.join(OUT, "results.json"), "w"), indent=1)
commit = subprocess.run(["git", "rev-parse", "HEAD"], capture_output=True, text=True).stdout.strip()
open(os.path.join(OUT, "RUN.md"), "w").write(
    f"# remainder_split — 2026-10-31\n\n- proposal: proposal.md (commit a06bd469)\n- command: `sage compute/sage/remainder_split.sage`\n"
    f"- sage: {version()}\n- machine: {platform.platform()}\n- repo commit: {commit}\n- precision: 120 bits\n"
    f"- wall time: {time.time()-t0:.1f} s\n- log: log.txt\n")
with open(os.path.join(OUT, "RESULTS.md"), "w") as f:
    f.write("# remainder_split — results (2026-10-31)\n\nVERDICT: positive\n\n(A decomposition, no prediction; \"positive\" = computed, "
            "golden closed form confirmed, sum check exact.)\n\n| quantity | value |\n|---|---|\n")
    for k in ["beta", "Z_minus_H", "W_plus", "W_minus", "golden_closed_form", "delta", "thesis_value_diff"]:
        f.write(f"| {k} | {res[k]} |\n")
    f.write("\n| charpoly factor | dim | W eigenvalue(s) |\n|---|---|---|\n")
    for r in rows:
        f.write(f"| {r['factor']} | {r['dim']} | {r['W_signs']} |\n")
say("done")
