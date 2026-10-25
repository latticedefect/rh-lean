#!/usr/bin/env python3
"""Receipt: exact reversible B_2(167) graph entropy check (2026-09-06).

The row generator is Q = B - 3 I.  Uniformization evaluates exp(tQ) from
the left, so p'(t)=p(t)Q.  All arithmetic concerning B, weights, row sums,
and detailed balance is exact Fraction arithmetic; heat values are floats.
"""
import ast, hashlib, json, math, re
from fractions import Fraction as F
from pathlib import Path

B = [
 [1,2,0,0,0,0,0,0,0,0,0,0,0,0,0],
 [1,0,1,1,0,0,0,0,0,0,0,0,0,0,0],
 [0,1,0,0,0,0,0,0,0,1,0,1,0,0,0],
 [0,1,0,0,1,0,1,0,0,0,0,0,0,0,0],
 [0,0,0,1,0,1,0,0,1,0,0,0,0,0,0],
 [0,0,0,0,1,0,1,0,0,0,1,0,0,0,0],
 [0,0,0,1,0,1,0,1,0,0,0,0,0,0,0],
 [0,0,0,0,0,0,1,0,1,0,0,0,0,1,0],
 [0,0,0,0,1,0,0,1,0,0,0,0,0,1,0],
 [0,0,1,0,0,0,0,0,0,0,1,0,1,0,0],
 [0,0,0,0,0,1,0,0,0,1,0,0,0,0,1],
 [0,0,3,0,0,0,0,0,0,0,0,0,0,0,0],
 [0,0,0,0,0,0,0,0,0,1,0,0,2,0,0],
 [0,0,0,0,0,0,0,1,1,0,0,0,0,0,1],
 [0,0,0,0,0,0,0,0,0,0,1,0,0,1,1],
]
w = [2,1,1,1,1,1,1,1,1,1,1,3,1,1,1]
n = len(B)
source = Path(__file__).parents[2] / "ClassicalRH" / "BrandtData.lean"
source_hash = hashlib.sha256(source.read_bytes()).hexdigest()
source_text = source.read_text()
def source_array(name):
    m = re.search(r"def\s+" + name + r"\b.*?:=\s*(!\[.*?\])\s*\n\n", source_text, re.S)
    if not m: raise RuntimeError("failed to parse " + name)
    return ast.literal_eval(m.group(1).replace("![", "["))
if source_array("B167") != B or source_array("eichlerWeights") != w:
    raise RuntimeError("hardcoded data disagree with BrandtData.lean")

row_sums = [sum(row) for row in B]
db_residual = max(abs(F(B[i][j], w[i]) - F(B[j][i], w[j]))
                  for i in range(n) for j in range(n))
pi = [F(1, wi) for wi in w]
pi_sum = sum(pi)
pi = [x / pi_sum for x in pi]
stationary_residual = max(abs(sum(pi[i] * B[i][j] for i in range(n)) - 3*pi[j])
                          for j in range(n))
assert row_sums == [3] * n and db_residual == 0 and stationary_residual == 0
assert all(x > 0 for x in pi)

def mat_row_mul(v, M):
    return [sum(v[i] * M[i][j] for i in range(n)) for j in range(n)]

def heat_row(t, v0, tol=1e-15):
    """p=e^-3t sum_k (3t)^k/k! e_v P^k, with P=B/3."""
    lam = 3.0 * t
    term = [0.0] * n; term[v0] = 1.0
    coeff = math.exp(-lam)
    out = [coeff * x for x in term]
    P = [[B[i][j] / 3.0 for j in range(n)] for i in range(n)]
    k = 0; tail_bound = 1.0
    while k < 100000:
        k += 1
        term = mat_row_mul(term, P)
        coeff *= lam / k
        for j in range(n): out[j] += coeff * term[j]
        if k + 2 > lam:
            tail_bound = coeff * (lam / (k + 1)) / (1.0 - lam / (k + 2))
            if tail_bound < tol: break
    if k >= 100000: raise RuntimeError("uniformization maxiter reached")
    return out, k, tail_bound

def entropy(p): return -sum(x * math.log(x) for x in p if x > 0.0)
def kl(p): return sum(p[i] * math.log(p[i] / float(pi[i])) for i in range(n) if p[i] > 0.0)
def reverse_kl(p): return -sum(float(pi[i]) * math.log(p[i] / float(pi[i])) for i in range(n) if p[i] > 0.0)
def deriv_checks(p):
    f = [p[i] / float(pi[i]) for i in range(n)]
    pdot = [sum(p[j] * (B[j][i] - (3 if i == j else 0)) for j in range(n)) for i in range(n)]
    qlog = sum(pdot[i] * math.log(f[i]) for i in range(n) if f[i] > 0)
    dform = -0.5 * sum(float(pi[i]) * B[i][j] * (f[i]-f[j]) * (math.log(f[i])-math.log(f[j]))
                        for i in range(n) for j in range(n) if f[i] > 0 and f[j] > 0)
    r_direct = -sum(float(pi[i]) * pdot[i] / p[i] for i in range(n) if p[i] > 0)
    r_form = -0.5 * sum(float(pi[i]) * B[i][j] * (f[i]-f[j])**2 / (f[i]*f[j])
                         for i in range(n) for j in range(n) if f[i] > 0 and f[j] > 0)
    return qlog, dform, r_direct, r_form

times = [0.01, 0.1, 0.5, 1, 2, 5, 10, 20, 40]
rows = []
for t in times:
    for v0 in range(n):
        p, terms, tail_bound = heat_row(t, v0)
        assert all(x > 0.0 for x in p) and abs(sum(p) - 1.0) < 1e-12
        qlog, dform, r_direct, r_form = deriv_checks(p)
        rows.append({"t": t, "initial_vertex": v0, "terms": terms, "poisson_tail_bound": tail_bound,
                     "mass_error": sum(p)-1.0, "min_probability": min(p),
                     "shannon": entropy(p), "kl_to_pi": kl(p),
                     "reverse_kl_pi_to_p": reverse_kl(p),
                     "dkl_generator": qlog, "dkl_dirichlet": dform,
                     "dkl_residual": qlog-dform,
                     "dreverse_direct": r_direct, "dreverse_dirichlet": r_form,
                     "dreverse_residual": r_direct-r_form})

by_vertex = {str(v): [r for r in rows if r["initial_vertex"] == v] for v in range(n)}
kl_nonincreasing = all(by_vertex[str(v)][i+1]["kl_to_pi"] <= by_vertex[str(v)][i]["kl_to_pi"] + 1e-12
                       for v in range(n) for i in range(len(times)-1))
reverse_kl_nonincreasing = all(by_vertex[str(v)][i+1]["reverse_kl_pi_to_p"] <= by_vertex[str(v)][i]["reverse_kl_pi_to_p"] + 1e-12
                               for v in range(n) for i in range(len(times)-1))
receipt = {
 "receipt": "September06GraphEntropy", "source": str(source), "source_sha256": source_hash,
 "dimension": n, "B": B, "eichler_weights": w, "row_sums": row_sums,
 "detailed_balance_exact_residual": str(db_residual),
 "stationary_pi_exact": [str(x) for x in pi], "stationary_residual_exact": str(stationary_residual),
 "candidate_entropy_D_over_sumD": -sum(float(F(wi, sum(w))) * math.log(float(F(wi, sum(w)))) for wi in w),
 "candidate_entropy_reciprocal_weights": -sum(float(x) * math.log(float(x)) for x in pi),
 "times": times, "rows": rows, "kl_nonincreasing_on_grid": kl_nonincreasing,
 "reverse_kl_nonincreasing_on_grid": reverse_kl_nonincreasing,
 "max_mass_error": max(abs(r["mass_error"]) for r in rows),
 "max_poisson_tail_bound": max(r["poisson_tail_bound"] for r in rows),
 "max_dkl_identity_residual": max(abs(r["dkl_residual"]) for r in rows),
 "max_dreverse_identity_residual": max(abs(r["dreverse_residual"]) for r in rows),
 "min_probability": min(r["min_probability"] for r in rows),
 "limitations": ["floating-point uniformization after exact structural checks", "grid monotonicity is not a continuous-time proof", "no Xi or Weil-form map"],
}
assert receipt["max_mass_error"] < 1e-12 and receipt["max_poisson_tail_bound"] < 1e-15
assert receipt["max_dkl_identity_residual"] < 1e-11 and receipt["max_dreverse_identity_residual"] < 1e-10
assert receipt["kl_nonincreasing_on_grid"] and receipt["reverse_kl_nonincreasing_on_grid"]
out = Path(__file__).with_suffix('.json')
out.write_text(json.dumps(receipt, indent=2) + "\n")
print(json.dumps({k: receipt[k] for k in ('source_sha256','row_sums','detailed_balance_exact_residual','stationary_residual_exact','kl_nonincreasing_on_grid','reverse_kl_nonincreasing_on_grid','max_mass_error','max_poisson_tail_bound','max_dkl_identity_residual','max_dreverse_identity_residual','min_probability')}, indent=2))
