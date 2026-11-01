# compute/sage/flip_pendants.py — pendants of the supersingular 2-isogeny graph: small-CM (L1), and non-fixed only on
# D = -15 with (5/p) = -1 (L2). Proposal: compute/receipts/2026-10-31_flip_pendants/proposal.md (commit a06bd469).
# Usage (repository root): sage -python compute/sage/flip_pendants.py
import os, sys, json, time, subprocess, platform
from multiprocessing import Pool
OUT = "compute/receipts/2026-10-31_flip_pendants"
os.makedirs(os.path.join(OUT, "data"), exist_ok=True)
HD = {-3: [0, 1], -4: [-1728, 1], -7: [3375, 1], -8: [-8000, 1], -12: [-54000, 1], -16: [-287496, 1],
      -15: [-121287375, 191025, 1]}          # Hilbert class polynomials, coefficients low -> high
EXTRA = {251: 101, 499: 72}                  # the two non-pendant shed vertices of ricci_flip (j values)


def run(p):
    from sage.all import SupersingularModule, Integer, kronecker_symbol
    S = SupersingularModule(Integer(p))
    T = S.hecke_matrix(2); n = T.nrows()
    sp = S.supersingular_points()
    js = list(sp[0]) if isinstance(sp, tuple) else list(sp)
    def Ds(j):
        return [D for D, c in HD.items() if sum(ci * j ** k for k, ci in enumerate(c)) == 0]
    out = dict(p=int(p), n=int(n), k5=int(kronecker_symbol(5, p)), pendants=[], extra=None)
    for v in range(n):
        nb = set(w for w in range(n) if w != v and (T[v, w] or T[w, v]))
        if n >= 2 and len(nb) <= 1:
            j = js[v]
            out["pendants"].append(dict(j=str(j), fixed=bool(j ** p == j), D=Ds(j)))
    if p in EXTRA:
        j = [x for x in js if x == EXTRA[p]][0]
        out["extra"] = dict(j=str(j), D=Ds(j), fixed=bool(j ** p == j))
    return out


if __name__ == "__main__":
    from sage.all import prime_range, version
    t0 = time.time()
    log = open(os.path.join(OUT, "log.txt"), "w")
    def say(s):
        print(s); log.write(s + "\n"); log.flush()
    primes = [int(p) for p in prime_range(11, 3601)]
    res = {}
    with Pool(14) as pool:
        for r in pool.imap_unordered(run, primes, chunksize=4):
            res[r["p"]] = r
    json.dump({str(p): res[p] for p in sorted(res)}, open(os.path.join(OUT, "data", "pendants.json"), "w"), indent=0)
    allp = [(p, q) for p in sorted(res) for q in res[p]["pendants"]]
    L1_fail = [(p, q["j"]) for p, q in allp if not q["D"]]
    nonfixed = [(p, q["j"], q["D"], res[p]["k5"]) for p, q in allp if not q["fixed"]]
    L2_fail = [x for x in nonfixed if not (-15 in x[2] and x[3] == -1)]
    from collections import Counter
    byD = Counter(tuple(q["D"]) for p, q in allp)
    VERDICT = "negative" if L1_fail else ("positive" if not L2_fail else "mixed")
    say(f"primes {len(res)}; pendants {len(allp)}; by D {dict(byD)}")
    say(f"L1 failures (pendant not small-CM): {len(L1_fail)} {L1_fail[:20]}")
    say(f"non-fixed pendants: {len(nonfixed)}; primes {sorted(set(x[0] for x in nonfixed))[:40]}")
    say(f"L2 failures: {len(L2_fail)} {L2_fail[:20]}")
    say(f"non-pendant shed of ricci_flip: { {p: res[p]['extra'] for p in EXTRA} }")
    commit = subprocess.run(["git", "rev-parse", "HEAD"], capture_output=True, text=True).stdout.strip()
    open(os.path.join(OUT, "RUN.md"), "w").write(
        f"# flip_pendants — 2026-10-31\n\n- proposal: proposal.md (commit a06bd469)\n- command: `sage -python compute/sage/flip_pendants.py`\n"
        f"- sage: {version()}\n- machine: {platform.platform()}\n- repo commit: {commit}\n- primes 11..3600 ({len(res)})\n"
        f"- wall time: {time.time()-t0:.1f} s\n- log: log.txt; data: data/pendants.json\n")
    json.dump({"verdict": VERDICT, "results": dict(pendants=len(allp), byD={str(k): v for k, v in byD.items()},
               L1_fail=L1_fail, nonfixed=nonfixed, L2_fail=L2_fail)}, open(os.path.join(OUT, "results.json"), "w"), indent=1)
    with open(os.path.join(OUT, "RESULTS.md"), "w") as f:
        f.write(f"# flip_pendants — results (2026-10-31)\n\nVERDICT: {VERDICT}\n\n| quantity | value |\n|---|---|\n"
                f"| primes | {len(res)} (11 ≤ p ≤ 3600) |\n| pendants | {len(allp)} |\n| pendants by CM discriminant(s) | {dict(byD)} |\n"
                f"| L1 failures (pendant with no D in the list) | {len(L1_fail)} {L1_fail[:20]} |\n"
                f"| non-fixed pendants (Frobenius-swapped) | {len(nonfixed)} |\n| their primes, D, (5/p) | {nonfixed[:40]} |\n"
                f"| L2 failures | {len(L2_fail)} {L2_fail[:20]} |\n"
                f"| ricci_flip non-pendant shed (251: j 101, 499: j 72) | { {p: res[p]['extra'] for p in EXTRA} } |\n")
    say(f"receipt written (verdict: {VERDICT})")
