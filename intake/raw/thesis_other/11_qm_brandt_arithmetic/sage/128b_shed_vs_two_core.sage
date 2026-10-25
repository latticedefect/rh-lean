# 128b_shed_vs_two_core.sage  (2026-09-05)
# Swing C, second cut: is the exact-map shed set the complement of the 2-CORE of the simple 2-isogeny graph (all pendant trees pruned)?
# Per prime: shed S (123/123b), leaves L, non-2-core set P = V \ 2-core; S = P?  S ⊆ P?  P ⊆ S?  Also the fixed-point kappa* per prime,
# split by whether leaves were kept (S ⊉ L).  Data only.
import json, os
HERE = os.path.dirname(os.path.abspath(__file__)); OUT = os.path.join(HERE, "_out")
rows = {}
for src in ("123_exact_surgery_all_primes.jsonl", "123b_exact_surgery_unconverged_long.jsonl"):
    for l in open(os.path.join(OUT, src)):
        r = json.loads(l)["row"]; rows[int(r["p"])] = r
def two_core_complement(nbrs, nn):
    alive = set(range(nn)); changed = True
    while changed:
        changed = False
        for v in list(alive):
            if sum(1 for u in nbrs[v] if u in alive) <= 1: alive.discard(v); changed = True
    return sorted(set(range(nn)) - alive)
stats = dict(n=0, eq=0, S_in_P=0, P_in_S=0); kept_k = []; shed_k = []; exc = []
print("%5s %3s %-16s %-16s %-20s %5s %5s %9s" % ("p", "H", "shed", "leaves", "non-2-core", "S=P", "S⊆P", "kappa*"))
for p in sorted(rows):
    r = rows[p]; nn = r["dim"]
    if nn < 3: continue
    B = BrandtModule(p).hecke_matrix(2)
    nbrs = {v: sorted(set(k for k in range(nn) if k != v and (B[v,k] > 0 or B[k,v] > 0))) for v in range(nn)}
    L = sorted(v for v in range(nn) if len(nbrs[v]) == 1); S = sorted(int(v) for v in r["shed"]); P = two_core_complement(nbrs, nn)
    k = 0.5*(r["kappa_min"] + r["kappa_max"]) if r["kappa_min"] is not None else float('nan')
    stats["n"] += 1; stats["eq"] += (set(S) == set(P)); stats["S_in_P"] += (set(S) <= set(P)); stats["P_in_S"] += (set(P) <= set(S))
    (kept_k if not set(L) <= set(S) else shed_k).append((p, k))
    if set(S) != set(P): exc.append((p, "S-P=%s P-S=%s" % (sorted(set(S)-set(P)), sorted(set(P)-set(S)))))
    print("%5d %3d %-16s %-16s %-20s %5s %5s %9.4f" % (p, nn, S, L, P, set(S) == set(P), set(S) <= set(P), k))
print("\nprimes %d ; shed = non-2-core at %d ; shed ⊆ non-2-core at %d ; non-2-core ⊆ shed at %d" % (stats["n"], stats["eq"], stats["S_in_P"], stats["P_in_S"]))
print("kappa* where leaves were KEPT (n=%d): %s" % (len(kept_k), [(p, round(k, 3)) for p, k in kept_k]))
print("kappa* where all leaves were shed (n=%d): min %.3f max %.3f" % (len(shed_k), min(k for p, k in shed_k), max(k for p, k in shed_k)))
print("exceptions to shed = non-2-core:", exc)
json.dump(dict(stats=stats, kept=kept_k, shed=shed_k, exceptions=exc), open(os.path.join(OUT, "128b_shed_vs_two_core.json"), "w"), indent=1, default=float)
