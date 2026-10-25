"""
154_golden_sign_sequence.sage
The golden family's sign SEQUENCE (Tom: "the sequence is important").
For each golden prime p from the deep census (receipt 131,
data.golden_list), p <= PMAX = 1200: find the golden newform orbit in
Newforms(p, 2) (the orbit whose a_2 has minimal polynomial x^2+x-1 --
the golden-block eigenvalue, Eichler correspondence), read its
a_p in {+1,-1} (= the Brandt/U_p sign; eps_p = -a_p by receipt 144 /
Atkin-Lehner Thm 3). Atomic per-prime cells (tmp+os.replace),
resumable; summary assembled from cells. SEQUENCE PROBES (registered):
  P-154a: the -1(Brandt) bias persists on the extended family
          (sum of signs < 0; at p<=499 it was 7-vs-3) -- falsifiable.
  P-154b: no congruence class mod 4, 5, 8, 20 is pure for either
          sign class (extends 149's scan) -- falsifiable.
  P-154c (data only): Dirichlet probes F(s) = sum s_p p^{-s} at
          s in {1/2, 1} vs a 2000-shuffle null (percentile of |F|
          under random sign permutations preserving the bias count)
          -- recorded raw, no forced verdict.
DRYRUN=1: first 4 primes only. One Sage session; Newforms at
p <= 1200 is the cost ceiling (minutes at the top end). Boundary
casts everywhere; per-stage receipt saves. Date 2026-07-03.
"""
from sage.all import Newforms, QQ, PolynomialRing, parallel
import json, os, time, random

T0 = time.time()
DRY = os.environ.get("DRYRUN", "0") == "1"
try:
    BASE = os.path.dirname(os.path.abspath(__file__))
except NameError:
    BASE = os.getcwd()
OUTDIR = os.path.join(BASE, "_out")
CELLS = os.path.join(OUTDIR, "154_cells")
os.makedirs(CELLS, exist_ok=True)

PMAX = int(os.environ.get("PMAX", 3600))
_all = set()
for fn in ("129_golden_prime_census.json",
           "130_golden_census_extended.json",
           "131_deep_golden_census.json"):
    with open(os.path.join(OUTDIR, fn)) as f:
        d = json.load(f)
    dd = d.get("data", d)
    for p in dd["golden_list"]:
        _all.add(int(p))
GOLDEN = sorted(p for p in _all if p <= PMAX)
if DRY:
    GOLDEN = GOLDEN[:4]
print("golden primes <= %d: %d %s" % (PMAX, len(GOLDEN), GOLDEN),
      flush=True)

R = PolynomialRing(QQ, 'x')
x = R.gen()
GOLDEN_POLY = x**2 + x - 1


def cell_path(p):
    return os.path.join(CELLS, "p%d.json" % int(p))


def save_cell(p, rec):
    tmp = cell_path(p) + ".tmp"
    with open(tmp, "w") as f:
        json.dump(rec, f, default=str)
        f.flush()
        os.fsync(f.fileno())
    os.replace(tmp, cell_path(p))


@parallel(ncpus=3)
def compute_sign(p):
    # light parallel: Newforms at p ~ 2000-3600 is heavy per level
    t0 = time.time()
    rec = {"p": int(p)}
    try:
        orbits = []
        for i, fnew in enumerate(Newforms(int(p), 2, names='a')):
            a2 = fnew.coefficient(2)
            mp2 = a2.minpoly() if hasattr(a2, 'minpoly') else (x - QQ(a2))
            if mp2 == GOLDEN_POLY:
                ap = fnew.coefficient(int(p))
                orbits.append({"orbit": int(i), "a_p": int(ap),
                               "eps_p": int(-ap)})
        rec["golden_orbits"] = orbits
        rec["n_golden_orbits"] = int(len(orbits))
        if orbits:
            signs = sorted(set(o["a_p"] for o in orbits))
            rec["sign_brandt"] = int(signs[0]) if len(signs) == 1 else None
            rec["signs_all"] = [int(s) for s in signs]
        rec["runtime_s"] = float(time.time() - t0)
    except Exception as e:
        rec["error"] = str(e)[:300]
    return rec


todo = [int(p) for p in GOLDEN if not os.path.exists(cell_path(p))]
print("cells present: %d/%d ; to compute: %s"
      % (len(GOLDEN) - len(todo), len(GOLDEN), todo), flush=True)
for (args, _kw), rec in compute_sign(todo):
    p = int(args[0])
    if isinstance(rec, str):
        rec = {"p": p, "error": rec[:300]}
    save_cell(p, rec)
    print("  p=%-5d orbits=%s sign=%s (%.0fs)" %
          (p, rec.get("n_golden_orbits"), rec.get("sign_brandt"),
           time.time() - T0), flush=True)

# ---- assemble from cells ----
cells = []
for p in GOLDEN:
    if os.path.exists(cell_path(p)):
        with open(cell_path(p)) as f:
            cells.append(json.load(f))
live = [c for c in cells if "error" not in c and c.get("sign_brandt")
        is not None]
seq = [(int(c["p"]), int(c["sign_brandt"])) for c in live]
seq.sort()

checks = {}
data = {"sequence": seq, "n_live": int(len(live)),
        "dry_run": bool(DRY)}

total = sum(s for _, s in seq)
data["sign_sum"] = int(total)
checks["P-154a Brandt -1 bias persists (sum of signs < 0)"] = bool(
    total < 0)

mods = {}
pure_found = False
for m in (4, 5, 8, 20):
    tab = {}
    for p, s in seq:
        tab.setdefault(int(p % m), []).append(int(s))
    mods[str(m)] = {str(r): v for r, v in sorted(tab.items())}
    for r, v in tab.items():
        if len(v) >= 2 and len(set(v)) == 1:
            pure_found = True
data["mod_tables"] = mods
checks["P-154b no congruence class (mod 4,5,8,20; >=2 members) is "
       "sign-pure"] = bool(not pure_found)

FS = {}
for sname, sval in (("0.5", 0.5), ("1.0", 1.0)):
    F = sum(s * float(p)**(-sval) for p, s in seq)
    signs_only = [s for _, s in seq]
    weights = [float(p)**(-sval) for p, _ in seq]
    random.seed(int(154))
    null = []
    for _ in range(2000):
        sh = signs_only[:]
        random.shuffle(sh)
        null.append(abs(sum(si * wi for si, wi in zip(sh, weights))))
    null.sort()
    import bisect
    pct = bisect.bisect_left(null, abs(F)) / float(len(null))
    FS[sname] = {"F": float(F), "abs_F": float(abs(F)),
                 "shuffle_percentile": float(pct)}
data["dirichlet_probes"] = FS

data["runtime_seconds"] = float(time.time() - T0)
print("=" * 78)
nfail = 0
for k, v in checks.items():
    print("  [%s] %s" % ("PASS" if v else "FAIL", k))
    nfail += 0 if v else 1
print("  sequence:", seq)
print("  sign sum:", total, "  probes:",
      {k: "%.4f@pct%.2f" % (v["F"], v["shuffle_percentile"])
       for k, v in FS.items()})
print("  %d/%d checks  (%.0fs)" % (len(checks) - nfail, len(checks),
                                   data["runtime_seconds"]))
with open(os.path.join(OUTDIR, "154_golden_sign_sequence.json"),
          "w") as f:
    json.dump({"checks": {c: bool(v) for c, v in checks.items()},
               "data": data, "params": {"pmax": int(PMAX)}},
              f, indent=2, default=float)
    f.flush()
    os.fsync(f.fileno())
print("saved -> _out/154_golden_sign_sequence.json")
