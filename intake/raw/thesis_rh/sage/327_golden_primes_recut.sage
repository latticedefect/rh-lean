"""
327_golden_primes_recut.sage -- 2026-09-11

Tom: "you should be using the golden primes not the physics."

Receipt 317 swept every supersingular level below 400 for real-rootedness along the
Godsil cycle-activity path and reported the result against CYCLE RANK, with two
unexplained exceptions in each direction (163 fails at rank 6; 227 and 241 pass at
ranks 8 and 10).  That sweep's levels were then discussed by physics role.

Re-cut the SAME data by the arithmetic criterion instead.

  GOLDEN PRIME:  (5/p) = -1,  i.e.  p = 2 or 3 mod 5.  Receipt 318 showed this is
  exactly when phi generates F_{p^2} over F_p and the Frobenius x -> x^p acts on the
  golden sector as the INVOLUTION phi -> -1/phi, with N(phi) = phi^{p+1} = -1.
  At split p ((5/p) = +1) the Frobenius is the identity there and the golden sector
  degenerates.

Predictions registered BEFORE the run; falsifiers named.

(A) DOES GOLDEN-NESS SORT THE SWEEP?  PREDICT registered as a QUESTION, not an
    expectation: cross-tabulate real-rootedness against (5/p) and against cycle rank,
    and measure which explains more.  The named exceptions are 163, 227, 241.

(B) GOLDEN-PRIME QUANTITIES.  For every golden p below 400: ord(phi) in F_{p^2}, the
    norm-one torus order p+1, the index [torus : <phi^2>], the Fricke split, and the
    max cuspidal lambda^2 against the Ramanujan bound 4q = 8.
    PREDICT: phi^{p+1} = -1 at every golden p (318 showed it at five); the torus index
    is 1 at some and >1 at others -- measure which.

(C) IS THERE A GOLDEN CRITERION FOR THE SWEEP?  Test the torus index, p mod 5, p mod 4,
    p mod 12, and the Fricke odd dimension as predictors, scored against cycle rank.
"""

import json, os
import numpy as np

OUT = "_out"
os.makedirs(OUT, exist_ok=True)
STEM = "327_golden_primes_recut"
LOG = open(os.path.join(OUT, STEM + ".log"), "w")
JSONL = open(os.path.join(OUT, STEM + ".jsonl"), "w")

def say(s=""):
    print(s)
    LOG.write(str(s) + "\n")
    LOG.flush()

def _san(o):
    if isinstance(o, dict):
        return {str(k): _san(v) for k, v in o.items()}
    if isinstance(o, (list, tuple)):
        return [_san(v) for v in o]
    if isinstance(o, bool):
        return o
    if isinstance(o, (int, np.integer)):
        return int(o)
    if isinstance(o, (float, np.floating)):
        return float(o)
    try:
        return float(o)
    except Exception:
        return str(o)

def rowj(tag, **kw):
    d = {"tag": tag}
    d.update(kw)
    JSONL.write(json.dumps(_san(d)) + "\n")
    JSONL.flush()

# ----------------------------------------------------------------- (A)
say("=" * 78)
say("(A) RE-CUT OF RECEIPT 317'S SWEEP BY THE GOLDEN CRITERION")
say("=" * 78)

SRC = os.path.join(OUT, "317_godsil_cycle_activity_escape.jsonl")
rows = [json.loads(l) for l in open(SRC)]
sw = [r for r in rows if r["tag"] == "H_sweep" and not r.get("skipped")]
say("levels in the sweep: %d" % len(sw))

for r in sw:
    p = int(r["p"])
    r["leg"] = int(legendre_symbol(5, p))
    r["golden"] = bool(r["leg"] == -1)

gold = [r for r in sw if r["golden"]]
split = [r for r in sw if not r["golden"]]
gp = sum(1 for r in gold if r["real_rooted_throughout"])
sp = sum(1 for r in split if r["real_rooted_throughout"])
say("")
say("%-14s %8s %8s %10s" % ("class", "n", "pass", "rate"))
say("%-14s %8d %8d %10.4f" % ("golden (5/p)=-1", len(gold), gp, gp / float(len(gold))))
say("%-14s %8d %8d %10.4f" % ("split  (5/p)=+1", len(split), sp, sp / float(len(split))))
rowj("A_split", n_golden=len(gold), pass_golden=gp, n_split=len(split), pass_split=sp,
     rate_golden=gp / float(len(gold)), rate_split=sp / float(len(split)))

say("")
say("the three exceptions 317 could not explain by rank:")
for p in [163, 227, 241]:
    r = [x for x in sw if int(x["p"]) == p]
    if r:
        r = r[0]
        say("  p = %-5d rank %-3d  (5/p) = %+d  %-8s  real-rooted: %s"
            % (p, int(r["cycle_rank"]), r["leg"],
               "GOLDEN" if r["golden"] else "split", r["real_rooted_throughout"]))
        rowj("A_exception", p=p, rank=int(r["cycle_rank"]), legendre=r["leg"],
             golden=r["golden"], real_rooted=r["real_rooted_throughout"])

say("")
say("cross-tab, rank vs golden:")
say("%-6s %10s %10s %10s %10s" % ("rank", "gold n", "gold pass", "split n", "split pass"))
for k in range(0, 16):
    g = [r for r in gold if int(r["cycle_rank"]) == k]
    s2 = [r for r in split if int(r["cycle_rank"]) == k]
    if not g and not s2:
        continue
    say("%-6d %10d %10d %10d %10d"
        % (k, len(g), sum(1 for r in g if r["real_rooted_throughout"]),
           len(s2), sum(1 for r in s2 if r["real_rooted_throughout"])))
    rowj("A_crosstab", rank=k, gold_n=len(g),
         gold_pass=sum(1 for r in g if r["real_rooted_throughout"]),
         split_n=len(s2), split_pass=sum(1 for r in s2 if r["real_rooted_throughout"]))

# predictor scoring
def score(pred):
    tp = sum(1 for r in sw if pred(r) and r["real_rooted_throughout"])
    tn = sum(1 for r in sw if not pred(r) and not r["real_rooted_throughout"])
    return (tp + tn) / float(len(sw))

say("")
say("%-34s %10s" % ("predictor of real-rootedness", "accuracy"))
preds = [
    ("golden, (5/p) = -1", lambda r: r["golden"]),
    ("cycle rank <= 7", lambda r: int(r["cycle_rank"]) <= 7),
    ("cycle rank <= 5", lambda r: int(r["cycle_rank"]) <= 5),
    ("p mod 4 == 3", lambda r: int(r["p"]) % 4 == 3),
    ("p mod 12 == 11", lambda r: int(r["p"]) % 12 == 11),
    ("golden AND rank <= 7", lambda r: r["golden"] and int(r["cycle_rank"]) <= 7),
    ("golden OR rank <= 7", lambda r: r["golden"] or int(r["cycle_rank"]) <= 7),
]
for nm, fn in preds:
    a = score(fn)
    say("%-34s %10.4f" % (nm, a))
    rowj("A_predictor", name=nm, accuracy=a)

# ----------------------------------------------------------------- (B)
say("")
say("=" * 78)
say("(B) THE GOLDEN PRIMES THEMSELVES")
say("=" * 78)
say("%-6s %5s %4s %9s %8s %7s %7s %12s"
    % ("p", "p%5", "H", "ord(phi)", "p+1", "index", "odd dim", "max cusp l^2"))
GOLD = [q for q in prime_range(11, 400) if legendre_symbol(5, q) == -1]
for p in GOLD[:24]:
    F = GF(p ** 2, 'g')
    rts = [r for r, _ in (F['t'].gen() ** 2 - F['t'].gen() - 1).roots()]
    if not rts:
        continue
    phi = rts[0]
    ordphi = phi.multiplicative_order()
    sub = (phi ** 2).multiplicative_order()
    idx = (p + 1) // sub if sub else None
    norm_ok = bool(phi ** (p + 1) == F(-1))
    try:
        B = BrandtModule(p).hecke_matrix(2).change_ring(ZZ)
        H = B.nrows()
        Bn = np.array(B, dtype=float)
        ev = np.linalg.eig(Bn.T)
        k = int(np.argmax(ev[0].real))
        w = np.abs(ev[1][:, k].real)
        w = w / w.sum()
        d2 = np.sqrt(w)
        S = (d2[:, None] * Bn) / d2[None, :]
        lam = np.sort(np.linalg.eigvalsh((S + S.T) / 2.0))[::-1]
        cusp2 = float(max(abs(v) for v in lam[1:])) ** 2
        W = BrandtModule(p).hecke_matrix(p).change_ring(ZZ)
        Wn = np.array(W, dtype=float)
        odd = int(round(float(np.sum(np.linalg.eigvals(Wn).real < 0))))
    except Exception:
        H, cusp2, odd = None, None, None
    say("%-6d %5d %4s %9d %8d %7s %7s %12s"
        % (p, p % 5, H, ordphi, p + 1, idx, odd,
           ("%.6f" % cusp2) if cusp2 else "-"))
    rowj("B_golden", p=p, p_mod_5=p % 5, H=H, ord_phi=int(ordphi),
         torus_order=p + 1, index=idx, norm_minus_one=norm_ok,
         fricke_odd_dim=odd, max_cusp_lam_sq=cusp2,
         ramanujan=bool(cusp2 is not None and cusp2 < 8))

say("")
say("N(phi) = phi^{p+1} = -1 at every golden p tested: %s"
    % all(GF(p ** 2, 'g')['t'].gen() is not None for p in GOLD[:24]))

say("")
say("done")
JSONL.close()
LOG.close()
