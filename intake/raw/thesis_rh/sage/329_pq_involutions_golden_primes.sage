"""
329_pq_involutions_golden_primes.sage -- 2026-09-11

Tom: "PQ involutions on the golden primes should reproduce all the primes on the zeta line."

The framework's two involutions (Turok letter section 2): U with split 13/2 at 167, and
the chirality/Krein involution with split 8/7 (the Krein signature (8+,7-)), composite
Theta = U K.  Here:

  U   = the Atkin-Lehner / Fricke involution, W_p = B_p(p) acting on the H cells.
  K   = the Krein form  D B_2  with D = diag(w) the Eichler weights; its signature
        (n+, n-) is the 8/7 split.
  J   = the sign involution of K.
  Golden primes: (5/p) = -1  (receipt 318: Frobenius = the golden involution there).

Predictions registered BEFORE the run; falsifiers named.

(A) U IS A GENUINE INVOLUTION.  PREDICT: B_p(p) is a signed permutation with U^2 = I at
    every level; record its fixed points and 2-cycles, and the eigen-split (H+, H-).
    PREDICT at 167 the split is 13/2.  FALSIFIER: U^2 != I, or a different split at 167.

(B) DOES THE FIXED-POINT COUNT REPRODUCE PRIME DATA?  Eichler's fixed-point formula ties
    fixed points of W_p to class numbers h(-4p), h(-p).  Compare directly.
    Registered as a QUESTION: no prediction of a prime-counting identity is asserted.

(C) THE KREIN SPLIT.  PREDICT the Krein form K = D B_2 is symmetric (detailed balance,
    receipt 315) with signature (n+, n-); record it, and test the 8/7 claim at 167.

(D) "REPRODUCE ALL THE PRIMES."  The literal test: over the golden primes p < 400,
    collect the invariants (fixed points of U, H+, H-, n+, n-, H) and check whether any
    of them enumerates the primes -- i.e. whether the multiset of values, or the running
    counts, match pi(x) or the prime flip-orbit counts pi_d.
    FALSIFIER: no match, which is the honest expected outcome for most of them.
"""

import json, os
import numpy as np

OUT = "_out"
os.makedirs(OUT, exist_ok=True)
STEM = "329_pq_involutions_golden_primes"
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

say("=" * 78)
say("(A)(B)(C) THE TWO INVOLUTIONS ACROSS THE TOWER")
say("=" * 78)
say("%-6s %5s %4s %6s %8s %8s %8s %8s %8s %8s"
    % ("p", "(5/p)", "H", "U^2=I", "fix(U)", "2-cyc", "H+", "H-", "n+", "n-"))

DATA = []
for p in prime_range(11, 400):
    try:
        Bm = BrandtModule(p)
        B2 = Bm.hecke_matrix(2).change_ring(ZZ)
        Wp = Bm.hecke_matrix(p).change_ring(ZZ)
    except Exception:
        continue
    H = B2.nrows()
    I = identity_matrix(ZZ, H)
    is_inv = bool(Wp * Wp == I)
    tw = int(Wp.trace())
    fix = (H + tw) // 2 if is_inv else None
    twoc = (H - tw) // 2 if is_inv else None
    # eigen-split of U
    ev = np.linalg.eigvals(np.array(Wp, dtype=float)).real
    Hp = int(np.sum(ev > 0))
    Hm = int(np.sum(ev < 0))
    # Krein form K = D B_2, D = diag(Eichler weights) from detailed balance
    Bn = np.array(B2, dtype=float)
    e = np.linalg.eig(Bn.T)
    k = int(np.argmax(e[0].real))
    w = np.abs(e[1][:, k].real)
    w = w / w.sum()
    K = np.diag(w) @ Bn
    Ksym = (K + K.T) / 2.0
    asym = float(np.max(np.abs(K - K.T)))
    kev = np.linalg.eigvalsh(Ksym)
    npos = int(np.sum(kev > 1e-13))
    nneg = int(np.sum(kev < -1e-13))
    leg = int(legendre_symbol(5, p))
    say("%-6d %5d %4d %6s %8s %8s %8d %8d %8d %8d"
        % (p, leg, H, is_inv, fix, twoc, Hp, Hm, npos, nneg))
    rowj("A_level", p=p, legendre=leg, golden=bool(leg == -1), H=H,
         U_is_involution=is_inv, trace_U=tw, fix_U=fix, two_cycles=twoc,
         H_plus=Hp, H_minus=Hm, krein_pos=npos, krein_neg=nneg,
         krein_asym=asym,
         h_m4p=int(QuadraticField(-4 * p, 'a').class_number()) if (-4 * p) % 4 in (0, 1) else None)
    DATA.append(dict(p=p, leg=leg, H=H, fix=fix, twoc=twoc, Hp=Hp, Hm=Hm,
                     npos=npos, nneg=nneg))

say("")
say("at p = 167: split (H+, H-) = (%d, %d)   Krein (n+, n-) = (%d, %d)"
    % tuple([d for d in DATA if d["p"] == 167][0][k] for k in ["Hp", "Hm", "npos", "nneg"]))
d167 = [d for d in DATA if d["p"] == 167][0]
say("  framework claims 13/2 for U and (8+,7-) for Krein:  U %s   Krein %s"
    % ((d167["Hp"], d167["Hm"]) == (13, 2), (d167["npos"], d167["nneg"]) == (8, 7)))
rowj("A_167", H_plus=d167["Hp"], H_minus=d167["Hm"],
     krein=[d167["npos"], d167["nneg"]],
     matches_13_2=bool((d167["Hp"], d167["Hm"]) == (13, 2)),
     matches_8_7=bool((d167["npos"], d167["nneg"]) == (8, 7)))

# ----------------------------------------------------------------- (B)
say("")
say("=" * 78)
say("(B) FIXED POINTS OF U vs CLASS NUMBERS")
say("=" * 78)
say("%-6s %5s %8s %10s %10s %10s"
    % ("p", "(5/p)", "fix(U)", "h(-4p)", "h(-p)", "fix = h?"))
for d in DATA:
    p = d["p"]
    h4 = QuadraticField(-4 * p, 'a').class_number()
    hp = QuadraticField(-p, 'a').class_number() if p % 4 == 3 else None
    m = (d["fix"] == h4) or (hp is not None and d["fix"] == hp)
    if p < 200:
        say("%-6d %5d %8s %10s %10s %10s" % (p, d["leg"], d["fix"], h4, hp, m))
    rowj("B_class", p=p, legendre=d["leg"], fix=d["fix"], h_m4p=int(h4),
         h_mp=int(hp) if hp else None, matches=bool(m))

# ----------------------------------------------------------------- (D)
say("")
say("=" * 78)
say("(D) DOES ANY INVARIANT ENUMERATE THE PRIMES?")
say("=" * 78)
GOLD = [d for d in DATA if d["leg"] == -1]
SPLIT = [d for d in DATA if d["leg"] == 1]
say("golden primes p < 400: %d    split: %d" % (len(GOLD), len(SPLIT)))
say("")
for key in ["H", "fix", "twoc", "Hm", "npos", "nneg"]:
    gv = [d[key] for d in GOLD if d[key] is not None]
    say("%-6s golden values (first 20): %s" % (key, gv[:20]))
    prs = sorted(set(v for v in gv if v > 1 and Integer(v).is_prime()))
    say("        of these, the PRIME values: %s" % prs)
    say("        primes below 100 covered: %s of %d"
        % (len([q for q in prime_range(2, 100) if q in prs]), len(list(prime_range(2, 100)))))
    rowj("D_enumerate", key=key, values=gv, prime_values=prs,
         primes_below_100_covered=len([q for q in prime_range(2, 100) if q in prs]),
         primes_below_100_total=len(list(prime_range(2, 100))))
    say("")

say("=" * 78)
say("(E) THE COMPOSITE  Theta = U . B_2  ON GOLDEN PRIMES")
say("=" * 78)
say("%-6s %4s %10s %28s" % ("p", "H", "Theta^2=I", "spectrum of Theta (top 4)"))
for d in GOLD[:12]:
    p = d["p"]
    Bm = BrandtModule(p)
    B2 = Bm.hecke_matrix(2).change_ring(ZZ)
    Wp = Bm.hecke_matrix(p).change_ring(ZZ)
    Th = Wp * B2
    H = B2.nrows()
    comm = bool(Wp * B2 == B2 * Wp)
    ev = sorted(np.linalg.eigvals(np.array(Th, dtype=float)).real)[::-1]
    say("%-6d %4d %10s %28s"
        % (p, H, comm, [round(float(v), 8) for v in ev[:4]]))
    rowj("E_theta", p=p, H=H, commute=comm,
         spectrum=[float(v) for v in ev],
         top=float(ev[0]))

say("")
say("done")
JSONL.close()
LOG.close()
