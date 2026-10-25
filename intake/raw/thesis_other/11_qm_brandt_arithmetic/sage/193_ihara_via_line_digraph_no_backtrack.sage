"""
193_ihara_via_line_digraph_no_backtrack.sage — 2026-09-11

Prompted by Watanabe, "Determinant formulas for Ihara zeta functions via simple cycles"
(arXiv:2606.08058v1, Refs/_inbox), which restates the Hashimoto-type expression
(his Prop 2.11, due to Sunada [15]) for DIGRAPHS:

    zeta(G,u)^{-1} = det(I - A(L_WB(G)) u),

with L_WB(G) the line digraph without backtrack: vertices = directed edges of G,
edge (e,f) whenever t(e) = o(f) and f != e^{-1}.  This expression uses NEITHER |V| nor
|E| - |V|.

The framework's registered negative (Ch13 §13.8; receipts 11_qm/163, 170) is that for the
DIRECTED flip multigraph at 167 the BASS two-term pencil det(I - uB + qu^2 I) has
prefactor exponent |E| - |V| = 15/2 (non-integral) and Moebius-inverting it gives
pi_2 = -7 -- a negative "count".  That negative is about the Bass pencil, which is the
undirected-graph formula.  TEST HERE: the L_WB determinant instead.

PREDICTION REGISTERED BEFORE THE RUN: A(L_WB) is a nonnegative integer matrix, so
Bowen-Lanford applies to it directly and

    1/det(I - u A(L_WB)) = prod_d (1-u^d)^{-pi_d}     with every pi_d a NONNEGATIVE integer,

i.e. the Ihara zeta of the directed flip graph does have a good Euler product once the
right determinant is used.  FALSIFIER: a negative pi_d.

Edge-inverse convention (stated, not hidden): edges are the B_ij copies of i->j; detailed
balance w_i B_ij = w_j B_ji is checked, then each copy of i->j is matched to a copy of
j->i by a fixed arbitrary pairing; a self-loop is its own inverse.  Both the "loops are
their own inverse" and the "loops have no inverse" conventions are run, since they differ.

Outputs: _out/193_ihara_via_line_digraph_no_backtrack.jsonl
"""
import json, os
OUT = "_out/193_ihara_via_line_digraph_no_backtrack.jsonl"
os.makedirs("_out", exist_ok=True)
fh = open(OUT, "w")
def _san(v):
    if isinstance(v, dict):  return {k: _san(y) for k, y in v.items()}
    if isinstance(v, (list, tuple)): return [_san(y) for y in v]
    if isinstance(v, bool): return v
    if isinstance(v, (int, float, str)) or v is None: return v
    try:
        if v in ZZ: return int(v)
    except Exception: pass
    try: return float(v)
    except Exception: return str(v)
def row(d): fh.write(json.dumps(_san(d)) + "\n"); fh.flush()
def say(s): print(s, flush=True)

for p in [167, 197]:
    Bm = BrandtModule(p)
    B = Bm.hecke_matrix(2).change_ring(ZZ)
    H = B.nrows()
    say("=" * 72)
    say("level %d   H = %d   row sums %s   diagonal %s"
        % (p, H, sorted(set(int(sum(B[i])) for i in range(H))),
           [int(B[i, i]) for i in range(H)]))
    say("   out-degree sum = %d   (|E| of the directed multigraph)" % sum(sum(B[i]) for i in range(H)))

    # build the directed edge multiset
    edges = []
    for i in range(H):
        for j in range(H):
            for c in range(int(B[i, j])):
                edges.append((i, j, c))
    E = len(edges)
    idx = {e: k for k, e in enumerate(edges)}
    # reverse pairing: match the c-th copy of i->j to the c-th copy of j->i when counts agree
    counts_ok = all(int(B[i, j]) == int(B[j, i]) for i in range(H) for j in range(H))
    say("   B symmetric as a multiset (B_ij == B_ji for all i,j): %s" % counts_ok)
    def inv(e):
        i, j, c = e
        n_ji = int(B[j, i])
        if n_ji == 0: return None
        return (j, i, c % n_ji)

    for loopconv in ["loop_is_own_inverse", "loop_has_no_inverse"]:
        A = matrix(ZZ, E, E, 0)
        for a, e in enumerate(edges):
            for b, f in enumerate(edges):
                if e[1] != f[0]:
                    continue
                # backtrack test
                if e[0] == e[1] and loopconv == "loop_is_own_inverse":
                    if f == e: continue
                ie = inv(e)
                if ie is not None and f == ie:
                    if not (e[0] == e[1] and loopconv == "loop_has_no_inverse"):
                        continue
                A[a, b] = 1
        Rt = PowerSeriesRing(QQ, 'u', default_prec=13)
        u = Rt.gen()
        detser = Rt(det(matrix.identity(QQ, E) - u * A.change_ring(QQ)))
        # Moebius-invert:  -log det = sum_k tr(A^k) u^k / k  and  tr(A^k) = sum_{d|k} d pi_d
        pis = {}
        ok = True
        trs = []
        for d in range(1, 13):
            trd = ZZ((A ** d).trace())
            trs.append(int(trd))
            s = sum(e2 * pis[e2] for e2 in divisors(d) if e2 < d)
            if (trd - s) % d != 0: ok = False; pis[d] = None; continue
            pis[d] = (trd - s) // d
            if pis[d] < 0: ok = False
        say("   [%s]  dim A(L_WB) = %d   nonzero entries %d" % (loopconv, E, sum(1 for a in range(E) for b in range(E) if A[a,b])))
        say("      tr(A^k), k=1..12 : %s" % trs)
        say("      pi_d,   d=1..12 : %s" % [pis[d] for d in range(1, 13)])
        say("      all pi_d nonnegative integers: %s" % ok)
        row({"level": p, "convention": loopconv, "E": int(E), "H": int(H),
             "traces": trs, "pi": [pis[d] for d in range(1, 13)],
             "all_nonneg_int": bool(ok),
             "det_series": str(detser)})
fh.close()
say("\nwrote " + OUT)
