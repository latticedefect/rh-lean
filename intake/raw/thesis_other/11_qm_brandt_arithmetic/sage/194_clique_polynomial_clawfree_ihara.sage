"""
194_clique_polynomial_clawfree_ihara.sage — 2026-09-11

Watanabe (arXiv:2606.08058v1) Thm 5.18 / Cor 5.19 / Thm 5.20:

    zeta(G,u)^{-1} = p_w(G(H), u) = sum_{cliques c of G(H)} (-1)^{#c} u^{sum of lengths},

where the vertices of G(H) are the SIMPLE CYCLES of L_WB(G) and two cycles are adjacent
in G(H) (= commute) iff they are VERTEX-DISJOINT (his Lemma 5.17).  Equivalently
zeta^{-1} is the signed independence-set sum of the INTERSECTION graph Gt = complement
of G(H).

Why this matters for RH: independence polynomials of CLAW-FREE graphs are real-rooted
(Chudnovsky-Seymour 2007).  Real-rooted + the self-inversive functional equation of
Ch13 ss13.1.1b is exactly the kernel's `zeros_on_unit_circle` /
`no_zeros_outside_of_no_zeros_inside` pair.  So a claw-free intersection graph would give
graph-RH by a route that does NOT use Deligne.

Computed at level p (L_WB built as in receipt 193, loop-is-own-inverse convention):
  A. the simple directed cycles of L_WB; their count and length distribution.
  B. the intersection graph Gt (share a L_WB vertex) and its complement G(H).
  C. GATE: the signed disjoint-cycle-system sum equals det(I - u A(L_WB)) exactly.
     (This validates the combinatorics independently of the paper.)
  D. CLAW-FREE TEST on Gt: is there an induced K_{1,3}?
  E. roots of det(I - u A(L_WB)): all real in u?  modulus spread?

Outputs: _out/194_clique_polynomial_clawfree_ihara.jsonl
"""
import json, os, itertools
OUT = "_out/194_clique_polynomial_clawfree_ihara.jsonl"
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

def build_LWB(p):
    B = BrandtModule(p).hecke_matrix(2).change_ring(ZZ)
    H = B.nrows()
    edges = [(i, j, c) for i in range(H) for j in range(H) for c in range(int(B[i, j]))]
    E = len(edges)
    def inv(e):
        i, j, c = e
        n = int(B[j, i])
        return None if n == 0 else (j, i, c % n)
    A = matrix(ZZ, E, E, 0)
    for a, e in enumerate(edges):
        for b, f in enumerate(edges):
            if e[1] != f[0]: continue
            if e[0] == e[1] and f == e: continue      # loop is its own inverse
            ie = inv(e)
            if ie is not None and f == ie: continue
            A[a, b] = 1
    return A, E, edges

for p in [167]:
    A, E, edges = build_LWB(p)
    say("level %d : L_WB has %d vertices, %d arcs" % (p, E, sum(1 for a in range(E) for b in range(E) if A[a,b])))
    D = DiGraph(A, format='adjacency_matrix', loops=True, multiedges=False)
    # ---- (A) simple directed cycles
    cyc = []
    for c in D.all_simple_cycles(max_length=E, rooted=False):
        verts = c[:-1]                     # all_simple_cycles returns v0..vk=v0
        cyc.append(tuple(verts))
    # canonicalise up to rotation
    seen = set(); Sig = []
    for c in cyc:
        best = min(tuple(c[i:] + c[:i]) for i in range(len(c)))
        if best not in seen:
            seen.add(best); Sig.append(best)
    n = len(Sig)
    lens = sorted(set(len(c) for c in Sig))
    say("   simple cycles: %d   lengths present %s" % (n, lens))
    from collections import Counter
    cnt = Counter(len(c) for c in Sig)
    say("   length histogram: %s" % dict(sorted(cnt.items())))
    row({"part": "A", "p": p, "E": int(E), "n_simple_cycles": int(n),
         "length_hist": {int(k): int(v) for k, v in sorted(cnt.items())}})

    # ---- (B) intersection graph
    Vs = [frozenset(c) for c in Sig]
    Gt = Graph(n)
    for a in range(n):
        for b in range(a + 1, n):
            if Vs[a] & Vs[b]:
                Gt.add_edge(a, b)
    say("   intersection graph: %d vertices, %d edges, complement edges %d"
        % (n, Gt.size(), n * (n - 1) // 2 - Gt.size()))

    # ---- (C) GATE: signed disjoint-system sum == det(I - uA)
    R = PolynomialRing(ZZ, 'u'); u = R.gen()
    target = R(det(matrix.identity(ZZ, E) - u * A))
    # enumerate independent sets of Gt (= cliques of G(H)) by DFS
    acc = [R(0)]
    order = sorted(range(n), key=lambda i: -Gt.degree(i))
    def rec(i, chosen, used):
        if i == len(order):
            k = len(chosen)
            L = sum(len(Sig[j]) for j in chosen)
            acc[0] = acc[0] + (-1) ** k * u ** L
            return
        rec(i + 1, chosen, used)
        v = order[i]
        if not (Vs[v] & used):
            rec(i + 1, chosen + [v], used | Vs[v])
    rec(0, [], frozenset())
    poly = acc[0]
    gate = (poly == target)
    say("   GATE  signed disjoint-cycle sum == det(I - uA(L_WB)) : %s" % gate)
    if not gate:
        say("      clique poly deg %d, det deg %d ; difference deg %s"
            % (poly.degree(), target.degree(), (poly - target).degree()))
    row({"part": "C", "p": p, "gate_clique_eq_det": bool(gate),
         "det_degree": int(target.degree()), "poly_degree": int(poly.degree()),
         "det": str(target)})

    # ---- (D) claw-free test on the intersection graph
    claw = None
    for v in range(n):
        Nv = list(Gt.neighbors(v))
        found = False
        for trio in itertools.combinations(Nv, 3):
            if not Gt.has_edge(trio[0], trio[1]) and not Gt.has_edge(trio[0], trio[2]) \
               and not Gt.has_edge(trio[1], trio[2]):
                claw = (v, trio); found = True; break
        if found: break
    say("   CLAW-FREE: %s%s" % (claw is None,
        "" if claw is None else "   (claw at centre %d, leaves %s)" % (claw[0], list(claw[1]))))
    row({"part": "D", "p": p, "claw_free": bool(claw is None),
         "claw": None if claw is None else [int(claw[0])] + [int(z) for z in claw[1]]})

    # ---- (E) roots
    rts = target.roots(CDF)
    allreal = all(abs(r.imag()) < 1e-9 for r, m in rts)
    mods = sorted(set(round(float(abs(r)), 10) for r, m in rts))
    say("   roots of det(I-uA): %d distinct; all real: %s" % (len(rts), allreal))
    say("   distinct |u| values: %s" % mods[:12])
    say("   1/sqrt(2) = %s" % RR(1 / sqrt(2)).str(digits=12))
    row({"part": "E", "p": p, "n_roots": len(rts), "all_real": bool(allreal),
         "moduli": mods, "one_over_sqrt2": float(1 / sqrt(2))})
fh.close()
say("\nwrote " + OUT)
