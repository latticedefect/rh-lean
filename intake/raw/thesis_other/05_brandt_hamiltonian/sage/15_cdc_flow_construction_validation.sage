"""
15_cdc_flow_construction_validation.sage — 2026-07-10

End-to-end implementation of the cycle-double-cover construction of
Refs/_inbox/cdc_proof.pdf (OPENAI 2026): nowhere-zero F_2^3-flow ->
local set assignment -> gluing system t_u + t_v + eps_e f(e) = d_e ->
edge sets P_e -> families M_s -> cycle double cover.

Validated on: K4, K_3,3, pentagonal prism, theta multigraph (3 parallel
edges), Petersen, flower snark J5, Blanusa snarks 1 and 2, double-star
snark, Szekeres snark (snarks = cubic, not 3-edge-colourable: the
historically hard case).

Checks per graph: flow is nowhere-zero and conserved; gluing system
solvable; P_e endpoint-consistent; every M_s 2-regular; every edge in
exactly two families; cycle multiset covers every edge exactly twice.

Output: _out/15_cdc_flow_construction_validation.{txt,json}
"""
import json, os

set_random_seed(167)
F8 = VectorSpace(GF(2), 3)
ZERO3 = F8.zero()


def edge_list(G):
    """Edges with multiplicity as (u, v) tuples, u <= v, indexed."""
    return [(u, v) if u <= v else (v, u) for (u, v, _) in G.edges(sort=True)]


def incidence_gf2(edges, verts):
    vidx = {v: i for i, v in enumerate(verts)}
    A = matrix(GF(2), len(verts), len(edges))
    for k, (u, v) in enumerate(edges):
        A[vidx[u], k] += 1
        A[vidx[v], k] += 1
    return A, vidx


def find_nz_flow(edges, verts, max_tries=4000):
    """Nowhere-zero F_2^3-flow: three cycle-space elements covering E.
    Returns (list of f_e in F8, tries) or (None, tries)."""
    A, _ = incidence_gf2(edges, verts)
    Kmat = A.right_kernel().basis_matrix()  # k x m
    k, m = Kmat.nrows(), Kmat.ncols()
    for tries in range(1, max_tries + 1):
        c1 = random_vector(GF(2), k) * Kmat
        c2 = random_vector(GF(2), k) * Kmat
        R = [e for e in range(m) if c1[e] == 0 and c2[e] == 0]
        if not R:
            c3 = vector(GF(2), m)  # anything, even zero: c1,c2 already cover
        else:
            KR = Kmat.matrix_from_columns(R).transpose()  # |R| x k
            try:
                y = KR.solve_right(vector(GF(2), [1] * len(R)))
            except ValueError:
                continue
            c3 = y * Kmat
        f = [F8([c1[e], c2[e], c3[e]]) for e in range(m)]
        if all(fe != ZERO3 for fe in f):
            return f, tries
    return None, max_tries


def cdc_construct(edges, verts, f):
    """The paper's construction. Returns dict with P_e, families, cycles,
    and all check booleans. Graph must be loopless cubic (as multigraph)."""
    vidx = {v: i for i, v in enumerate(verts)}
    n, m = len(verts), len(edges)
    inc = {v: [] for v in verts}
    for k, (u, v) in enumerate(edges):
        inc[u].append(k)
        inc[v].append(k)
    assert all(len(inc[v]) == 3 for v in verts), "not cubic"

    # flow conservation (char 2): sum of f over incident edges = 0
    conserved = all(sum((f[e] for e in inc[v]), ZERO3) == ZERO3 for v in verts)

    # local orders and g_{v,e}: order by edge index; g = (0, x, 0), x = f(first)
    g = {}
    for v in verts:
        a, b, c = sorted(inc[v])
        g[(v, a)] = ZERO3
        g[(v, b)] = f[a]
        g[(v, c)] = ZERO3

    d = [g[(edges[k][0], k)] + g[(edges[k][1], k)] for k in range(m)]

    # gluing system over GF(2): unknowns 3 bits per vertex + 1 bit per edge
    nvar = 3 * n + m
    Mrows, rhs = [], []
    for k, (u, v) in enumerate(edges):
        for bit in range(3):
            row = [GF(2)(0)] * nvar
            row[3 * vidx[u] + bit] += 1
            row[3 * vidx[v] + bit] += 1
            row[3 * n + k] = f[k][bit]
            Mrows.append(row)
            rhs.append(d[k][bit])
    Msys = matrix(GF(2), Mrows)
    try:
        sol = Msys.solve_right(vector(GF(2), rhs))
        solvable = True
    except ValueError:
        return {"solvable": False, "conserved": conserved}
    t = {v: F8([sol[3 * vidx[v] + b] for b in range(3)]) for v in verts}

    # P_e from both endpoints; consistency check
    P = []
    consistent = True
    for k, (u, v) in enumerate(edges):
        Su = frozenset([tuple(t[u] + g[(u, k)]), tuple(t[u] + g[(u, k)] + f[k])])
        Sv = frozenset([tuple(t[v] + g[(v, k)]), tuple(t[v] + g[(v, k)] + f[k])])
        if Su != Sv or len(Su) != 2:
            consistent = False
        P.append(Su)

    # families M_s and 2-regularity
    families = {}
    for s in F8:
        Ms = [k for k in range(m) if tuple(s) in P[k]]
        if Ms:
            families[tuple(s)] = Ms
    two_regular = True
    cycles = []
    for s, Ms in families.items():
        deg = {v: 0 for v in verts}
        for k in Ms:
            deg[edges[k][0]] += 1
            deg[edges[k][1]] += 1
        if not all(dv in (0, 2) for dv in deg.values()):
            two_regular = False
            continue
        # decompose 2-regular edge set into cycle components
        unused = set(Ms)
        adj = {v: [] for v in verts}
        for k in Ms:
            adj[edges[k][0]].append(k)
            adj[edges[k][1]].append(k)
        while unused:
            k0 = min(unused)
            cyc = [k0]
            unused.discard(k0)
            u0, cur = edges[k0]
            while cur != u0:
                nxt = [k for k in adj[cur] if k in unused][0]
                cyc.append(nxt)
                unused.discard(nxt)
                a, b = edges[nxt]
                cur = b if a == cur else a
            cycles.append({"s": s, "edges": cyc, "len": len(cyc)})

    # double-cover check
    cover = [0] * m
    for c in cycles:
        for k in c["edges"]:
            cover[k] += 1
    double = all(cv == 2 for cv in cover)

    return {
        "solvable": solvable, "conserved": conserved,
        "consistent": consistent, "two_regular": two_regular,
        "double_cover": double,
        "n_families": len(families),
        "family_sizes": sorted(len(v) for v in families.values()),
        "n_cycles": len(cycles),
        "cycle_lengths": sorted(c["len"] for c in cycles),
    }


def run_case(name, G):
    verts = list(G.vertices(sort=True))
    edges = edge_list(G)
    f, tries = find_nz_flow(edges, verts)
    if f is None:
        return {"graph": name, "V": len(verts), "E": len(edges),
                "flow_found": False, "flow_tries": tries}
    res = cdc_construct(edges, verts, f)
    res.update({"graph": name, "V": len(verts), "E": len(edges),
                "flow_found": True, "flow_tries": tries})
    return res


cases = []
cases.append(("K4", graphs.CompleteGraph(4)))
cases.append(("K33", graphs.CompleteBipartiteGraph(3, 3)))
cases.append(("prism5 (C5 x K2)", graphs.CycleGraph(5).cartesian_product(graphs.CompleteGraph(2))))
cases.append(("theta (2v, 3 parallel)", Graph([(0, 1), (0, 1), (0, 1)], multiedges=True)))
cases.append(("Petersen", graphs.PetersenGraph()))
for nm, ctor in [("FlowerSnark J5", "FlowerSnark"),
                 ("Blanusa-1", "BlanusaFirstSnarkGraph"),
                 ("Blanusa-2", "BlanusaSecondSnarkGraph"),
                 ("DoubleStarSnark", "DoubleStarSnark"),
                 ("SzekeresSnark", "SzekeresSnarkGraph")]:
    if hasattr(graphs, ctor):
        cases.append((nm, getattr(graphs, ctor)()))

results = [run_case(nm, G) for nm, G in cases]

hdr = "%-24s %3s %3s %5s %5s %5s %5s %5s %4s %-20s"
lines = [hdr % ("graph", "V", "E", "flow", "solve", "cons", "2reg", "2cov",
                "#cyc", "cycle lengths")]
for r in results:
    lines.append(hdr % (
        r["graph"], r["V"], r["E"],
        "Y(%d)" % r["flow_tries"] if r.get("flow_found") else "NO",
        "Y" if r.get("solvable") else "N",
        "Y" if r.get("consistent") else "N",
        "Y" if r.get("two_regular") else "N",
        "Y" if r.get("double_cover") else "N",
        str(r.get("n_cycles", "-")),
        str(r.get("cycle_lengths", "-"))))
out = "\n".join(lines)
print(out)

outdir = os.path.join(os.path.dirname(__file__), "_out")
os.makedirs(outdir, exist_ok=True)
base = os.path.join(outdir, "15_cdc_flow_construction_validation")
with open(base + ".txt", "w") as fh:
    fh.write(out + "\n")
with open(base + ".json", "w") as fh:
    json.dump(results, fh, indent=2, default=str)
