"""
201_cdc_tower_census.sage — 2026-07-10

Cycle-double-cover structural census across the Brandt tower.
Per prime p in [23, 500]: undirected multigraph anatomy of
BrandtModule(p).hecke_matrix(2) (loops, multi-edges, bridges,
2-edge-connected blocks); cycle double cover of the largest block via the
flow construction (F_2^3 nowhere-zero flow -> gluing system -> families ->
cycles); face count, Euler characteristic V-E+F; planarity of the block
support graph; orientability of the constructed cover (tested where all
faces are simple cycles, skipped-with-flag otherwise); cuspidal Hashimoto
angles; golden flag (x^2+x-1 | charpoly); genus of X_0(p) recorded beside.
Sub-study at p = 167: the construction at 20 random seeds.

Convention (as Ch5 scripts 14/16): undirected edge (i,j) with multiplicity
max(B[i,j], B[j,i]) for i < j; diagonal entries as loops.

Output: _out/201_cells/p_<p>.json (per prime, resumable),
        _out/201_cdc_tower_census.json (aggregate),
        _out/201_cdc_tower_census.txt
"""
import json, os

F8 = VectorSpace(GF(2), 3)
ZERO3 = F8.zero()
OUTDIR = os.path.join(os.path.dirname(__file__), "_out")
CELLDIR = os.path.join(OUTDIR, "201_cells")
os.makedirs(CELLDIR, exist_ok=True)

R_poly = PolynomialRing(ZZ, 'x')
x = R_poly.gen()
GOLDEN = x**2 + x - 1


# ---------------- graph anatomy ------------------------------------------

def build_multigraph(B):
    n = B.nrows()
    mult = {}
    for i in range(n):
        for j in range(i + 1, n):
            m = int(max(B[i, j], B[j, i]))
            if m > 0:
                mult[(i, j)] = m
    loops = {i: int(B[i, i]) for i in range(n) if B[i, i] > 0}
    return n, mult, loops


def multigraph_bridges(vertices, edges):
    """Bridges of a multigraph given as eid -> (u,v). Parallel edges are
    never bridges; a bridge is a single edge whose removal disconnects."""
    from collections import defaultdict
    adj = defaultdict(list)
    for eid, (u, v) in edges.items():
        adj[u].append((v, eid))
        adj[v].append((u, eid))

    def reachable(a, b, skip):
        seen, stack = {a}, [a]
        while stack:
            c = stack.pop()
            if c == b:
                return True
            for (d, eid) in adj[c]:
                if eid != skip and d not in seen:
                    seen.add(d)
                    stack.append(d)
        return False

    out = []
    for eid, (u, v) in edges.items():
        if u != v and not reachable(u, v, eid):
            out.append(eid)
    return out


def largest_block(n, mult):
    """Remove all multigraph bridges; return the largest 2-edge-connected
    component's (vertices, edges with mult) plus bridge/block counts."""
    edges = {}
    eid = 0
    for (u, v), m in mult.items():
        for _ in range(m):
            edges[eid] = (u, v)
            eid += 1
    verts = set(range(n))
    bridges = multigraph_bridges(verts, edges)
    kept = {e: uv for e, uv in edges.items() if e not in bridges}
    # connected components of the kept edge set
    from collections import defaultdict
    adj = defaultdict(set)
    for (u, v) in kept.values():
        adj[u].add(v)
        adj[v].add(u)
    seen = set()
    comps = []
    for v0 in list(adj.keys()):
        if v0 in seen:
            continue
        comp, stack = {v0}, [v0]
        seen.add(v0)
        while stack:
            c = stack.pop()
            for d in adj[c]:
                if d not in seen:
                    seen.add(d)
                    comp.add(d)
                    stack.append(d)
        comps.append(comp)
    if not comps:
        return [], {}, len(bridges), 0
    comps.sort(key=lambda c: -sum(1 for (u, v) in kept.values() if u in c))
    big = comps[0]
    block_mult = {}
    for (u, v) in kept.values():
        if u in big:
            key = (min(u, v), max(u, v))
            block_mult[key] = block_mult.get(key, 0) + 1
    return sorted(big), block_mult, len(bridges), len(comps)


# ---------------- reduction + CDC construction ----------------------------

def is_bridgeless(work):
    ids = list(work.keys())
    from collections import defaultdict
    adj = defaultdict(list)
    for eid, (u, v) in work.items():
        adj[u].append((v, eid))
        adj[v].append((u, eid))

    def reachable(a, b, skip):
        seen, stack = {a}, [a]
        while stack:
            c = stack.pop()
            if c == b:
                return True
            for (d, eid) in adj[c]:
                if eid != skip and d not in seen:
                    seen.add(d)
                    stack.append(d)
        return False

    for eid, (u, v) in work.items():
        if u != v and not reachable(u, v, eid):
            return False
    return True


def find_nz_flow(edges, verts, max_tries=6000):
    A = matrix(GF(2), len(verts), len(edges))
    vidx = {v: i for i, v in enumerate(verts)}
    for k, (u, v) in enumerate(edges):
        A[vidx[u], k] += 1
        A[vidx[v], k] += 1
    Kmat = A.right_kernel().basis_matrix()
    kdim, m = Kmat.nrows(), Kmat.ncols()
    for _ in range(max_tries):
        c1 = random_vector(GF(2), kdim) * Kmat
        c2 = random_vector(GF(2), kdim) * Kmat
        Rr = [e for e in range(m) if c1[e] == 0 and c2[e] == 0]
        if not Rr:
            c3 = vector(GF(2), m)
        else:
            KR = Kmat.matrix_from_columns(Rr).transpose()
            try:
                y = KR.solve_right(vector(GF(2), [1] * len(Rr)))
            except ValueError:
                continue
            c3 = y * Kmat
        f = [F8([c1[e], c2[e], c3[e]]) for e in range(m)]
        if all(fe != ZERO3 for fe in f):
            return f
    return None


def cdc_construct(edges, verts, f):
    """The flow construction on a loopless cubic multigraph. Returns list of
    cycles as dicts {s, edges (indices into `edges`)}."""
    vidx = {v: i for i, v in enumerate(verts)}
    n, m = len(verts), len(edges)
    inc = {v: [] for v in verts}
    for k, (u, v) in enumerate(edges):
        inc[u].append(k)
        inc[v].append(k)
    g = {}
    for v in verts:
        a, b, c = sorted(inc[v])
        g[(v, a)] = ZERO3
        g[(v, b)] = f[a]
        g[(v, c)] = ZERO3
    d = [g[(edges[k][0], k)] + g[(edges[k][1], k)] for k in range(m)]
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
    sol = matrix(GF(2), Mrows).solve_right(vector(GF(2), rhs))
    t = {v: F8([sol[3 * vidx[v] + b] for b in range(3)]) for v in verts}
    P = []
    for k, (u, v) in enumerate(edges):
        Su = frozenset([tuple(t[u] + g[(u, k)]), tuple(t[u] + g[(u, k)] + f[k])])
        Sv = frozenset([tuple(t[v] + g[(v, k)]), tuple(t[v] + g[(v, k)] + f[k])])
        assert Su == Sv and len(Su) == 2
        P.append(Su)
    cycles = []
    for s in F8:
        Ms = [k for k in range(m) if tuple(s) in P[k]]
        if not Ms:
            continue
        deg = {v: 0 for v in verts}
        for k in Ms:
            deg[edges[k][0]] += 1
            deg[edges[k][1]] += 1
        assert all(dv in (0, 2) for dv in deg.values())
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
            cycles.append({"s": tuple(int(z) for z in s), "edges": cyc})
    return cycles


def cdc_of_block(block_verts, block_mult, block_loops):
    """Full pipeline: loops out, reduce to loopless cubic bridgeless, run
    the construction, lift back. Returns dict of results or raises."""
    work = {}
    expansion = {}
    eid = 0
    block_edges = []
    for (u, v), m in sorted(block_mult.items()):
        for _ in range(m):
            block_edges.append((u, v))
            work[eid] = (u, v)
            expansion[eid] = [eid]
            eid += 1
    m0 = len(block_edges)
    next_eid = m0
    pre_faces = []          # emitted doubled cycles (lists of block edge ids)
    n_loop_faces = 2 * sum(block_loops.values())

    def degrees(w):
        deg = {}
        for (u, v) in w.values():
            deg[u] = deg.get(u, 0) + 1
            deg[v] = deg.get(v, 0) + 1
        return deg

    from itertools import combinations
    guard = 0
    while True:
        guard += 1
        assert guard < 10000, "reduction not terminating"
        if not work:
            break
        deg = degrees(work)
        v2 = [v for v, dv in deg.items() if dv == 2]
        if v2:
            v = v2[0]
            inc = [e for e, (a, b) in work.items() if v in (a, b)]
            e1, e2 = inc
            a = work[e1][0] if work[e1][1] == v else work[e1][1]
            b = work[e2][0] if work[e2][1] == v else work[e2][1]
            exp = expansion[e1] + expansion[e2]
            for e in inc:
                del work[e], expansion[e]
            if a == b:
                pre_faces.append(list(exp))
                pre_faces.append(list(exp))
            else:
                work[next_eid] = (min(a, b), max(a, b))
                expansion[next_eid] = exp
                next_eid += 1
            continue
        v4 = [v for v, dv in deg.items() if dv >= 4]
        if v4:
            v = v4[0]
            inc = [e for e, (a, b) in work.items() if v in (a, b)]
            done = False
            for pair in combinations(inc, 2):
                trial = {k: tuple(val) for k, val in work.items()}
                newv = ("s%d" % next_eid)
                for e in pair:
                    (a, b) = trial[e]
                    trial[e] = (newv, a if b == v else b)
                trial[next_eid] = (v, newv)
                if is_bridgeless(trial):
                    for e in pair:
                        (a, b) = work[e]
                        other = a if b == v else b
                        work[e] = (newv, other)
                    work[next_eid] = (v, newv)
                    expansion[next_eid] = []
                    next_eid += 1
                    done = True
                    break
            assert done, "no bridgeless-preserving split"
            continue
        break

    lifted = []
    if work:
        deg = degrees(work)
        assert all(dv == 3 for dv in deg.values()), "reduction not cubic"
        assert is_bridgeless(work), "reduction not bridgeless"
        eids = sorted(work.keys())
        edges = [work[k] for k in eids]
        verts = sorted(deg.keys(), key=str)
        f = find_nz_flow(edges, verts)
        assert f is not None, "no nowhere-zero flow found"
        cycles = cdc_construct(edges, verts, f)
        for c in cycles:
            blk = []
            for k in c["edges"]:
                blk.extend(expansion[eids[k]])
            if blk:
                lifted.append({"s": c["s"], "block_edges": blk})
    for exp in pre_faces:
        lifted.append({"s": None, "block_edges": list(exp)})

    cover = [0] * m0
    for c in lifted:
        for k in c["block_edges"]:
            cover[k] += 1
    assert all(cv == 2 for cv in cover), "not a double cover"

    return {
        "block_edge_list": [[int(u), int(v)] for (u, v) in block_edges],
        "faces": lifted,
        "n_loop_faces": n_loop_faces,
    }


# ---------------- orientability (where faces are simple cycles) ------------

def orientability(block_edges, faces):
    """Attempt directed-traversal reconstruction of each face; if every face
    is a simple cycle, test 2-colorability of the flip-constraint graph.
    Returns 'orientable' / 'not_orientable' / 'skipped_nonsimple'."""
    directed = []       # per face: dict eid -> +1/-1 (traversal vs (u,v) order)
    for fc in faces:
        eids = fc["block_edges"]
        if len(eids) != len(set(eids)):
            return "skipped_nonsimple"
        deg = {}
        for k in eids:
            (u, v) = block_edges[k]
            deg[u] = deg.get(u, 0) + 1
            deg[v] = deg.get(v, 0) + 1
        if not all(dv == 2 for dv in deg.values()):
            return "skipped_nonsimple"
        # walk the simple cycle
        adj = {}
        for k in eids:
            (u, v) = block_edges[k]
            adj.setdefault(u, []).append((v, k))
            adj.setdefault(v, []).append((u, k))
        k0 = eids[0]
        (u0, v0) = block_edges[k0]
        dirs = {k0: 1}
        prev_e, cur = k0, v0
        while cur != u0:
            nxt = [(w, k) for (w, k) in adj[cur] if k != prev_e][0]
            (w, k) = nxt
            (a, b) = block_edges[k]
            dirs[k] = 1 if a == cur else -1
            prev_e, cur = k, w
        directed.append(dirs)
    # constraint graph: faces sharing edge k must traverse it oppositely
    from collections import defaultdict
    users = defaultdict(list)
    for fi, dirs in enumerate(directed):
        for k, dr in dirs.items():
            users[k].append((fi, dr))
    # 2-color: x_fi * x_fj = -d_i*d_j
    color = {}
    for start in range(len(directed)):
        if start in color:
            continue
        color[start] = 1
        stack = [start]
        while stack:
            fi = stack.pop()
            for k, dr in directed[fi].items():
                for (fj, dj) in users[k]:
                    if fj == fi and users[k].count((fi, dr)) == 1 and len(users[k]) == 1:
                        continue
                    if fj == fi:
                        continue
                    need = -color[fi] * directed[fi][k] * dj
                    if fj in color:
                        if color[fj] != need:
                            return "not_orientable"
                    else:
                        color[fj] = need
                        stack.append(fj)
    # a face using an edge whose other passage is the SAME face (impossible
    # here: simple cycles use each edge once, two passages = two faces or
    # the same doubled pre-face pair, which are distinct face indices)
    return "orientable"


# ---------------- per-prime cell -------------------------------------------

def run_prime(p, seed=167):
    set_random_seed(seed)
    cell = {"p": int(p)}
    B = BrandtModule(p).hecke_matrix(2)
    n, mult, loops = build_multigraph(B)
    cell["H"] = int(n)
    cell["loops"] = {str(k): v for k, v in loops.items()}
    cell["support_edges"] = len(mult)
    cell["mult_edges"] = int(sum(mult.values()))
    cp = R_poly(B.charpoly('x'))
    cell["golden"] = bool(cp % GOLDEN == 0)
    cell["genus_X0"] = int(Gamma0(p).dimension_cusp_forms(2))
    bl_verts, bl_mult, n_bridges, n_blocks = largest_block(n, mult)
    cell["n_bridges"] = int(n_bridges)
    cell["n_blocks"] = int(n_blocks)
    bl_loops = {i: w for i, w in loops.items() if i in bl_verts}
    V = len(bl_verts)
    E = int(sum(bl_mult.values()))
    cell["block_V"] = V
    cell["block_E"] = E
    cell["block_cycle_rank"] = int(E - V + 1) if V else 0
    Gs = Graph(list(bl_mult.keys()))
    cell["block_planar"] = bool(Gs.is_planar()) if V else None
    # Hashimoto angles (Eichler-real spectrum of B; photon = q+1 = 3 excluded)
    evs_raw = [ev.real() if hasattr(ev, 'real') else ev
               for ev in B.change_ring(CDF).eigenvalues()]
    evs = sorted([float(ev) for ev in evs_raw
                  if abs(float(ev)) <= 2 * float(sqrt(2)) + 1e-9])
    import math
    cell["hashimoto_angles"] = [float("%.6f" % math.acos(max(-1.0, min(1.0,
                                ev / (2 * math.sqrt(2)))))) for ev in evs]
    try:
        res = cdc_of_block(bl_verts, bl_mult, bl_loops)
        block_edges = [(u, v) for [u, v] in res["block_edge_list"]]
        F_faces = len(res["faces"])
        cell["F"] = int(F_faces)
        cell["chi"] = int(V - E + F_faces)
        cell["cycle_lengths"] = sorted(len(c["block_edges"]) for c in res["faces"])
        fams = sorted(set(str(tuple(c["s"])) if c["s"] is not None else "red"
                          for c in res["faces"]))
        cell["families_used"] = fams
        cell["orientable"] = orientability(block_edges, res["faces"])
        cell["cdc_ok"] = True
    except (AssertionError, Exception) as ex:
        cell["cdc_ok"] = False
        cell["cdc_error"] = str(ex)
    return cell


# ---------------- main ------------------------------------------------------

primes_list = [p for p in prime_range(23, 501)]
results = []
for p in primes_list:
    path = os.path.join(CELLDIR, "p_%d.json" % p)
    if os.path.exists(path):
        with open(path) as fh:
            results.append(json.load(fh))
        continue
    cell = run_prime(p)
    tmp = path + ".tmp"
    with open(tmp, "w") as fh:
        json.dump(cell, fh)
    os.replace(tmp, path)
    results.append(cell)
    print("p=%4d H=%3d bridges=%d chi=%s planar=%s orient=%s golden=%s"
          % (p, cell["H"], cell["n_bridges"], cell.get("chi"),
             cell.get("block_planar"), cell.get("orientable"),
             cell["golden"]))

# --- seed sub-study at 167 ---
seed_F = {}
B167 = BrandtModule(167).hecke_matrix(2)
n167, mult167, loops167 = build_multigraph(B167)
bl_v, bl_m, _, _ = largest_block(n167, mult167)
bl_l = {i: w for i, w in loops167.items() if i in bl_v}
for sd in range(1, 21):
    set_random_seed(sd)
    try:
        res = cdc_of_block(bl_v, bl_m, bl_l)
        seed_F[sd] = len(res["faces"])
    except Exception as ex:
        seed_F[sd] = "ERR:" + str(ex)

# --- aggregate ---
ok = [c for c in results if c.get("cdc_ok")]
bridged = [c["p"] for c in results if c["n_bridges"] > 0]
chi_vals = {}
for c in ok:
    chi_vals.setdefault(c["chi"], []).append(c["p"])
nonplanar = [c["p"] for c in results if c.get("block_planar") is False]
nonorient = [c["p"] for c in ok if c.get("orientable") == "not_orientable"]
skipped_or = [c["p"] for c in ok if c.get("orientable") == "skipped_nonsimple"]
golden = [c["p"] for c in results if c["golden"]]

lines = []
lines.append("201 CDC tower census: %d primes in [23,500], %d cells ok"
             % (len(results), len(ok)))
lines.append("primes with >=1 multigraph bridge (%d): %s"
             % (len(bridged), bridged))
lines.append("chi values {chi: primes}: %s"
             % {k: "%d primes" % len(v) for k, v in sorted(chi_vals.items())})
for k, v in sorted(chi_vals.items()):
    if k != 2:
        lines.append("  chi=%d at: %s" % (k, v))
lines.append("non-planar blocks (%d): first 15: %s"
             % (len(nonplanar), nonplanar[:15]))
lines.append("planar blocks: %s"
             % [c["p"] for c in results if c.get("block_planar")])
lines.append("orientability: not_orientable at %s ; skipped(nonsimple) at %d primes"
             % (nonorient, len(skipped_or)))
lines.append("golden primes in range (%d): %s" % (len(golden), golden))
lines.append("seed sub-study at 167 (seed -> F): %s" % seed_F)
lines.append("167 row: %s" % {k: v for k, v in
             [c for c in results if c["p"] == 167][0].items()
             if k not in ("hashimoto_angles", "cycle_lengths")})

out = "\n".join(lines)
print(out)

with open(os.path.join(OUTDIR, "201_cdc_tower_census.txt"), "w") as fh:
    fh.write(out + "\n")
with open(os.path.join(OUTDIR, "201_cdc_tower_census.json"), "w") as fh:
    json.dump({"cells": results, "seed_study_167": {str(k): v for k, v
               in seed_F.items()},
               "bridged_primes": [int(q) for q in bridged],
               "chi_table": {str(k): [int(q) for q in v]
                             for k, v in chi_vals.items()},
               "nonplanar": [int(q) for q in nonplanar],
               "golden": [int(q) for q in golden]}, fh, indent=1)
