"""
204_block_face_labels_f2cubed.sage — 2026-07-10

F_2^3 structure of the CDC on the bridgeless block (inputs: receipts 202,
202b). For each level (167; 251 if present):
(a) a deterministic (greedy, face order) labeling l : faces -> F_2^3 with
    the two faces covering each edge receiving distinct labels; edge flow
    phi(e) = l(f_a) XOR l(f_b), checked nowhere-zero;
(b) per-coordinate supports of phi checked to be even subgraphs (every
    vertex of even degree);
(c) rank over GF(2) of the face-indicator matrix vs the cycle space
    (kernel of the incidence matrix), and equality of the two subspaces;
(d) the partition of edges by flow value (classes among the 7 nonzero
    elements).
Output: _out/204_block_face_labels_f2cubed.json (labels, flow values,
checks, lean literals).
"""
import json, os

OUTDIR = os.path.join(os.path.dirname(__file__), "_out")
os.makedirs(OUTDIR, exist_ok=True)


def process(level, edges, faces):
    E = len(edges)
    F = len(faces)
    verts = sorted(set(v for e in edges for v in e))
    vidx = {v: i for i, v in enumerate(verts)}

    # faces covering each edge (by index, with multiplicity)
    cover = {e: [] for e in range(E)}
    for fi, f in enumerate(faces):
        for e in f:
            cover[e].append(fi)
    assert all(len(c) == 2 for c in cover.values()), "not a double cover"

    # (a) greedy proper labeling of the face-adjacency graph into 0..7
    adj = {fi: set() for fi in range(F)}
    for e, (a, b) in cover.items():
        if a != b:
            adj[a].add(b)
            adj[b].add(a)
    labels = {}
    for fi in range(F):
        used = {labels[g] for g in adj[fi] if g in labels}
        c = min(x for x in range(8) if x not in used)
        labels[fi] = c
    phi = {e: labels[a] ^^ labels[b] for e, (a, b) in cover.items()}
    nowhere_zero = all(v != 0 for v in phi.values())

    # (b) coordinate supports are even subgraphs
    coord_even = {}
    for k in range(3):
        deg = {v: 0 for v in verts}
        for e, val in phi.items():
            if (val >> k) & 1:
                a, b = edges[e]
                deg[a] += 1
                deg[b] += 1
        coord_even[k] = all(d % 2 == 0 for d in deg.values())

    # (c) face space vs cycle space over GF(2)
    M = matrix(GF(2), F, E,
               lambda i, j: 1 if j in faces[i] else 0)
    D = matrix(GF(2), len(verts), E)
    for e, (a, b) in enumerate(edges):
        D[vidx[a], e] += 1
        D[vidx[b], e] += 1
    face_space = M.row_space()
    cycle_space = D.right_kernel()
    rank_faces = M.rank()
    cyc_dim = cycle_space.dimension()
    spaces_equal = bool(face_space == cycle_space)

    # (d) value classes
    classes = {v: sorted(e for e, val in phi.items() if val == v)
               for v in sorted(set(phi.values()))}

    res = {
        "level": int(level), "V": int(len(verts)), "E": int(E), "F": int(F),
        "labels": [int(labels[fi]) for fi in range(F)],
        "phi": [int(phi[e]) for e in range(E)],
        "nowhere_zero": bool(nowhere_zero),
        "coord_even": {str(k): bool(coord_even[k]) for k in range(3)},
        "rank_faces": int(rank_faces),
        "cycle_space_dim": int(cyc_dim),
        "spaces_equal": spaces_equal,
        "value_classes": {str(k): [int(x) for x in v]
                          for k, v in classes.items()},
        "class_sizes": {str(k): int(len(v)) for k, v in classes.items()},
    }
    return res


results = {}
feeds = [("167", "202_cdc_certificate_feed.json"),
         ("251", "202b_cdc_certificate_feed_251.json")]
for level, fname in feeds:
    path = os.path.join(OUTDIR, fname)
    if not os.path.exists(path):
        print("missing feed:", fname)
        continue
    with open(path) as fh:
        feed = json.load(fh)
    edges = [tuple(e) for e in feed["block_edges"]]
    faces = [list(f) for f in feed["faces"]]
    res = process(int(level), edges, faces)
    results[level] = res
    print(json.dumps({k: v for k, v in res.items()
                      if k not in ("value_classes",)}, indent=1))

with open(os.path.join(OUTDIR, "204_block_face_labels_f2cubed.json"),
          "w") as fh:
    json.dump(results, fh, indent=1)
print("saved")
