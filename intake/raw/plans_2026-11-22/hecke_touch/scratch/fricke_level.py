# Quick test (scratch, not a receipt): Fricke against the step at the level prime (3), on the tower's pages.
# Tom 2026-11-22: "right it acts a mirror but isn't that the ergosphere motion and flipping and transfering the energy".
# Built on fricke_tower.py (same model, same checks), plus U_3: the path of length n at 3 shifted one edge along (drop the
# first edge, add one of the 9 non-backtracking edges at the end): [gamma = pi_1 gamma''] -> sum over pi with gamma pi primitive
# of [gamma'' pi]. Checked: rows sum to 9, U_3 B = B U_3, W U_3 W = U_3^* (the mass adjoint). Then, on each eigenspace of B:
# the eigenvalues and Jordan blocks of U_3, and what W does to them. Earlier header:
# Is the light's motion on the tower's pages driven by the Fricke involution?
# Tom 2026-11-22: "so isn't this driven by the frieke involution", "how are the blackholes and the ergospheres moving and
# rotation and fliping that as light moves through it".
# Model: the classes of the icosian Eichler order of level 3^n are I^x \ P^1(R/3^n), R = Z[phi]/3^n (I has class number 1),
# through the splitting I/3^n = M2(R/3^n). Hecke at the probe prime (2): [P] -> sum over the 5 left classes of norm-2 icosians
# delta of [delta P]. Fricke (Atkin-Lehner at 3^n): [Im gamma] -> [Ker gamma] for a primitive icosian gamma of reduced norm
# 3^n (the path reversed: gamma -> conj(gamma), and Im(conj gamma) = Ker gamma mod 3^n). Checked here: the spectrum of B
# against the stored tower spectrum, that W is well defined, W^2 = 1, WB = BW, and W preserves the unit orders.
# Then the modes split into Fricke +1 and -1. Run (repository root): sage -python <this file> [nmax]
import os, sys, json, random
import numpy as np
ROOT = os.getcwd()
sys.path.insert(0, os.path.join(ROOT, 'compute', 'sage', 'icosian_167'))
from ic_core import icosian_units, coords, hnf, G0, qfmin_vecs, elt, A, qi, qj, qk, K, phi
from sage.all import QQ, ZZ, matrix
HERE = os.path.dirname(os.path.abspath(__file__))
random.seed(1)

units = icosian_units()
MI = hnf(matrix(QQ, [coords(u) for u in units]))
G = 2 * MI * G0(1) * MI.transpose()
assert all(x in ZZ for x in G.list())


def norm_elements(nu):  # all icosians of reduced norm nu (rational integer)
    out = []
    for v in qfmin_vecs(G, 4 * nu).rows():
        x = elt(vector_from(v))
        if x.reduced_norm() == nu:
            out += [x, -x]
    return out


def vector_from(v):
    return sum(v[r] * MI.row(r) for r in range(8))


N2 = norm_elements(2)
N3 = norm_elements(3)
assert len(N2) == 600 and len(N3) == 1200, (len(N2), len(N3))


def run(n):
    Nn = 3 ** n
    inv2 = pow(2, -1, Nn)

    def kmod(c):  # c in K -> (x, y) mod 3^n with c = x + y*phi
        a, b = K(c).vector()
        x, y = a - b, 2 * b
        f = lambda r: (int(r.numerator()) * pow(int(r.denominator()), -1, Nn)) % Nn
        return (f(QQ(x)), f(QQ(y)))

    def rm(u, v):
        (a, b), (c, d) = u, v
        return ((a * c + b * d) % Nn, (a * d + b * c + b * d) % Nn)

    def ra(u, v):
        return ((u[0] + v[0]) % Nn, (u[1] + v[1]) % Nn)

    def rneg(u):
        return ((-u[0]) % Nn, (-u[1]) % Nn)

    def unit(u):
        return u[0] % 3 or u[1] % 3

    def rinv(u):
        a, b = u
        nm = (a * a + a * b - b * b) % Nn
        ni = pow(nm, -1, Nn)
        return (((a + b) * ni) % Nn, ((-b) * ni) % Nn)

    def mm(M, P):
        return [[ra(rm(M[r][0], P[0][c]), rm(M[r][1], P[1][c])) for c in range(2)] for r in range(2)]

    def sc(c, M):
        return [[rm(c, M[r][s]) for s in range(2)] for r in range(2)]

    def madd(M, P):
        return [[ra(M[r][s], P[r][s]) for s in range(2)] for r in range(2)]

    Z, O1 = (0, 0), (1, 0)
    a = 1
    b = next(t for t in range(Nn) if (a * a + t * t + 1) % Nn == 0)
    Id = [[O1, Z], [Z, O1]]
    I_ = [[Z, rneg(O1)], [O1, Z]]
    J_ = [[(a, 0), (b, 0)], [(b, 0), ((-a) % Nn, 0)]]
    K_ = mm(I_, J_)
    BASIS = [Id, I_, J_, K_]

    def mat(x):
        M = [[Z, Z], [Z, Z]]
        for t, c in enumerate(x.coefficient_tuple()):
            M = madd(M, sc(kmod(c), BASIS[t]))
        return M

    def det(M):
        return ra(rm(M[0][0], M[1][1]), rneg(rm(M[0][1], M[1][0])))

    for x, y in [(units[5], units[77]), (N2[3], N3[10])]:
        assert mm(mat(x), mat(y)) == mat(x * y), "splitting is multiplicative"
        assert det(mat(x)) == kmod(x.reduced_norm())

    def norm_pt(v):
        if unit(v[0]):
            return (O1, rm(v[1], rinv(v[0])))
        assert unit(v[1])
        return (rm(v[0], rinv(v[1])), O1)

    def act(M, p):
        return norm_pt((ra(rm(M[0][0], p[0]), rm(M[0][1], p[1])), ra(rm(M[1][0], p[0]), rm(M[1][1], p[1]))))

    R = [(x, y) for x in range(Nn) for y in range(Nn)]
    pts = [(O1, t) for t in R] + [(s, O1) for s in R if not unit(s)]
    assert len(pts) == 10 * 9 ** (n - 1)
    UM = [mat(u) for u in units]
    cls, reps, e = {}, [], []
    for p in pts:
        if p in cls:
            continue
        orb = {act(U, p) for U in UM}
        for q in orb:
            cls[q] = len(reps)
        reps.append(p)
        e.append(120 // len(orb) // 2)
    h = len(reps)
    # Hecke at (2)
    D2 = [mat(d) for d in N2]
    B = np.zeros((h, h))
    for c, p in enumerate(reps):
        for M in D2:
            B[c, cls[act(M, p)]] += 1
    assert np.all(B % 120 == 0)
    B /= 120
    assert np.all(B.sum(1) == 5)
    m = 1.0 / np.array(e, float)
    assert np.allclose(m[:, None] * B, (m[:, None] * B).T), "balance"
    # Fricke at 3^n
    D3 = [mat(x) for x in N3]
    W = [None] * h
    U3 = [None] * h
    tries = 0
    while any(w is None for w in W) or any(u is None for u in U3) or tries < 40 * h:
        tries += 1
        fs = [random.choice(D3) for _ in range(n)]
        Mrest = Id
        for F in fs[1:]:
            Mrest = mm(Mrest, F)
        M = mm(fs[0], Mrest)
        if all(M[r][s][0] % 3 == 0 and M[r][s][1] % 3 == 0 for r in range(2) for s in range(2)):
            continue  # not primitive
        col = next(c for c in range(2) if unit(M[0][c]) or unit(M[1][c]))
        im = norm_pt((M[0][col], M[1][col]))
        adj = [[M[1][1], rneg(M[0][1])], [rneg(M[1][0]), M[0][0]]]
        col = next(c for c in range(2) if unit(adj[0][c]) or unit(adj[1][c]))
        ke = norm_pt((adj[0][col], adj[1][col]))
        ci, ck = cls[im], cls[ke]
        assert W[ci] is None or W[ci] == ck, "Fricke well defined"
        W[ci] = ck
        row = np.zeros(h)
        for F in D3:
            MF = mm(M, F)
            if all(MF[r][t][0] % 3 == 0 and MF[r][t][1] % 3 == 0 for r in range(2) for t in range(2)):
                continue  # gamma pi backtracks
            G2 = mm(Mrest, F)
            col = next(c for c in range(2) if unit(G2[0][c]) or unit(G2[1][c]))
            row[cls[norm_pt((G2[0][col], G2[1][col]))]] += 1
        assert np.all(row % 120 == 0)
        row /= 120
        assert row.sum() == 9, row.sum()
        assert U3[ci] is None or np.array_equal(U3[ci], row), "U_3 well defined"
        U3[ci] = row
    PW = np.zeros((h, h))
    for c in range(h):
        PW[c, W[c]] = 1
    U = np.array(U3)
    Mm = np.diag(1.0 / np.array(e, float))
    Ustar = np.linalg.inv(Mm) @ U.T @ Mm
    res3 = {"U3_rows_sum_9": True, "U3_commutes_with_B": bool(np.allclose(U @ B, B @ U)),
            "W_U3_W_eq_U3_adjoint": bool(np.allclose(PW_(W, h) @ U @ PW_(W, h), Ustar)),
            "U3_normal": bool(np.allclose(U @ Ustar, Ustar @ U)),
            "U3_eq_adjoint": bool(np.allclose(U, Ustar))}
    # steps at 3 after which any light is exactly even (only the photon left), and the same for the reversed step
    mvec = 1.0 / np.array(e, float)
    Proj = np.ones((h, 1)) @ (mvec / mvec.sum())[None, :]
    def steps_to_even(X):
        P = np.eye(h)
        for k in range(0, 3 * n + 3):
            if np.allclose(P, Proj, atol=1e-10):
                return k
            P = P @ (X / 9)
        return None
    res3["U3_steps_to_even"] = steps_to_even(U)
    res3["U3_adjoint_steps_to_even"] = steps_to_even(Ustar)
    res3["probe_step_distance_from_even_after_those_steps"] = float(np.abs(np.linalg.matrix_power(B / 5, max(1, res3["U3_steps_to_even"] or 1)) - Proj).max())
    res = {"page": n, "level": Nn, "classes": h, "fricke_samples": tries,
           "W_squared_is_1": bool(all(W[W[c]] == c for c in range(h))),
           "WB_eq_BW": bool(np.allclose(PW @ B, B @ PW)),
           "W_preserves_units": bool(all(e[W[c]] == e[c] for c in range(h))),
           "fixed_classes": int(sum(W[c] == c for c in range(h)))}
    # symmetrised operators and the split
    s = np.sqrt(m)
    S = (s[:, None] * B) / s[None, :]
    PWs = (s[:, None] * PW) / s[None, :]
    assert np.allclose(S, S.T) and np.allclose(PWs, PWs.T)
    wv, wV = np.linalg.eigh(PWs)
    split = {}
    for sign in (1, -1):
        V = wV[:, np.abs(wv - sign) < 1e-8]
        lam = np.sort(np.linalg.eigvalsh(V.T @ S @ V)) if V.shape[1] else np.array([])
        split[sign] = lam
    allspec = np.sort(np.linalg.eigvalsh(S))
    stored = json.load(open(os.path.join(HERE, 'tower_graphs.json')))
    pg = next(p for p in stored["pages"] if p["page"] == n)
    cusp = np.sort(allspec[np.abs(allspec - 5) > 1e-8])
    res["spectrum_matches_stored"] = bool(len(cusp) == len(pg["spectrum"]) and
                                          np.allclose(cusp, np.sort(pg["spectrum"]), atol=1e-8))
    for sign, name in ((1, "plus"), (-1, "minus")):
        lam = split[sign]
        photon = int(np.sum(np.abs(lam - 5) < 1e-8))
        cl = lam[np.abs(lam - 5) > 1e-8]
        res[name] = {"modes": int(len(lam)), "photon": photon, "matter": int(len(cl)),
                     "negative_lambda": int(np.sum(cl < -1e-9)), "zero_lambda": int(np.sum(np.abs(cl) < 1e-9)),
                     "eigenvalues": [round(float(x), 6) for x in cl]}
    # a pulse at one class and at its Fricke mirror: mirror images at every step
    c0 = next((c for c in range(h) if W[c] != c), 0)
    v = np.zeros(h); v[c0] = 1
    vw = np.zeros(h); vw[W[c0]] = 1
    T = B / 5
    ok = True
    for _ in range(12):
        ok &= np.allclose(PW @ v, vw)
        v, vw = v @ T, vw @ T
    res["pulse_and_mirror_stay_mirrored_12_steps"] = bool(ok)
    res.update(res3)
    # on each eigenspace of B: U_3's eigenvalues, Jordan blocks, and W
    Us = (s[:, None] * U) / s[None, :]
    bv, bV = np.linalg.eigh(S)
    groups = []
    for lam in sorted(set(np.round(bv, 6))):
        V = bV[:, np.abs(bv - lam) < 1e-6]
        k = V.shape[1]
        Uk = V.T @ Us @ V
        Wk = V.T @ PWs @ V
        ev = np.linalg.eigvals(Uk)
        ranks = [int(np.linalg.matrix_rank(np.linalg.matrix_power(Uk, j), tol=1e-7)) for j in range(1, k + 1)]
        wsig = np.round(np.linalg.eigvalsh((Wk + Wk.T) / 2), 6)
        # the copies as strands: layers L_j = ker U^j minus ker U^(j-1) (orthogonal); U maps L_j into L_(j-1) only?
        Ps, prev = [], np.zeros((k, k))
        for j in range(1, k + 1):
            Nj = np.linalg.matrix_power(Uk, j)
            ev2, Q = np.linalg.eigh(Nj.T @ Nj)
            Z = Q[:, ev2 < 1e-9 * max(1.0, ev2.max())]
            Pj = Z @ Z.T
            Ps.append(Pj - prev); prev = Pj
            if np.allclose(Pj, np.eye(k)):
                break
        off = 0.0
        for a_ in range(len(Ps)):
            for b_ in range(len(Ps)):
                if a_ != b_ - 1:
                    off = max(off, float(np.abs(Ps[a_] @ Uk @ Ps[b_]).max()))
        # the mirror on the strands: W maps layer j to layer d + 1 - j inside each chain? report W's block pattern
        wpat = [[round(float(np.linalg.norm(Ps[a_] @ Wk @ Ps[b_])), 4) for b_ in range(len(Ps))] for a_ in range(len(Ps))]
        groups.append({"lambda_2": float(lam), "dim": k, "strand_dims": [int(round(np.trace(P_))) for P_ in Ps],
                       "U3_off_shift": off, "W_between_strands": wpat,
                       "U3_eigenvalues": sorted([[round(float(z.real), 4), round(float(z.imag), 4)] for z in ev]),
                       "U3_power_ranks": ranks, "W_signs": [int(round(x)) for x in wsig],
                       "U3_normal_here": bool(np.allclose(Uk @ Uk.T, Uk.T @ Uk, atol=1e-8))})
    res["eigenspaces"] = groups
    res["viewer"] = {"units": [int(x) for x in e], "B": [[int(x) for x in r] for r in B.astype(int)],
                     "U3": [{str(j): int(v) for j, v in enumerate(r) if v} for r in U.astype(int)], "W": [int(w) for w in W]}
    return res


def PW_(W, h):
    P = np.zeros((h, h))
    for c in range(h):
        P[c, W[c]] = 1
    return P


nmax = int(sys.argv[1]) if len(sys.argv) > 1 else 4
out = []
for n in range(1, nmax + 1):
    r = run(n)
    out.append(r)
    show = {k: v for k, v in r.items() if k not in ("plus", "minus", "eigenspaces", "viewer")}
    print(json.dumps(show))
    for g in r["eigenspaces"]:
        print("  ", json.dumps(g))
    sys.stdout.flush()
json.dump(out, open(os.path.join(HERE, 'fricke_level.json'), 'w'))
