"""Quick test (not a receipt): along the jitterbug past the octahedron, do triangles pass through each other, do they stay in
{111} planes, and how much of their motion is the jitterbug's own mode?

Tom, 2026-11-18: "yes and are the assembeling the miller planes and follwoing the moding", "like are you doing this mathematically
or just illustartive".

Input: the keyframes of jitterbug_fold.json (written by jitterbug_fold.py). Between keyframes each triangle's turn is slerped and its
centre moved straight, then Gauss-Newton (least-norm steps in the 48 coordinates) shuts the 12 joints, as the page does; 10 frames per
keyframe interval. Twist 0 to 1 (Fuller's jitterbug, the formula) is run the same way as a control.
Per frame:
  - crossings: for each of the 28 pairs of triangles, the segment where the two triangles meet (Moller's interval test on the line
    where the two planes meet). It counts as passing through only if the segment's midpoint lies inside both triangles by a
    margin: its smallest barycentric coordinate in either triangle (its depth) is > 1e-4. A shared corner, a shared edge or an edge
    resting on a face is contact, not crossing (the keyframes are stored to 6 decimals, so contacts come out about 1e-6 apart). Coplanar
    pairs (planes within 1e-6) are counted apart;
  - {111}: the angle between each triangle's normal and the nearest cube diagonal (±1, ±1, ±1)/√3;
  - the mode: between consecutive frames each triangle moves by a turn w and a shift v. The jitterbug's own mode is the turn about the
    triangle's normal and the shift along it; its share is (r²|w·n|² + |v·n|²)/(r²|w|² + |v|²), r = √(2/3) the circumradius.
Run: sage -python intake/raw/plans_2026-11-18/d_motion/scratch/fold_check.py
"""
import json, math, os, itertools
import numpy as np

here = os.path.dirname(os.path.abspath(__file__))
F = json.load(open(os.path.join(here, 'jitterbug_fold.json'), encoding='utf-8'))
SIGNS = [tuple(e) for e in F['signs']]
R = math.sqrt(2 / 3)
HALF = {(1, 1, 1): [1, 0, 0, 0], (1, -1, -1): [0, 1, 0, 0], (-1, 1, -1): [0, 0, 1, 0], (-1, -1, 1): [0, 0, 0, 1]}


def qmul(p, q):
    a, b, c, d = p; e, f, g, h = q
    return np.array([a * e - b * f - c * g - d * h, a * f + b * e + c * h - d * g, a * g - b * h + c * e + d * f, a * h + b * g - c * f + d * e])


def qrot(q, v):
    u = np.array(q[1:]); t = 2 * np.cross(u, v)
    return v + q[0] * t + np.cross(u, t)


def qexp(w):
    a = np.linalg.norm(w)
    if a < 1e-15:
        return np.array([1, *(w / 2)])
    return np.array([math.cos(a / 2), *(w * math.sin(a / 2) / a)])


def qlog(q):
    q = q if q[0] >= 0 else -q
    s = np.linalg.norm(q[1:])
    return np.zeros(3) if s < 1e-15 else q[1:] * (2 * math.atan2(s, q[0]) / s)


def slerp(a, b, t):
    d = float(a @ b)
    if d < 0:
        b, d = -b, -d
    if d > 0.9995:
        r = a + t * (b - a); return r / np.linalg.norm(r)
    th = math.acos(d); s = math.sin(th)
    return (math.sin((1 - t) * th) * a + math.sin(t * th) * b) / s


def octa(e): return [np.array([0, 0, e[2]], float), np.array([e[0], 0, 0], float), np.array([0, e[1], 0], float)]


def corners(e, q, c):
    c0 = np.array(e, float) / 3
    return [c + qrot(q, p - c0) for p in octa(e)]


JOINTS = []
for i, e in enumerate(SIGNS):
    if e[0] * e[1] * e[2] < 0:
        for c in range(3):
            f = list(e); f[c] = -f[c]; JOINTS.append((i, SIGNS.index(tuple(f)), c))


def all_corners(P): return [corners(e, *P[i]) for i, e in enumerate(SIGNS)]


def gap(P):
    C = all_corners(P); return max(np.linalg.norm(C[i][c] - C[j][c]) for i, j, c in JOINTS)


def shut(P, iters=12):
    g = gap(P)
    for _ in range(iters):
        if g < 1e-13:
            break
        C = all_corners(P); r = []; J = []
        for i, j, c in JOINTS:
            d = C[i][c] - C[j][c]
            for a in range(3):
                r.append(d[a]); row = np.zeros(48)
                for t, sg in ((i, 1), (j, -1)):
                    rr = C[t][c] - P[t][1]
                    for k in range(3):
                        ek = np.zeros(3); ek[k] = 1
                        row[6 * t + k] += sg * np.cross(ek, rr)[a]; row[6 * t + 3 + k] += sg * ek[a]
                J.append(row)
        x = -np.linalg.lstsq(np.array(J), np.array(r), rcond=None)[0]
        Q = [(qmul(qexp(x[6 * t:6 * t + 3]), P[t][0]) / np.linalg.norm(qmul(qexp(x[6 * t:6 * t + 3]), P[t][0])), P[t][1] + x[6 * t + 3:6 * t + 6]) for t in range(8)]
        g2 = gap(Q)
        if not g2 < g:
            break
        P, g = Q, g2
    return P


def stage1(fr):
    o, E = F['stage1']['free']; out = []
    for e in SIGNS:
        odd = e[0] * e[1] * e[2] < 0; f = fr[0] if odd else fr[1]; g = tuple(e[i] * (o if odd else E)[i] for i in range(3)); h = np.array(HALF[g], float)
        q = qmul(qmul(h, np.array(f[:4])), h * [1, -1, -1, -1]); out.append((q / np.linalg.norm(q), np.array([g[i] * f[4 + i] for i in range(3)])))
    return out


def stage2(fr): return [(np.array(f[:4]) / np.linalg.norm(f[:4]), np.array(f[4:])) for f in fr]


def path(frames, pose, sub=10):
    K = [pose(fr) for fr in frames]; out = [shut(K[0])]
    for k in range(len(K) - 1):
        A, B = K[k], K[k + 1]
        for s in range(1, sub + 1):
            w = s / sub
            out.append(shut([(slerp(A[i][0], B[i][0], w), A[i][1] + w * (B[i][1] - A[i][1])) for i in range(8)]))
    return out


def jitter_path(n=200):  # twist 0 to 1, Fuller's jitterbug; poses from the formula's corners
    out = []
    for k in range(n + 1):
        x = 1 - k / n; y = (x + math.sqrt(4 - 3 * x * x)) / 2; P = []
        for e in SIGNS:
            T = [np.array([0, e[1] * x, e[2] * y]), np.array([e[0] * y, 0, e[2] * x]), np.array([e[0] * x, e[1] * y, 0])]
            P.append(T)
        out.append(P)
    return out


def tri_cross(T1, T2):
    """Length of the segment where the two triangles' interiors meet (0 if disjoint or touching at a point); None if coplanar."""
    n1 = np.cross(T1[1] - T1[0], T1[2] - T1[0]); n2 = np.cross(T2[1] - T2[0], T2[2] - T2[0])
    n1 /= np.linalg.norm(n1); n2 /= np.linalg.norm(n2)
    L = np.cross(n1, n2)
    if np.linalg.norm(L) < 1e-6:
        return None if abs(float(n1 @ (T2[0] - T1[0]))) < 1e-6 else 0.0
    L /= np.linalg.norm(L)

    def interval(T, n, p0):
        d = [float(n @ (v - p0)) for v in T]
        if all(x > 1e-12 for x in d) or all(x < -1e-12 for x in d):
            return None
        pts = []
        for a, b in ((0, 1), (1, 2), (0, 2)):
            if abs(d[a]) <= 1e-12:
                pts.append(T[a])
            if (d[a] > 1e-12 and d[b] < -1e-12) or (d[a] < -1e-12 and d[b] > 1e-12):
                pts.append(T[a] + (T[b] - T[a]) * (d[a] / (d[a] - d[b])))
        if abs(d[2]) <= 1e-12 and not any(np.allclose(T[2], p) for p in pts):
            pts.append(T[2])
        if not pts:
            return None
        s = [float(L @ p) for p in pts]
        return min(s), max(s)
    I1 = interval(T1, n2, T2[0]); I2 = interval(T2, n1, T1[0])
    if I1 is None or I2 is None:
        return 0.0
    lo, hi = max(I1[0], I2[0]), min(I1[1], I2[1])
    if hi - lo <= 1e-12:
        return 0.0
    # the midpoint of the overlap: a point on the line L inside both planes
    A = np.array([n1, n2, L]); b = np.array([float(n1 @ T1[0]), float(n2 @ T2[0]), (lo + hi) / 2])
    m = np.linalg.solve(A, b)

    def depth(T, p):
        v0, v1, v2 = T[1] - T[0], T[2] - T[0], p - T[0]
        d00, d01, d11, d20, d21 = v0 @ v0, v0 @ v1, v1 @ v1, v2 @ v0, v2 @ v1
        den = d00 * d11 - d01 * d01; bv = (d11 * d20 - d01 * d21) / den; bw = (d00 * d21 - d01 * d20) / den
        return min(1 - bv - bw, bv, bw)
    dp = min(depth(T1, m), depth(T2, m))
    return dp if dp > 1e-4 else 0.0


DIAG = [np.array(d, float) / math.sqrt(3) for d in itertools.product([-1, 1], repeat=3)]


def measure(frames_corners):
    worst, cop, a111, rows = (0.0, None, None), 0, [], []
    for k, C in enumerate(frames_corners):
        frame_worst, frame_cop = 0.0, 0
        for i, j in itertools.combinations(range(8), 2):
            L = tri_cross(C[i], C[j])
            if L is None:
                frame_cop += 1
            elif L > frame_worst:
                frame_worst = L
                if L > worst[0]:
                    worst = (L, k, (SIGNS[i], SIGNS[j]))
        cop = max(cop, frame_cop)
        ang = []
        for T in C:
            n = np.cross(T[1] - T[0], T[2] - T[0]); n /= np.linalg.norm(n)
            ang.append(math.degrees(math.acos(min(1.0, max(abs(float(n @ d)) for d in DIAG)))))
        a111.append(max(ang)); rows.append((frame_worst, frame_cop))
    return worst, cop, a111, rows


def modes(frames_corners):
    share = []
    for C0, C1 in zip(frames_corners, frames_corners[1:]):
        num = den = 0.0
        for T0, T1 in zip(C0, C1):
            c0 = sum(T0) / 3; c1 = sum(T1) / 3
            n = np.cross(T0[1] - T0[0], T0[2] - T0[0]); n /= np.linalg.norm(n)
            # the rotation taking T0 - c0 to T1 - c1 (Kabsch), as a turn vector
            A = np.array([p - c0 for p in T0]); B = np.array([p - c1 for p in T1])
            U, _, Vt = np.linalg.svd(A.T @ B); Dm = np.diag([1, 1, np.sign(np.linalg.det(Vt.T @ U.T))]); Rm = Vt.T @ Dm @ U.T
            ang = math.acos(max(-1.0, min(1.0, (np.trace(Rm) - 1) / 2)))
            ax = np.array([Rm[2, 1] - Rm[1, 2], Rm[0, 2] - Rm[2, 0], Rm[1, 0] - Rm[0, 1]])
            w = np.zeros(3) if np.linalg.norm(ax) < 1e-15 else ax / np.linalg.norm(ax) * ang
            v = c1 - c0
            num += R * R * float(w @ n) ** 2 + float(v @ n) ** 2; den += R * R * float(w @ w) + float(v @ v)
        share.append(num / den if den > 1e-20 else float('nan'))
    return share


out = []
for name, C in (('twist 0 to 1 (formula, control)', jitter_path()),
                ('twist 1 to 2 (stage 1)', [all_corners(P) for P in path(F['stage1']['frames'], stage1)]),
                ('twist 2 to 3 (stage 2)', [all_corners(P) for P in path(F['stage2']['frames'], stage2)])):
    worst, cop, a111, rows = measure(C)
    sh = [s for s in modes(C) if s == s]
    crossing_frames = [k for k, (w, _) in enumerate(rows) if w > 0]
    out.append(f'{name}: {len(C)} frames')
    out.append(f'  crossings: largest depth {worst[0]:.6f}' + (f' at frame {worst[1]} between {worst[2][0]} and {worst[2][1]}' if worst[1] is not None else '')
               + f'; frames where two triangles pass through each other: {len(crossing_frames)}' + (f' (frames {crossing_frames[0]} to {crossing_frames[-1]})' if crossing_frames else '')
               + f'; most coplanar pairs in one frame: {cop}')
    out.append(f'  {{111}}: largest angle of a triangle normal from the nearest cube diagonal: {max(a111):.4f} deg (first frame {a111[0]:.4f}, '
               f'last {a111[-1]:.4f}, middle {a111[len(a111) // 2]:.4f})')
    out.append(f'  mode: share of the motion that is the turn about the own normal plus the shift along it: mean {sum(sh) / len(sh):.4f}, '
               f'least {min(sh):.4f}, most {max(sh):.4f}')
txt = '\n'.join(out)
print(txt)
open(os.path.join(here, 'fold_check.out'), 'w', encoding='utf-8').write(txt + '\n')
