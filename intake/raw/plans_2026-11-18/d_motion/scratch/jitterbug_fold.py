"""jitterbug_fold (quick test, 2026-11-18; Tom: "can you push the jitterbug down further please to triangle"): carry the jitterbug
past the octahedron with its 8 rigid triangles and its 12 joints kept shut, first to the tetrahedron with every face two deep, then to
one triangle eight deep.

Triangle e in {+-1}^3 has corners c = 0, 1, 2 on the z-, x-, y-axis at the octahedron: (0,0,e3), (e1,0,0), (0,e2,0).  Corner c of e
is jointed to corner c of e with coordinate c flipped (c = 0 flips e1, 1 flips e2, 2 flips e3): the 12 edges of the cube on {+-1}^3.
Stage 1 target, the tetrahedron 1/2(+-1, +-1, +-1) with product +1: odd e (e1 e2 e3 = -1) to the face with normal e, its corner on
axis j to 1/2 (e with coordinate j flipped); even e to the face with normal -e, corner on axis j to 1/2 (-e with coordinate s(j)
flipped), s = (1 -> 3, 2 -> 1, 3 -> 2).  With that choice the joints are shut at the tetrahedron.  Octahedron, target and joint
pattern are all fixed by the half-turns diag(1,-1,-1), diag(-1,1,-1), diag(-1,-1,1), so stage 1 is sought with that symmetry (one
odd and one even triangle free, 9 joint equations).  Stage 2 target: every triangle's corner c on the corner c of the bottom face's
odd triangle (-,-,-), which shuts every joint; no symmetry, 8 triangles free, 36 joint equations.
Method (both stages): a path on the joint-shut configurations from start to target.  Each step moves the free triangles by the part
of (target - current) that keeps the joints shut to first order (the projection onto the kernel of the joint Jacobian), then
Gauss-Newton puts the joints back exactly.  A stage that stalls short of its target is reported as stalled.  Pure Python, no receipt.
Usage (repo root): /usr/bin/python3 -I intake/raw/plans_2026-11-18/d_motion/scratch/jitterbug_fold.py
"""
import json
import math
import os
import itertools

H = 0.5
SIG = {1: 3, 2: 1, 3: 2}
AXJ = [3, 1, 2]


def sub(a, b): return [a[i] - b[i] for i in range(3)]
def add(a, b): return [a[i] + b[i] for i in range(3)]
def mul(a, s): return [v * s for v in a]
def dot(a, b): return sum(a[i] * b[i] for i in range(len(a)))
def cross(a, b): return [a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0]]
def norm(a): return math.sqrt(dot(a, a))
def unit(a): return mul(a, 1 / norm(a))
def cent(T): return mul(add(add(T[0], T[1]), T[2]), 1 / 3)
def had(g, p): return [g[i] * p[i] for i in range(3)]


def octa(e): return [[0, 0, e[2]], [e[0], 0, 0], [0, e[1], 0]]


def tetra(e):
    odd = e[0] * e[1] * e[2] < 0; out = []
    for j in AXJ:
        u = list(e) if odd else [-v for v in e]; k = j if odd else SIG[j]; u[k - 1] = -u[k - 1]; out.append(mul(u, H))
    return out


def frame(T):
    f1 = unit(sub(T[1], T[0])); f3 = unit(cross(sub(T[1], T[0]), sub(T[2], T[0]))); f2 = cross(f3, f1)
    return [f1, f2, f3]


def mat_to_quat(R):
    t = R[0][0] + R[1][1] + R[2][2]
    if t > 0:
        s = math.sqrt(t + 1) * 2
        q = [s / 4, (R[2][1] - R[1][2]) / s, (R[0][2] - R[2][0]) / s, (R[1][0] - R[0][1]) / s]
    elif R[0][0] > R[1][1] and R[0][0] > R[2][2]:
        s = math.sqrt(1 + R[0][0] - R[1][1] - R[2][2]) * 2
        q = [(R[2][1] - R[1][2]) / s, s / 4, (R[0][1] + R[1][0]) / s, (R[0][2] + R[2][0]) / s]
    elif R[1][1] > R[2][2]:
        s = math.sqrt(1 + R[1][1] - R[0][0] - R[2][2]) * 2
        q = [(R[0][2] - R[2][0]) / s, (R[0][1] + R[1][0]) / s, s / 4, (R[1][2] + R[2][1]) / s]
    else:
        s = math.sqrt(1 + R[2][2] - R[0][0] - R[1][1]) * 2
        q = [(R[1][0] - R[0][1]) / s, (R[0][2] + R[2][0]) / s, (R[1][2] + R[2][1]) / s, s / 4]
    return q if q[0] >= 0 else mul(q, -1)


def qmul(p, q):
    a, b, c, d = p; e, f, g, h = q
    return [a * e - b * f - c * g - d * h, a * f + b * e + c * h - d * g, a * g - b * h + c * e + d * f, a * h + b * g - c * f + d * e]


def qconj(q): return [q[0], -q[1], -q[2], -q[3]]


def qrot(q, v):
    u = q[1:]; t = mul(cross(u, v), 2)
    return add(add(v, mul(t, q[0])), cross(u, t))


def qexp(w):
    a = norm(w)
    if a < 1e-15: return [1.0, w[0] / 2, w[1] / 2, w[2] / 2]
    k = math.sin(a / 2) / a
    return [math.cos(a / 2), w[0] * k, w[1] * k, w[2] * k]


def qlog(q):
    if q[0] < 0: q = mul(q, -1)
    s = norm(q[1:])
    if s < 1e-15: return mul(q[1:], 2)
    return mul(q[1:], 2 * math.atan2(s, q[0]) / s)


def pose_to(A, B):
    """The rigid motion taking A's corners to B's corners, label by label, as (quaternion about A's centroid, new centroid)."""
    FA, FB = frame(A), frame(B)
    R = [[sum(FB[k][i] * FA[k][j] for k in range(3)) for j in range(3)] for i in range(3)]
    return mat_to_quat(R), cent(B)


def corners(A, q, c):
    cA = cent(A)
    return [add(c, qrot(q, sub(p, cA))) for p in A]


def solve(M, b):
    n = len(b); M = [M[i][:] + [b[i]] for i in range(n)]
    for i in range(n):
        p = max(range(i, n), key=lambda r: abs(M[r][i])); M[i], M[p] = M[p], M[i]
        piv = M[i][i]
        for r in range(i + 1, n):
            f = M[r][i] / piv
            if f:
                Mr, Mi = M[r], M[i]
                for k in range(i, n + 1): Mr[k] -= f * Mi[k]
    x = [0.0] * n
    for i in range(n - 1, -1, -1):
        x[i] = (M[i][n] - sum(M[i][k] * x[k] for k in range(i + 1, n))) / M[i][i]
    return x


class Linkage:
    """Free triangles (reference corners A, pose q, c) and joints ((i, ci, gi), (j, cj, gj)): gi * corner ci of i = gj * corner cj of j."""

    def __init__(self, refs, joints):
        self.refs, self.joints, self.n = refs, joints, len(refs)

    def all_corners(self, P): return [corners(self.refs[i], P[i][0], P[i][1]) for i in range(self.n)]

    def resid(self, P):
        C = self.all_corners(P); r = []
        for (i, ci, gi), (j, cj, gj) in self.joints: r += sub(had(gi, C[i][ci]), had(gj, C[j][cj]))
        return r

    def jac(self, P):
        C = self.all_corners(P); J = []
        E = [[1, 0, 0], [0, 1, 0], [0, 0, 1]]
        for (i, ci, gi), (j, cj, gj) in self.joints:
            rows = [[0.0] * (6 * self.n) for _ in range(3)]
            for (t, ct, g, sgn) in ((i, ci, gi, 1), (j, cj, gj, -1)):
                rr = sub(C[t][ct], P[t][1])
                for k in range(3):
                    col_w = had(g, cross(E[k], rr)); col_d = had(g, E[k])
                    for a in range(3):
                        rows[a][6 * t + k] += sgn * col_w[a]; rows[a][6 * t + 3 + k] += sgn * col_d[a]
            J += rows
        return J

    def step(self, P, x):
        return [(qmul(qexp(x[6 * i:6 * i + 3]), P[i][0]), add(P[i][1], x[6 * i + 3:6 * i + 6])) for i in range(self.n)]

    def pinv_apply(self, J, b, lam=1e-12):
        """J^T (J J^T + lam)^-1 b."""
        m = len(J); JJ = [[dot(J[a], J[b_]) + (lam if a == b_ else 0.0) for b_ in range(m)] for a in range(m)]
        y = solve(JJ, b)
        return [sum(J[a][k] * y[a] for a in range(m)) for k in range(len(J[0]))]

    def shut(self, P):
        for _ in range(30):
            r = self.resid(P)
            if max(abs(v) for v in r) < 1e-13: break
            P = self.step(P, mul(self.pinv_apply(self.jac(P), r), -1))
        return P, max(abs(v) for v in self.resid(P))

    def plan(self, P, T, h=0.004, keep=0.12, max_steps=20000):
        """Walk from P towards the target poses T on the joint-shut set; keyframes every `keep` of arc length."""
        frames, arc, last, worst = [P], 0.0, 0.0, 0.0
        for it in range(max_steps):
            d = []
            for i in range(self.n): d += qlog(qmul(T[i][0], qconj(P[i][0]))) + sub(T[i][1], P[i][1])
            dist = norm(d)
            if dist < 1e-10: break
            J = self.jac(P); v = sub_n(d, self.pinv_apply(J, [dot(row, d) for row in J], 1e-10))
            nv = norm(v)
            if nv < 1e-7 * max(1.0, dist):
                if dist < 1e-6: break
                return frames, arc, worst, f"stalled at distance {dist:.4f} after {it} steps"
            t = min(1.0, h / nv) if dist > h else 1.0
            P, r = self.shut(self.step(P, mul(v, t))); worst = max(worst, r); arc += nv * t
            if arc - last >= keep: frames.append(P); last = arc
        frames.append(T)
        return frames, arc, worst, f"reached the target (last step from distance {dist:.1e})"


def sub_n(a, b): return [a[i] - b[i] for i in range(len(a))]


def flat(P): return [[round(v, 6) for v in list(q) + list(c)] for (q, c) in P]


if __name__ == "__main__":
    SIGNS = list(itertools.product((-1, 1), repeat=3))
    out = {"source": "intake/raw/plans_2026-11-18/d_motion/scratch/jitterbug_fold.py", "signs": [list(e) for e in SIGNS]}
    # stage 1: octahedron -> doubled tetrahedron, with the three half-turns: free o = (+,+,-), E = (+,+,+)
    o, E = (1, 1, -1), (1, 1, 1); I = (1, 1, 1); G1, G2 = (1, -1, -1), (-1, 1, -1)
    L1 = Linkage([octa(o), octa(E)], [((0, 0, I), (1, 0, G2)), ((0, 1, I), (1, 1, G1)), ((0, 2, I), (1, 2, I))])
    P0 = [((1.0, 0.0, 0.0, 0.0), cent(octa(o))), ((1.0, 0.0, 0.0, 0.0), cent(octa(E)))]
    P0 = [(list(q), c) for q, c in P0]
    T1 = [pose_to(octa(o), tetra(o)), pose_to(octa(E), tetra(E))]
    f1, arc1, w1, msg1 = L1.plan(P0, T1)
    print(f"stage 1 (octahedron -> tetrahedron, half-turn symmetric): {msg1}; path length {arc1:.3f}, "
          f"{len(f1)} keyframes, largest joint residual after each step {w1:.1e}")
    out["stage1"] = {"free": [list(o), list(E)], "frames": [flat(P) for P in f1], "result": msg1, "length": arc1, "residual": w1}
    # stage 2: doubled tetrahedron -> one triangle eight deep; every triangle free
    idx = {e: k for k, e in enumerate(SIGNS)}
    joints = []
    for e in SIGNS:
        if e[0] * e[1] * e[2] < 0:
            for c in range(3):
                f = list(e); f[c] = -f[c]; joints.append(((idx[e], c, I), (idx[tuple(f)], c, I)))
    L2 = Linkage([octa(e) for e in SIGNS], joints)
    P1 = [(list(pose_to(octa(e), tetra(e))[0]), cent(tetra(e))) for e in SIGNS]
    print(f"stage 2 start: joint residual at the tetrahedron {max(abs(v) for v in L2.resid(P1)):.1e} over {len(joints)} joints")
    base = tetra((-1, -1, -1))
    T2 = [pose_to(octa(e), base) for e in SIGNS]
    print(f"stage 2 target: joint residual on the stack {max(abs(v) for v in L2.resid([(list(q), c) for q, c in T2])):.1e}")
    f2, arc2, w2, msg2 = L2.plan(P1, [(list(q), c) for q, c in T2])
    print(f"stage 2 (tetrahedron -> one triangle eight deep): {msg2}; path length {arc2:.3f}, "
          f"{len(f2)} keyframes, largest joint residual after each step {w2:.1e}")
    out["stage2"] = {"frames": [flat(P) for P in f2], "result": msg2, "length": arc2, "residual": w2}
    here = os.path.dirname(os.path.abspath(__file__))
    with open(os.path.join(here, "jitterbug_fold.json"), "w") as fh:
        json.dump(out, fh)
    print("wrote jitterbug_fold.json")
