"""two_sheets (quick test, 2026-11-18; Tom: "have you seen the golay code", "wondering if we are seeing hammond for d8 and
golay for compressed", "maybe its two sheets at different dimensions swapping and the code changes"): one shared sheet,
two choices of the second sheet, and which code sits under it, at d = 8, 16, 24, 32.

For a doubly-even self-dual binary code C of length n (all-ones in C), in the scaling of Conway–Sloane ch. 4 §11:
  sheet 0   L0 = { y/sqrt2 : y in Z^n, y mod 2 in C, sum y = 0 mod 4 }                      (norm y.y/2)
  sheet A   L0 + sqrt2 e_1 = { y/sqrt2 : y mod 2 in C, sum y = 2 mod 4 }   -> L0 u A = Construction A of C
  sheet B   { x/sqrt8 : every x_i odd, {i : x_i = 3 mod 4} in C, sum x = 4 mod 8 }  (norm x.x/8) -> L0 u B
L0 u B with C = Golay is the Leech lattice; E8 = D8 u (D8 + spinor) is the d = 8 case of the same picture (record:
Vendor/Nov02/E8Absorption.lean).  Measured: the codes (extended binary quadratic-residue codes at p = 7, 23, 31, which are
Hamming [8,4,4], Golay [24,12,8], [32,16,8]; Reed–Muller RM(1,3), RM(2,5); e8+e8 and d16+ at 16), their weight
enumerators, whether the swap x -> -1/x on P^1(F_p) (cusp infinity <-> cusp 0) preserves the QR code, and the first theta
coefficients of L0, L0 u A, L0 u B (norms 1..5; an odd norm means the lattice is odd).
Integer arithmetic, a quick test, not a receipt.  Usage (repo root): /usr/bin/python3 -I .../two_sheets.py
"""
import itertools


def rank_f2(rows):
    rows = [r for r in rows]
    basis = []
    for r in rows:
        for b in basis:
            r = min(r, r ^ b)
        if r:
            basis.append(r)
    return basis


def span(basis):
    words = [0]
    for b in basis:
        words += [w ^ b for w in words]
    return words


def enum(words, n):
    A = [0] * (n + 1)
    for w in words:
        A[bin(w).count("1")] += 1
    return {k: v for k, v in enumerate(A) if v}


def vec(bits):
    return sum(1 << i for i, b in enumerate(bits) if b)


def qr_extended(p):
    """Extended binary QR code of length p + 1: coordinates 0..p-1 and infinity = p."""
    Q = {(x * x) % p for x in range(1, p)}
    best = None
    for S in (Q, set(range(1, p)) - Q):
        for with0 in (False, True):
            gen = [1 if (i in S or (with0 and i == 0)) else 0 for i in range(p)]
            rows = [vec(gen[-s:] + gen[:-s]) for s in range(p)]
            B = rank_f2(rows)
            if len(B) != (p + 1) // 2:
                continue
            ext = [b | ((bin(b).count("1") & 1) << p) for b in B]
            W = span(rank_f2(ext))
            dmin = min(bin(w).count("1") for w in W if w)
            if best is None or dmin > best[0]:
                best = (dmin, W)
    return best[1]


def fricke_ok(W, p):
    """Does x -> -1/x on P^1(F_p) (0 <-> infinity) map the code to itself?"""
    inf = p
    img = {}
    for x in range(p + 1):
        if x == inf:
            img[x] = 0
        elif x == 0:
            img[x] = inf
        else:
            img[x] = (-pow(x, -1, p)) % p
    S = set(W)
    for w in W:
        v = 0
        for x in range(p + 1):
            if (w >> x) & 1:
                v |= 1 << img[x]
        if v not in S:
            return False
    return True


def rm(r, m):
    pts = list(itertools.product((0, 1), repeat=m))
    rows = []
    for k in range(r + 1):
        for S in itertools.combinations(range(m), k):
            rows.append(vec([int(all(pt[i] for i in S)) for pt in pts]))
    return span(rank_f2(rows))


def d16plus():
    rows = [vec([1 if j in (2 * i, 2 * i + 1, 2 * i + 2, 2 * i + 3) else 0 for j in range(16)]) for i in range(7)]
    rows.append(vec([j % 2 for j in range(16)]))
    return span(rank_f2(rows))


def direct_sum(W1, n1, W2):
    return [a | (b << n1) for a in W1 for b in W2]


def poly_mul(P, R, NMAX, M):
    out = [[0] * M for _ in range(NMAX + 1)]
    for a in range(NMAX + 1):
        for s in range(M):
            if P[a][s]:
                for b in range(NMAX + 1 - a):
                    for t in range(M):
                        if R[b][t]:
                            out[a + b][(s + t) % M] += P[a][s] * R[b][t]
    return out


def poly_pow(P, k, NMAX, M):
    out = [[0] * M for _ in range(NMAX + 1)]
    out[0][0] = 1
    for _ in range(k):
        out = poly_mul(out, P, NMAX, M)
    return out


def coord_poly(vals, NMAX, M):
    P = [[0] * M for _ in range(NMAX + 1)]
    for v in vals:
        if v * v <= NMAX:
            P[v * v][v % M] += 1
    return P


def theta(A, n, sheet, LMAX=5):
    """Coefficients of lattice norms 1/2, 1, ..., LMAX (in steps of 1/2) for sheet in {'0', 'A', 'B'}."""
    if sheet in "0A":
        NMAX, M, scale = 2 * LMAX, 4, 2                # y.y = 2 * norm
        on = coord_poly([v for v in range(-3, 4) if v % 2], NMAX, M)
        off = coord_poly([v for v in range(-3, 4) if v % 2 == 0], NMAX, M)
        target = 0 if sheet == "0" else 2
    else:
        NMAX, M, scale = 8 * LMAX, 8, 8                # x.x = 8 * norm
        on = coord_poly([v for v in range(-7, 8) if v % 4 == 3], NMAX, M)     # x_i = 3 mod 4 on the codeword
        off = coord_poly([v for v in range(-7, 8) if v % 4 == 1], NMAX, M)
        target = 4
    tot = [0] * (NMAX + 1)
    for w, cnt in A.items():
        P = poly_mul(poly_pow(on, w, NMAX, M), poly_pow(off, n - w, NMAX, M), NMAX, M)
        for a in range(NMAX + 1):
            tot[a] += cnt * P[a][target]
    return {a / scale: tot[a] for a in range(1, NMAX + 1) if tot[a]}


def fmt(th):
    return ", ".join(f"{(int(k) if k == int(k) else k)}: {v}" for k, v in sorted(th.items())) or "none"


if __name__ == "__main__":
    print("## codes")
    codes = {}
    for p in (7, 23, 31):
        W = qr_extended(p)
        A = enum(W, p + 1)
        codes[f"QR({p}) ext"] = (W, p + 1, A)
        print(f"extended QR code mod {p}: [{p + 1}, {len(W).bit_length() - 1}], weights {A}, "
              f"swap 0 <-> infinity (x -> -1/x) preserves it: {fricke_ok(W, p)}")
    for name, (r, m) in (("RM(1,3)", (1, 3)), ("RM(2,5)", (2, 5))):
        W = rm(r, m)
        codes[name] = (W, 2 ** m, enum(W, 2 ** m))
        print(f"{name}: [{2 ** m}, {len(W).bit_length() - 1}], weights {codes[name][2]}")
    h = codes["RM(1,3)"][0]
    codes["e8+e8"] = (direct_sum(h, 8, h), 16, enum(direct_sum(h, 8, h), 16))
    codes["d16+"] = (d16plus(), 16, enum(d16plus(), 16))
    for name in ("e8+e8", "d16+"):
        print(f"{name}: [16, {len(codes[name][0]).bit_length() - 1}], weights {codes[name][2]}")
    print()
    print("## sheets: theta coefficients by norm (norm: count); odd norm => odd lattice")
    print("| code | n | sheet 0 alone (index 2) | sheet 0 u A (Construction A) | sheet 0 u B (odd sheet) |")
    for name in ("RM(1,3)", "QR(7) ext", "e8+e8", "d16+", "QR(23) ext", "QR(31) ext", "RM(2,5)"):
        W, n, A = codes[name]
        t0, tA, tB = theta(A, n, "0"), theta(A, n, "A"), theta(A, n, "B")
        uA = {k: t0.get(k, 0) + tA.get(k, 0) for k in set(t0) | set(tA)}
        uB = {k: t0.get(k, 0) + tB.get(k, 0) for k in set(t0) | set(tB)}
        print(f"| {name} | {n} | {fmt(t0)} | {fmt(uA)} | {fmt(uB)} |")
