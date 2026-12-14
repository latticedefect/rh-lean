# tensor_watch (2026-12-14). Tom: "have we dug into that code and watched what happens"; "Yes, run it"; "sage math".
# Proposal (written before the run; the same text is in compute/receipts/2026-12-14_tensor_watch/RUN.md, and what OpenAI's
# tensor is, with Lean names and paper lines, is in SPEC.md there):
#   QUESTION: at LevelZ's windows (x = 50 ... 20000), where does the one-integer auxiliary's linear loss sit, and what in
#   OpenAI's ERH comparison replaces it, on the pieces that compute exactly: (A) Tom's flat and sin-weighted Vandermonde Z, its
#   excess split by the size of the modulus; (B) the same Vandermonde as their two-leg tensor (each prime's price B_p from the
#   Smith form, the real-place size, the product-formula total); (C) at the band primes p in (x, 3x], the integer's column
#   multiplicity floor(j/p) against the tag's Dwork valuation >= j(p-1)/p^2; (D) the digit gain (exact label ranks over Q and
#   F_q); (E) the per-output ledger m*S against (m + A) log q at real primes, beside the integer in the same band?
#   HYPOTHESIS: (A) E/(m x) settles (~0.077 flat, ~0.009 sin), more than half of the rounding part of E at moduli q > x/4;
#   (B) the matrix product formula holds and is much weaker than the integer's (total ~ N/log N against real size
#   ~ N log N); (C) in the band the integer captures a fraction of 1/p falling to 0 at the top, Dwork's valuation is
#   >= j(p-1)/p^2 at every power (= j/(p-1) for j < p); (D) gain A log q per output for c = Y1 - B, 0 for c = Y1;
#   interpolation rank #values over Q, #(values mod q) over F_q; (E) the integer's loss per unit count grows like log x,
#   the tensor's per-output loss stays O(sqrt(log m)) and loss/count falls like sqrt(log m)/m.
#   REFUTES: (A) E/(m x) not settling, or less than half of the rounding part at q > x/4; (B) a product-formula total above
#   the real size (contradicts their Theorem r:input on matrices: a stop), or a total at least the integer's count;
#   (C) a Dwork valuation below j(p-1)/p^2 (contradicts LocalData.dwork_integral: a stop); (D) a gain other than A log q
#   or 0; (E) a tensor per-output loss growing linearly in m, or an integer loss per unit count that does not grow.
#   NODES: (none)
#
# Run: sage compute/sage/tensor_watch/tensor_watch.sage > compute/receipts/2026-12-14_tensor_watch/log.txt 2>&1
# Deterministic: no randomness. Numbers marked "exact" are integers/rationals; logs are IEEE doubles summed by fsum.
# Hot loops use raw literals (1r, 1.0r) so Sage's preparser leaves them as Python ints/floats.

import math, time, subprocess
from operator import mul

T0 = time.time()
GAMMA = float(euler_gamma)
LOG3 = math.log(3r)
XS = [50r, 100r, 200r, 500r, 1000r, 2000r, 5000r, 10000r, 20000r]       # level_z/scratch/vandermonde.py's N list
EDGES = [0.0r, 1.0r/16r, 1.0r/8r, 1.0r/4r, 1.0r/2r, 1.0r, float('inf')]
BANDNAMES = ["q/x<=1/16", "(1/16,1/8]", "(1/8,1/4]", "(1/4,1/2]", "(1/2,1]", ">1"]

def out(s=""):
    print(s, flush=True)

def band_of(t):
    for i in range(len(EDGES) - 1r):
        if t <= EDGES[i + 1r]:
            return i
    return len(EDGES) - 2r

def prime_powers_upto(n):
    res = []
    for p in prime_range(2r, n + 1r, py_ints=True):
        lp = math.log(p); qq = p
        while qq <= n:
            res.append((qq, lp)); qq *= p
    return res

def legendre(n, p):
    s = 0r
    while n:
        n //= p; s += n
    return s

def logsumexp(v):
    mx = max(v)
    return mx + math.log(math.fsum(math.exp(a - mx) for a in v))

try:
    COMMIT = subprocess.check_output(["git", "rev-parse", "HEAD"], text=True).strip()
except Exception:
    COMMIT = "?"
out(f"tensor_watch  sage {version()}  commit {COMMIT}")
out()

# ---------------------------------------------------------------------------------------------------------------------
# A. LevelZ, one site: Tom's integer. Flat Vandermonde V_N = prod_{i<j<=N}(j-i), x = N, m = N/2; sin-weighted
#    Z_k = prod_{a<b}(b-a)^{k_a k_b}, k_a = round(1000 sin(pi(a-1/2)/N)), m = sum k^2/2, x = (sum k)^2/sum k^2.
#    D_q = sum over pairs at distance divisible by q of the weights; v_p(Z) = sum_e D_{p^e};
#    E = log Z - m (x log x - (1+gamma) x) = m Gz(x) + sum_q Lambda(q) (D_q - m (x/q - 1)^+)   (the rounding part).
# ---------------------------------------------------------------------------------------------------------------------
out("A. LevelZ (Tom's one integer): count = sum_p v_p(Z) log p, size log Z, excess E, and where E's rounding part sits")

def excess_split(x, m, Dq_of, PP):
    count, Sz, rnd = [], [], [[] for _ in BANDNAMES]
    for qq, lp in PP:
        Dq = Dq_of(qq)
        count.append(lp * Dq)
        if qq <= x:
            Sz.append(lp * (x / qq - 1.0r))
        ideal = m * (x / qq - 1.0r) if qq <= x else 0.0r
        rnd[band_of(qq / x)].append(lp * (Dq - ideal))
    main = x * math.log(x) - (1.0r + GAMMA) * x
    return math.fsum(count), math.fsum(Sz) - main, [math.fsum(r) for r in rnd], main

A_rows = {}
def levelz_flat(N):
    x = float(N); m = N / 2.0r
    PP = prime_powers_upto(N)
    logZ = math.fsum((N - d) * math.log(d) for d in range(2r, N))
    def Dq_of(qq):
        J = (N - 1r) // qq
        return J * N - qq * J * (J + 1r) // 2r
    count, Gz, rnd, main = excess_split(x, m, Dq_of, PP)
    E = logZ - m * main
    return dict(kind="flat", N=N, x=x, m=m, count=count, logZ=logZ, E=E, Gz=Gz, rnd=rnd, main=main)

def levelz_sin(N, K0=1000r):
    k = [max(0r, int(math.floor(K0 * math.sin(math.pi * (a - 0.5r) / N) + 0.5r))) for a in range(1r, N + 1r)]
    K = sum(k); S2 = sum(v * v for v in k)
    m = S2 / 2.0r; x = K * K / float(S2)
    R = [0r] * N
    for d in range(1r, N):
        R[d] = sum(map(mul, k[:N - d], k[d:]))
    logZ = math.fsum(R[d] * math.log(d) for d in range(2r, N) if R[d])
    PP = prime_powers_upto(N - 1r)
    count, Gz, rnd, main = excess_split(x, m, lambda qq: sum(R[qq::qq]), PP)
    E = logZ - m * main
    return dict(kind="sin", N=N, x=x, m=m, count=count, logZ=logZ, E=E, Gz=Gz, rnd=rnd, main=main)

def print_A(rows):
    out(f"{'kind':>5} {'N':>6} {'x':>9} {'m':>12} {'sum v_p log p':>15} {'log Z':>15} {'E/m':>10} {'E/(m x)':>9} "
        f"{'Gz(x)':>7} {'(E/m)/sqrt x':>12} | rounding part of E by modulus q/x, share:")
    out(" " * 112 + "  ".join(f"{b:>10}" for b in BANDNAMES))
    for r in rows:
        tot = sum(r["rnd"])
        shares = "  ".join(f"{v / tot:>10.4f}" for v in r["rnd"])
        out(f"{r['kind']:>5} {r['N']:>6} {r['x']:>9.1f} {r['m']:>12.1f} {r['count']:>15.6e} {r['logZ']:>15.6e} "
            f"{r['E'] / r['m']:>10.3f} {r['E'] / (r['m'] * r['x']):>9.5f} {r['Gz']:>7.3f} "
            f"{r['E'] / r['m'] / math.sqrt(r['x']):>12.3f} | {shares}")
        assert abs(r["count"] - r["logZ"]) <= 1e-9 * r["logZ"], "count != log Z"
        assert abs(r["E"] - (r["m"] * r["Gz"] + tot)) <= 1e-7 * abs(r["E"]) + 1e-6, "E != m Gz + rounding"

flat_rows = [levelz_flat(N) for N in XS]
for r in flat_rows:
    A_rows[r["N"]] = r
sin_rows = [levelz_sin(N) for N in [500r, 1000r, 2000r, 4000r]]
print_A(flat_rows + sin_rows)
out("checks: sum_p v_p(Z) log p = log Z and E = m Gz(x) + rounding part, to 1e-7 relative, at every row")
out(f"[{time.time() - T0:.1f}s]")
out()

# ---------------------------------------------------------------------------------------------------------------------
# B. The same Vandermonde as their placed tensor: U_N = (y^j), y, j = 0..N-1, legs at O and D = (1,0) (distance 1).
#    Every price allowed by their rules takes: H(U) = log rank U = log N (paper l. 2184-2187);
#    P_p(U) = log sum_k |s_k|_p, s_k the Smith invariants (= k!, checked below), so B_p(U) is that value;
#    real-place size log ||U||_2. Product formula (their Theorem r:input, lambda = 1, K = Q):
#    sum_p (H - B_p) <= log ||U||_2.   The integer's own product formula: sum_p v_p(det U) log p = log|det U| = log V_N.
# ---------------------------------------------------------------------------------------------------------------------
out("B. The same Vandermonde as their two-leg tensor U_N = (y^j): each prime's price, real-place size, product formula")
ok = True
for n in range(2r, 26r):
    U = matrix(ZZ, n, n, lambda y, j: ZZ(y) ^ j)
    if U.elementary_divisors() != [factorial(k) for k in range(n)]:
        ok = False
out(f"check: elementary divisors of U_N over Z are 0!, 1!, ..., (N-1)! for N = 2..25: {ok}")
for p in [2r, 3r, 5r, 7r, 10007r]:
    U = matrix(ZZ, [[1, 1], [1, 1 + p]])
    out(f"  paper's U = [[1,1],[1,1+p]] at p = {p}: Smith {U.elementary_divisors()}, gcd of entries {gcd(U.list())}, "
        f"H - P_p = log 2 - log(1 + 1/p) = {math.log(2r) - math.log(1r + 1.0r / p):.6f}, "
        f"real size log||U||_2 = {0.5r * math.log(3r + (1r + p) ** 2r):.4f}")

def vandermonde_tensor(N):
    H = math.log(N)
    drop = {}
    for p in prime_range(2r, N, py_ints=True):
        terms = []
        j = 0r
        while j * p < N:
            lo = j * p; hi = min(lo + p, N)
            terms.append((hi - lo) * float(p) ** (-legendre(lo, p)))
            j += 1r
        drop[p] = H - math.log(math.fsum(terms))
    total = math.fsum(drop.values())
    logs = [0.0r, math.log(N)] + [2r * N * math.log(y) + math.log1p(-math.exp(-2r * N * math.log(y)))
                                  - math.log(float(y) * y - 1r) for y in range(2r, N)]
    arch = 0.5r * logsumexp(logs)
    return H, drop, total, arch

# cross-check the block formula for B_p against Sage's Smith form at small N
okB = True
for n in [10r, 17r, 24r]:
    U = matrix(ZZ, n, n, lambda y, j: ZZ(y) ^ j)
    ed = U.elementary_divisors()
    H, drop, total, arch = vandermonde_tensor(n)
    for p in prime_range(2r, n, py_ints=True):
        Bp = math.log(math.fsum(float(p) ** (-ZZ(s).valuation(p)) for s in ed))
        if abs((H - Bp) - drop[p]) > 1e-12:
            okB = False
    arch_exact = 0.5r * math.log(float(sum(c ^ 2 for c in U.list())))
    if abs(arch_exact - arch) > 1e-9:
        okB = False
out(f"check: block formula for B_p and the real size agree with Sage's Smith form and exact norm at N = 10, 17, 24: {okB}")

out(f"{'N':>6} {'H=log N':>8} {'PF total sum(H-B_p)':>20} {'real size':>12} {'PF slack':>12} {'integer count':>15} "
    f"{'total/count':>11} | per-prime drop: tensor H-B_p (integer v_p log p) at p = 2, ~sqrt N, ~N/2, largest p < N")
B_rows = {}
for N in XS:
    H, drop, total, arch = vandermonde_tensor(N)
    r = A_rows[N]
    PS = sorted(drop)
    picks = [2r, next_prime(int(math.sqrt(N))), previous_prime(N // 2r), PS[-1r]]
    def vint(p):
        s = 0r; qq = p
        while qq < N:
            J = (N - 1r) // qq; s += J * N - qq * J * (J + 1r) // 2r; qq *= p
        return s * math.log(p)
    det = "  ".join(f"p={p}:{drop[p]:.3f}({vint(p):.3e})" for p in picks)
    out(f"{N:>6} {H:>8.4f} {total:>20.4f} {arch:>12.2f} {arch - total:>12.2f} {r['logZ']:>15.6e} "
        f"{total / r['logZ']:>11.2e} | {det}")
    B_rows[N] = (total, arch)
    assert total <= arch, "product formula violated"
    assert all(dp >= -1e-12 and dp <= H + 1e-12 for dp in drop.values())
out("checks: every drop H - B_p in [0, H]; PF total <= real size at every N")
out(f"[{time.time() - T0:.1f}s]")
out()

# ---------------------------------------------------------------------------------------------------------------------
# C. One prime at a time, in the band p in (x, 3x] (their band at E = (1, q], q = 3, s = 1; tag test at p >= X/m^{5 xi}).
#    Integer: Vandermonde on 0..M, M = 3x (so it sees the whole band), degree d = M(M+1)/2; at band primes p^2 > M, so
#    v_p = sum_j floor(j/p) = sum_k (M - kp + 1)^+ exactly (the paper's column bound, l. 551-566). Per unit degree: mu_p.
#    Tag: d_p = (p-1)/p^2 per power (Dwork). Ideal: 1/p.
# ---------------------------------------------------------------------------------------------------------------------
out("C. Band primes p in (x, 3x]: integer column multiplicity per unit degree vs the tag's d_p = (p-1)/p^2, times log p")

def band_sums(X, M):
    """S = sum d_p log p, I_int = sum mu_p log p, I_ideal = sum log p / p over primes X < p <= 3X; chunked."""
    d = M * (M + 1r) // 2r
    S, Ii, Id, cnt = [], [], [], 0r
    lo = X + 1r
    hi_all = 3r * X + 1r
    CH = 10000000r
    while lo < hi_all:
        hi = min(lo + CH, hi_all)
        for p in prime_range(lo, hi, py_ints=True):
            lp = math.log(p)
            col = (M - p + 1r) + max(0r, M - 2r * p + 1r) + max(0r, M - 3r * p + 1r)
            S.append((p - 1.0r) / (float(p) * p) * lp)
            Ii.append(col * lp / d)
            Id.append(lp / p)
            cnt += 1r
        lo = hi
    return math.fsum(S), math.fsum(Ii), math.fsum(Id), cnt

out(f"{'x':>6} {'#band primes':>12} {'ideal sum logp/p':>16} {'tag S=sum d_p logp':>18} {'integer sum mu_p logp':>21} "
    f"{'log 3':>7} {'int loss':>9} {'tag loss':>9} | p*mu_p at p ~ x, 2x, 3x (1 = ideal)")
C_rows = {}
for x in XS:
    M = 3r * x
    assert next_prime(x) ** 2r > M
    S, Ii, Id, cnt = band_sums(x, M)
    d = M * (M + 1r) // 2r
    pts = [next_prime(x), next_prime(2r * x), previous_prime(3r * x + 1r)]
    pm = "  ".join(f"{p}:{float(((M - p + 1r) + max(0r, M - 2r * p + 1r)) * p) / float(d):.3f}" for p in pts)
    out(f"{x:>6} {cnt:>12} {Id:>16.6f} {S:>18.6f} {Ii:>21.6f} {LOG3:>7.4f} {Id - Ii:>9.5f} {Id - S:>9.5f} | {pm}")
    C_rows[x] = (S, Ii, Id)

out()
out("C'. Dwork's splitting function exp(pi(X - X^p)), pi^(p-1) = -p: coefficient lambda_k = pi^k c_k,")
out("    c_k = sum_b p^(-b) / ((k - pb)! b!), v(lambda_k) = k/(p-1) + v_p(c_k)  (exact rationals)")
okD = True
for p in [2r, 3r, 5r, 7r, 11r, 13r]:
    dp = QQ(p - 1r) / p ^ 2
    worst = None; rows = []
    for k in range(0r, 6r * p + 1r):
        c = sum(QQ(1) / (p ^ b * factorial(k - p * b) * factorial(b)) for b in range(k // p + 1r))
        v = QQ(k) / (p - 1r) + c.valuation(p)
        gap = v - k * dp
        if gap < 0:
            okD = False
        if worst is None or gap < worst[0]:
            worst = (gap, k)
        if k in [1r, p - 1r, p, p + 1r, 2r * p, 3r * p, 6r * p] and k > 0:
            rows.append(f"k={k}: v={float(v):.3f} k*d_p={float(k * dp):.3f} floor(k/p)={k // p}")
    out(f"  p={p:>2}: min_k (v(lambda_k) - k d_p) = {float(worst[0]):.4f} at k={worst[1]} (k <= 6p) | " + "; ".join(rows))
# independent check in the number field Q(pi), pi^(p-1) = -p (Eisenstein, (pi) the prime above p, e = p - 1)
okNF = True
for p in [3r, 5r]:
    Kf = NumberField(polygen(QQ) ^ (p - 1r) + p, 'pi'); pi = Kf.gen(); P = Kf.ideal(pi)
    for k in range(1r, 4r * p + 1r):
        lam_k = sum(pi ^ (k - (p - 1r) * b) * (-1) ^ b / (factorial(k - p * b) * factorial(b)) for b in range(k // p + 1r))
        c = sum(QQ(1) / (p ^ b * factorial(k - p * b) * factorial(b)) for b in range(k // p + 1r))
        if QQ(lam_k.valuation(P)) / (p - 1r) != QQ(k) / (p - 1r) + c.valuation(p):
            okNF = False
out(f"check: v(lambda_k) >= k(p-1)/p^2 for p <= 13, k <= 6p: {okD}; the c_k formula agrees with the valuation computed in "
    f"Q(pi) for p = 3, 5, k <= 4p: {okNF}")
for x in [50r, 500r, 5000r]:
    p = next_prime(x)
    dp = QQ(p - 1r) / p ^ 2
    rows = []
    for k in [p - 1r, p, p + 1r, 2r * p - 1r, 2r * p]:
        c = sum(QQ(1) / (p ^ b * factorial(k - p * b) * factorial(b)) for b in range(k // p + 1r))
        v = QQ(k) / (p - 1r) + c.valuation(p)
        rows.append(f"k={k}: v-k d_p={float(v - k * dp):+.4f} floor(k/p)={k // p} k/p={float(k / p):.4f}")
        if v < k * dp:
            okD = False
    out(f"  band prime p={p} (x={x}): " + "; ".join(rows))
out(f"[{time.time() - T0:.1f}s]")
out()

# ---------------------------------------------------------------------------------------------------------------------
# D. The gain (their nonvanishing analogue), exact. Labels e = (u, Y1, B), u < q^m, Y1, B < q^A; output y = u + q^m Y1.
#    Two legs one unit apart: the label matrix sum_e e_e (x) e_{f(e)} has rank #distinct f(e) over every field, so
#    H = J = log #f(E) (paper l. 744-789). Auxiliary residue c = Y1 (gives v away) or c = (Y1 - B) digitwise mod q, or
#    c = (Y1 - B^m) digitwise (Frobenius at q, m a power of q).
# ---------------------------------------------------------------------------------------------------------------------
out("D. Digit gain: log rank(u,c,y) - log rank(u,c), against A log q")

def digs(n, q, A):
    return tuple((n // q ^ i) % q for i in range(A))

out(f"{'q':>2} {'m':>2} {'A':>2} {'#E':>6} | {'c':>10} {'rank u':>7} {'rank(u,c)':>9} {'rank(u,c,y)':>11} {'gain':>8} {'A log q':>8}")
okG = True
for (q, m) in [(2r, 1r), (2r, 2r), (3r, 1r), (3r, 3r)]:
    for A in [1r, 2r, 3r]:
        if q ^ (m + 2r * A) > 3r ^ 9r:
            continue
        E = [(u, Y1, B) for u in range(q ^ m) for Y1 in range(q ^ A) for B in range(q ^ A)]
        for name, cf in [("Y1", lambda u, Y1, B: digs(Y1, q, A)),
                         ("Y1-B", lambda u, Y1, B: tuple((a - b) % q for a, b in zip(digs(Y1, q, A), digs(B, q, A)))),
                         ("Y1-B^m", lambda u, Y1, B: tuple((a - pow(b, m, q)) % q for a, b in zip(digs(Y1, q, A), digs(B, q, A))))]:
            ru = len(set(u for (u, Y1, B) in E))
            ruc = len(set((u, cf(u, Y1, B)) for (u, Y1, B) in E))
            rucy = len(set((u, cf(u, Y1, B), u + q ^ m * Y1) for (u, Y1, B) in E))
            gain = math.log(rucy) - math.log(ruc)
            want = 0.0r if name == "Y1" else A * math.log(q)
            if abs(gain - want) > 1e-12:
                okG = False
            out(f"{q:>2} {m:>2} {A:>2} {len(E):>6} | {name:>10} {ru:>7} {ruc:>9} {rucy:>11} {gain:>8.4f} {A * math.log(q):>8.4f}")
out(f"check: gain = A log q for c = Y1 - B and c = Y1 - B^m, 0 for c = Y1: {okG}")

out("interpolation matrix of the exact outputs, rows (1, y, ..., y^(K-1)) for y in [0, q^(m+A)) (paper l. 730-742):")
out(f"{'q':>2} {'m':>2} {'A':>2} {'K':>4} {'rank over Q':>11} {'rank, y mod q^m':>15} {'rank over F_q':>13} {'log gain over Q':>15}")
for (q, m, A) in [(2r, 1r, 1r), (2r, 2r, 2r), (2r, 2r, 3r), (3r, 1r, 1r), (3r, 1r, 2r), (3r, 1r, 3r)]:
    K = q ^ (m + A)
    ys = list(range(K))
    MQ = matrix(QQ, K, K, lambda i, j: QQ(ys[i]) ^ j)
    MR = matrix(QQ, K, K, lambda i, j: QQ(ys[i] % q ^ m) ^ j)
    MF = matrix(GF(q), K, K, lambda i, j: GF(q)(ys[i]) ^ j)
    out(f"{q:>2} {m:>2} {A:>2} {K:>4} {MQ.rank():>11} {MR.rank():>15} {MF.rank():>13} "
        f"{math.log(MQ.rank()) - math.log(MR.rank()):>15.4f}  (A log q = {A * math.log(q):.4f})")

def half_perimeter(pts):
    pts = sorted(set(pts))
    if len(pts) == 1:
        return 0.0r
    def cross(o, a, b):
        return (a[0] - o[0]) * (b[1] - o[1]) - (a[1] - o[1]) * (b[0] - o[0])
    lower, upper = [], []
    for pt in pts:
        while len(lower) >= 2 and cross(lower[-2], lower[-1], pt) <= 0:
            lower.pop()
        lower.append(pt)
    for pt in reversed(pts):
        while len(upper) >= 2 and cross(upper[-2], upper[-1], pt) <= 0:
            upper.pop()
        upper.append(pt)
    hull = lower[:-1] + upper[:-1]
    per = sum(math.dist(hull[i], hull[(i + 1) % len(hull)]) for i in range(len(hull)))
    return per / 2r
O, Dp, Dfin, Tri = (0.0r, 0.0r), (1.0r, 0.0r), (0.01r, 0.0r), (0.5r, math.sqrt(3r) / 2r)
out("shared label, every price: W(S) log q with W = half perimeter (paper l. 898-903, 1228-1235):")
out(f"  output at O and D, final copy at D/100: W = {half_perimeter([O, Dp, Dfin]):.4f} (was {half_perimeter([O, Dp]):.4f}), "
    f"so J(T+) - H(T) = 0, e(T) = 0;  copy at the third vertex of the unit triangle: W = {half_perimeter([O, Dp, Tri]):.4f}")
Delta = 0.5r * (3r / math.sqrt(10r) - 2r / math.sqrt(5r))
out(f"their construction's constant (Theorem r:construction): e(T) >= (Delta log q / 100) A - o(A), Delta = {Delta:.6f}, "
    f"Delta log q / 100 = {Delta * math.log(3r) / 100r:.3e} at q = 3, {Delta * math.log(10 ^ 6) / 100r:.3e} at q = 10^6")
out(f"[{time.time() - T0:.1f}s]")
out()

# ---------------------------------------------------------------------------------------------------------------------
# E. The ledger of their Theorem r:bound's two sides at real primes, q = 3, E = (1, 3], s = 1:
#    per output, count m*S(X) (m tags at every band prime, weight d_p log p: their theorem, not computed here) against the
#    height (m + A) log 3 (outputs y < 3^(m+A)); m = the largest power of 3 with m^2 <= X; A = floor(sqrt(log m)).
#    Integer in the same band, per unit degree: count sum mu_p log p against height log M, M = 3X (points 0..M).
#    Tom's door at x (all primes <= x, Riesz weight): (E/m) against the count per copy x log x - (1+gamma) x.
# ---------------------------------------------------------------------------------------------------------------------
out("E. Loss against count, three ways, at each x: Tom's door (all p <= x), the integer in the band, their tensor in the band")
out(f"{'X':>10} {'m':>6} {'A':>2} {'m S':>12} {'(m+A)log3':>12} {'m(S-log3)':>10} {'sqrtX(S-log3)':>13} "
    f"{'tensor loss':>11} {'loss/count':>10} | {'int count':>9} {'log 3X':>7} {'int loss/count':>14} "
    f"{'(m+A)log3-int':>13} | {'Tom (E/m)/main':>14}")
E_rows = []
for X in XS + [10 ^ 5, 10 ^ 6, 10 ^ 7, 10 ^ 8]:
    X = int(X)
    m = 1r
    while (3r * m) ** 2r <= X:
        m *= 3r
    A = int(math.floor(math.sqrt(math.log(m)))) if m > 1 else 0r
    if X in C_rows:
        S, Ii, Id = C_rows[X]
    else:
        S, Ii, Id, cnt = band_sums(X, 3r * X)
    cT = m * S; hT = (m + A) * LOG3; lossT = hT - cT
    hI = math.log(3r * X); lossI = hI - Ii
    tom = ""
    if X in A_rows:
        r = A_rows[X]; tom = f"{(r['E'] / r['m']) / r['main']:>14.5f}"
    out(f"{X:>10} {m:>6} {A:>2} {cT:>12.5f} {hT:>12.5f} {m * (S - LOG3):>10.5f} {math.sqrt(X) * (S - LOG3):>13.4f} "
        f"{lossT:>11.5f} {lossT / cT:>10.2e} | {Ii:>9.5f} {hI:>7.3f} {lossI / Ii:>14.3f} {hT - Ii:>13.3f} | {tom}")
    E_rows.append((X, m, A, S, Ii, lossT / cT, lossI / Ii))
out(f"[{time.time() - T0:.1f}s]")
out()
out(f"total wall time {time.time() - T0:.1f}s")
