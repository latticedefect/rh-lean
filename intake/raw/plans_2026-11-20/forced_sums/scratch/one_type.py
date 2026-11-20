# Quick test (scratch, no receipt): one CM type's class sum against the forced-sum identity.
# Definitions match ForcedSums.lean: classSum with a = x, b = 1; Counts: sigma notin Phi and sigma != -1;
# dualType = {1} u {-g : g in Phi, g != 1}. Pure Python (/usr/bin/python3) + PARI/gp for L'/L(1, chi).
import math, random, subprocess, sys, time, os

HERE = os.path.dirname(os.path.abspath(__file__))
GAMMA = 0.57721566490153286
NMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 10**7
T0 = time.time()

def log(*a):
    print(*a, flush=True)

# ---------- sieve and prime powers ----------
def sieve(n):
    b = bytearray([1]) * (n + 1); b[0] = b[1] = 0
    for i in range(2, int(n ** 0.5) + 1):
        if b[i]:
            b[i * i::i] = bytearray(len(range(i * i, n + 1, i)))
    return b

S = sieve(NMAX)
primes = [i for i in range(2, NMAX + 1) if S[i]]
pp = []  # (n, log p, p, k)
for p in primes:
    lp = math.log(p); q = p; k = 1
    while q <= NMAX:
        pp.append((q, lp, p, k)); q *= p; k += 1
pp.sort()
log(f"# NMAX={NMAX} primes={len(primes)} prime powers={len(pp)} sieve {time.time()-T0:.1f}s")

def is_prime(n):
    if n <= NMAX: return bool(S[n])
    if n < 2: return False
    i = 2
    while i * i <= n:
        if n % i == 0: return False
        i += 1
    return True

def next_prime(n):
    m = int(n) + 1
    while not is_prime(m): m += 1
    return m

def Sz_total(x):
    return sum(lp * (x / n - 1) for n, lp, _, _ in pp if n <= x)

def gp_run(script):
    r = subprocess.run(["gp", "-q", "-f"], input=script, capture_output=True, text=True, timeout=600)
    if r.returncode != 0: raise RuntimeError(r.stderr)
    return r.stdout

def parse_c(s):
    s = s.strip().replace(" ", "").replace("E", "e")
    if "I" not in s: return complex(float(s), 0)
    s = s.replace("*I", "j").replace("I", "1j")
    return complex(s)

# ---------- CM types mod l ----------
def dual(l, Phi):
    return {1} | {(-g) % l for g in Phi if g != 1}

def counts(l, Phi, s):
    return s not in Phi and s != l - 1

def dvec(l, Phi):
    D = dual(l, Phi)
    return [0] + [int(counts(l, Phi, s)) - int(counts(l, D, s)) for s in range(1, l)]

def is_cm(l, Phi):
    return all((g in Phi) != (((-g) % l) in Phi) for g in range(1, l))

def half_type(l):
    return set(range(1, (l - 1) // 2 + 1))

def qr_type(l):
    return {(a * a) % l for a in range(1, l)}

def random_type(l, rng):
    Phi = {1}
    for g in range(2, (l - 1) // 2 + 1):
        Phi.add(g if rng.random() < 0.5 else l - g)
    return Phi

def bound_R(x, l):
    return 3 * x / l * math.log(x) * (1 + math.log(x)) + x * math.log(l) / (l - 1)

# ---------- T1: fixed l ----------
def grid(lo, hi, per_dec):
    out = []; e = math.log10(lo)
    while e <= math.log10(hi) + 1e-9:
        out.append(int(round(10 ** e))); e += 1 / per_dec
    return out

def kappa_L(l, d):
    # kappa = -sum_{psi odd} dhat(psi) L'/L(1, psi), characters via PARI znstar(l,1) generator
    script = f"G=znstar({l},1); print(lift(G.gen[1])); for(j=1,{l-2},if(j%2==1, L=lfuncreate([G,[j]]); print(j,\" \",lfun(L,1,1)/lfun(L,1))));"
    out = gp_run("default(realprecision,30);\n" + script).strip().splitlines()
    gen = int(out[0]); vals = {}
    for line in out[1:]:
        j, v = line.split(" ", 1); vals[int(j)] = parse_c(v)
    # discrete log
    dl = {}; a = 1
    for e in range(l - 1):
        dl[a] = e; a = a * gen % l
    tot = 0j
    for j, LL in vals.items():
        dh = sum(d[g] * complex(math.cos(2 * math.pi * j * dl[g] / (l - 1)), -math.sin(2 * math.pi * j * dl[g] / (l - 1)))
                 for g in range(1, l)) / (l - 1)
        tot += dh * LL
    return -tot

def T1(ls, xs):
    log("\n## T1 fixed l")
    rng = random.Random(20261120)
    for l in ls:
        types = [("half", half_type(l))]
        if l % 4 == 3: types.append(("QR", qr_type(l)))
        seen = [frozenset(P) for _, P in types]; tries = 0
        while len(types) < (5 if l % 4 == 3 else 4) and tries < 1000:
            P = random_type(l, rng); tries += 1
            if frozenset(P) not in seen: seen.append(frozenset(P)); types.append((f"rand{len(types)-1}", P))
        for nm, Phi in types: assert is_cm(l, Phi) and 1 in Phi, (l, nm)
        # one pass: per-class cumulative U = sum Lambda/n, V = sum Lambda at grid points
        U = [0.0] * l; V = [0.0] * l; snaps = {}; gi = 0
        for n, lp, _, _ in pp:
            while gi < len(xs) and n > xs[gi]:
                snaps[xs[gi]] = (U[:], V[:]); gi += 1
            if gi >= len(xs): break
            g = n % l; U[g] += lp / n; V[g] += lp
        while gi < len(xs): snaps[xs[gi]] = (U[:], V[:]); gi += 1
        for nm, Phi in types:
            D_ = dual(l, Phi); d = dvec(l, Phi)
            kL = kappa_L(l, d)
            log(f"\n### l={l} type={nm} Phi={sorted(Phi) if l < 20 else str(sorted(Phi)[:8])+'...'}")
            log(f"kappa_L (from L'/L) = {kL.real:.10f} (imag {kL.imag:.1e})")
            log("x | W(Phi) | W(Phi*) | R | R bound | (a) resid | D/x | kappa_partial(N=x) | E/sqrtx (kappa_L)")
            Es = []
            for x in xs:
                Us, Vs = snaps[x]
                Sz = sum(x * Us[g] - Vs[g] for g in range(l))
                A = [x * Us[g] - Vs[g] for g in range(l)]
                W = sum(A[g] for g in range(1, l) if counts(l, Phi, g))
                Ws = sum(A[g] for g in range(1, l) if counts(l, D_, g))
                R = Sz - W - Ws
                Dx = sum(A[g] * d[g] for g in range(1, l))
                ares = W - (0.5 * (Sz - R) + 0.5 * Dx)
                kp = sum(Us[g] * d[g] for g in range(1, l))
                E = Dx - kL.real * x; Es.append((x, E / math.sqrt(x)))
                log(f"{x} | {W:.6g} | {Ws:.6g} | {R:.6g} | {bound_R(x,l):.6g} | {ares:.1e} | {Dx/x:.6f} | {kp:.6f} | {E/math.sqrt(x):.4f}")
            big = [e for x, e in Es if x >= 10**4]
            log(f"E/sqrtx over x>=1e4: min {min(big):.4f} max {max(big):.4f}; kappa_partial(N={xs[-1]}) - kappa_L = {kp - kL.real:.3e}")

# ---------- T2: fixed triquadratic host ----------
def jacobi(a, n):
    assert n > 0 and n % 2 == 1
    a %= n; r = 1
    while a:
        while a % 2 == 0:
            a //= 2
            if n % 8 in (3, 5): r = -r
        a, n = n, a
        if a % 4 == 3 and n % 4 == 3: r = -r
        a %= n
    return r if n == 1 else 0

def kronecker(a, n):
    # Kronecker symbol (a/n), n >= 1
    if n == 0: return 1 if abs(a) == 1 else 0
    r = 1
    while n % 2 == 0:
        n //= 2
        if a % 2 == 0: return 0
        if a % 8 in (3, 5): r = -r
    if n == 1: return r
    return r * jacobi(a, n)

def host_primes(q):
    return all(is_prime(x) and x % 4 == 3 for x in q) and len(set(q)) == 3 and \
        jacobi(q[0], q[1]) == 1 and jacobi(q[1], q[2]) == 1 and jacobi(q[2], q[0]) == 1

ODD_S = [(0,), (1,), (2,), (0, 1, 2)]

def T2(xs, qfix=None):
    log(f"\n## T2 fixed host {qfix or 'smallest'}")
    cand = [p for p in range(3, 200) if is_prime(p) and p % 4 == 3]
    best = None
    for a in cand:
        for b in cand:
            for c in cand:
                q = (a, b, c)
                if host_primes(q):
                    key = (max(q), sum(q), q)
                    if best is None or key < best: best = key
    q = best[2] if qfix is None else qfix
    log(f"smallest HostPrimes triple (min max, then min sum, ordered): q = {q}; check Hyp3 + (q0|q1)=(q1|q2)=(q2|q0)=1")
    log(f"jacobi: (q0|q1)={jacobi(q[0],q[1])} (q1|q2)={jacobi(q[1],q[2])} (q2|q0)={jacobi(q[2],q[0])}; NonVac triple (7,31,11) host? {host_primes((7,31,11))}")
    # Gal3 CM types with 1 in Phi (c = cc = (-1,-1,-1))
    import itertools
    G3 = list(itertools.product([1, -1], repeat=3))
    one = (1, 1, 1); cc = (-1, -1, -1)
    mul = lambda u, v: tuple(a * b for a, b in zip(u, v))
    cms = []
    for bits in itertools.product([0, 1], repeat=8):
        Phi = {g for g, bt in zip(G3, bits) if bt}
        if all((g in Phi) != (mul(cc, g) in Phi) for g in G3) and one in Phi: cms.append(Phi)
    log(f"CM types on Gal3 with 1 in Phi: {len(cms)}")
    def wPhi(Phi, s):
        Ds = {one} | {mul(cc, g) for g in Phi if g != one}
        return int(s not in Phi) + int(s not in Ds)
    def chiS(S, s):
        r = 1
        for i in S: r *= s[i]
        return r
    for Phi in cms:
        for s in G3: assert wPhi(Phi, s) == 1 - 0.25 * sum(chiS(S, s) for S in ODD_S)
    log("weight [s notin Phi]+[s notin Phi*] = 1 - 1/4 sum_{S odd} chi_S(s): checked on all 8 types x 8 classes")
    Phi0 = cms[3]
    Dm = [math.prod(-q[i] for i in S) for S in ODD_S]
    # L'/L(1, chi_S) via PARI (Kronecker character of discriminant D)
    sc = "default(realprecision,30);\n" + "".join(f"L=lfuncreate({D}); print(lfun(L,1,1)/lfun(L,1));\n" for D in Dm)
    LL = [parse_c(v).real for v in gp_run(sc).strip().splitlines()]
    for D, v in zip(Dm, LL): log(f"L'/L(1, (D/.)) D={D}: {v:.10f}")
    pred = -(1 + GAMMA) + 0.25 * sum(LL)
    # ramified correction for the coprime pair sum (n = q_i^k excluded)
    cram = 0.0
    for i in range(3):
        Sn = [S for S in ODD_S if i not in S]
        k = 1
        while q[i] ** k < 10**30:
            w = 1 - 0.25 * sum(kronecker(math.prod(-q[j] for j in S), q[i] ** k) for S in Sn)
            cram -= math.log(q[i]) * w / q[i] ** k; k += 1
    log(f"predicted linear coeff of Sz - 1/4 sum S_chiS: -(1+gamma) + 1/4 sum L'/L = {pred:.10f}")
    log(f"ramified correction for the coprime pair sum: {cram:.10f}; predicted coprime coeff = {pred+cram:.10f}")
    # one pass
    P1 = P2 = 0.0  # pair sum by Frobenius (weight from Phi0 membership) and by Kronecker weight, coprime n; as (U,V) parts
    acc = {"PF": [0.0, 0.0], "PK": [0.0, 0.0], "SZ": [0.0, 0.0], "SC": [[0.0, 0.0] for _ in ODD_S]}
    maxdiff = 0.0; gi = 0; rows = []
    def emit(x):
        val = lambda uv: x * uv[0] - uv[1]
        PF = val(acc["PF"]); PK = val(acc["PK"]); Sz = val(acc["SZ"]); Sc = [val(u) for u in acc["SC"]]
        alt = Sz - 0.25 * sum(Sc)
        rows.append((x, PF, PK, alt, Sz, Sc))
    for n, lp, p, k in pp:
        while gi < len(xs) and n > xs[gi]:
            emit(xs[gi]); gi += 1
        if gi >= len(xs): break
        acc["SZ"][0] += lp / n; acc["SZ"][1] += lp
        ks = [kronecker(D, n) for D in Dm]
        for j in range(4):
            acc["SC"][j][0] += lp * ks[j] / n; acc["SC"][j][1] += lp * ks[j]
        if p in q: continue
        frob = tuple(jacobi(p, qi) ** k for qi in q)  # galSign of Frob_p^k: chiQ (q i) p = jacobiSym p q_i
        wf = wPhi(Phi0, frob)
        wk = 1 - 0.25 * sum(ks)
        maxdiff = max(maxdiff, abs(wf - wk))
        acc["PF"][0] += lp * wf / n; acc["PF"][1] += lp * wf
        acc["PK"][0] += lp * wk / n; acc["PK"][1] += lp * wk
    while gi < len(xs): emit(xs[gi]); gi += 1
    log(f"max |w_Frob - w_Kronecker| over coprime prime powers <= {xs[-1]}: {maxdiff}")
    log("x | pair(Frob) | pair(Kron) | Sz - 1/4 sum S_chi | (pair-xlogx)/x | (alt-xlogx)/x | resid_pair/sqrtx | resid_alt/sqrtx | [S_chi+x L'/L]/sqrtx (4)")
    fitx = []; fity = []; fita = []
    for x, PF, PK, alt, Sz, Sc in rows:
        xl = x * math.log(x)
        rp = (PF - xl - (pred + cram) * x) / math.sqrt(x)
        ra = (alt - xl - pred * x) / math.sqrt(x)
        osc = " ".join(f"{(s + x*L)/math.sqrt(x):.3f}" for s, L in zip(Sc, LL))
        log(f"{x} | {PF:.8g} | {PK:.8g} | {alt:.8g} | {(PF-xl)/x:.6f} | {(alt-xl)/x:.6f} | {rp:.4f} | {ra:.4f} | {osc}")
        if x >= 10**4: fitx.append(x); fity.append(PF - xl); fita.append(alt - xl)
    def lsq(X, Y):  # Y = c X + b
        n = len(X); mx = sum(X)/n; my = sum(Y)/n
        c = sum((a-mx)*(b-my) for a, b in zip(X, Y)) / sum((a-mx)**2 for a in X)
        return c, my - c * mx
    c1, b1 = lsq(fitx, fity); c2, b2 = lsq(fitx, fita)
    log(f"LSQ fit x>=1e4 of pair - x log x = c x + b: c = {c1:.8f} (pred {pred+cram:.8f}, diff {c1-pred-cram:.2e}), b = {b1:.4g}")
    log(f"LSQ fit x>=1e4 of (Sz - 1/4 sum S_chi) - x log x: c = {c2:.8f} (pred {pred:.8f}, diff {c2-pred:.2e}), b = {b2:.4g}")

# ---------- T3: growing l ----------
def kk(vals):
    import heapq
    h = [-abs(v) for v in vals if v != 0]; heapq.heapify(h)
    while len(h) > 1:
        a = -heapq.heappop(h); b = -heapq.heappop(h); heapq.heappush(h, -(a - b))
    return -h[0] if h else 0.0

def greedy(vals):
    s = 0.0
    for v in sorted(vals, key=lambda t: -abs(t)):
        s = s - v if (s > 0) == (v > 0) else s + v
    return abs(s)

def T3(xs):
    log("\n## T3 growing l")
    rng = random.Random(7)
    log("x | l | rule | Gz/sqrtx | R | R bound | type | D/x | D/sqrtx")
    summ = []
    for x in xs:
        Sz = Sz_total(x); Gz = Sz - x * math.log(x) + (1 + GAMMA) * x
        for rule, l in (("nextprime(sqrt x)", next_prime(math.sqrt(x))), ("nextprime(sqrt x log^2 x)", next_prime(math.sqrt(x) * math.log(x) ** 2))):
            A = [0.0] * l
            for n, lp, _, _ in pp:
                if n > x: break
                A[n % l] += lp * (x / n - 1)
            R = A[0] + A[1] + A[l - 1]
            t = {g: A[g] - A[l - g] for g in range(2, (l - 1) // 2 + 1)}  # D = sum_pairs eps_g t_g, eps_g = -1 iff g in Phi
            def Dof(Phi):
                return sum((-tv if g in Phi else tv) for g, tv in t.items())
            types = [("half", half_type(l))] + [(f"rand{i}", random_type(l, rng)) for i in range(3)]
            for nm, Phi in types:
                D = Dof(Phi)
                log(f"{x} | {l} | {rule} | {Gz/math.sqrt(x):.4f} | {R:.6g} | {bound_R(x,l):.6g} | {nm} | {D/x:.6f} | {D/math.sqrt(x):.3f}")
            vals = list(t.values())
            g1 = greedy(vals); k1 = kk(vals)
            small = " ".join(f"t_{g}/x={t[g]/x:.4f}" for g in (2, 3, 4, 5, 7))
            nz = sum(1 for v in vals if v != 0)
            sumabs = sum(abs(v) for v in vals)
            log(f"  {small}; pairs={len(vals)} nonzero={nz}; sum|t_g|/x={sumabs/x:.4f}; min|D| greedy/sqrtx={g1/math.sqrt(x):.3e}, Karmarkar-Karp/sqrtx={k1/math.sqrt(x):.3e}")
            summ.append((x, l, rule, g1 / math.sqrt(x), k1 / math.sqrt(x)))
    return summ

if __name__ == "__main__":
    which = sys.argv[2] if len(sys.argv) > 2 else "123"
    if "1" in which:
        T1([7, 11, 13, 101], [x for x in grid(10**3, NMAX, 8)])
        log(f"# T1 done {time.time()-T0:.0f}s")
    if "2" in which:
        T2(grid(10**3, NMAX, 4))
        T2(grid(10**3, NMAX, 4), (7, 31, 11))
        log(f"# T2 done {time.time()-T0:.0f}s")
    if "3" in which:
        T3([x for x in (10**4, 10**5, 10**6, 10**7) if x <= NMAX])
        log(f"# T3 done {time.time()-T0:.0f}s")
