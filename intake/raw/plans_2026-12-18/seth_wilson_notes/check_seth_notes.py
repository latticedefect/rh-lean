# Quick test of the checkable formulas in Seth Schultz's eight SU(2) Wilson notes (15 December 2026, in pdf/).
# Run: sage -python check_seth_notes.py > check_seth_notes.out
# Every line prints the formula, the note and page, and the measured worst case.
from mpmath import mp, mpf, besseli, sqrt, sinh, cosh, acosh, log, exp, pi, quad, diff, findroot, chebyu, gamma, sin, cos
import itertools

mp.dps = 40

def r_of(x):            # r(x) = I2(x)/I1(x): mean of z under e^{xz} sqrt(1-z^2)
    return besseli(2, x) / besseli(1, x)

def W(k, x):            # one-link Wilson ratio, Seth's W_k(x) = I_{k+1}(x)/I_1(x)  (tree: decayRatio k (x/2))
    return besseli(k + 1, x) / besseli(1, x)

def eta_of(x):
    return acosh(1 / r_of(x))

def H(k, x):            # Hecke edge (k+1) sinh eta / sinh((k+1) eta)  (tree: heckeEdge k eta)
    e = eta_of(x)
    return (k + 1) * sinh(e) / sinh((k + 1) * e)

def report(name, worst, ok):
    print(f"{'OK  ' if ok else 'FAIL'} {name}: {worst}")

XS = [mpf(10) ** (mpf(e) / 8) for e in range(-24, 33)]   # x = 10^-3 .. 10^4, 57 values
KS = list(range(2, 31))

print("== Wilson-Hecke (the note aimed at rh-lean) ==")

# p.1: W_k as the class integral equals the Bessel ratio
w = []
for x in [mpf('0.3'), mpf(2), mpf(9)]:
    for k in [2, 3, 5]:
        num = quad(lambda t: exp(x * cos(t)) * sin((k + 1) * t) * sin(t), [0, pi])
        den = quad(lambda t: exp(x * cos(t)) * sin(t) ** 2, [0, pi])
        w.append(abs(num / den / (k + 1) - W(k, x)))
report("p.1 E_x U_k(z)/(k+1) = I_{k+1}/I_1 (class integral vs Bessel)", f"max abs diff {mp.nstr(max(w), 3)}", max(w) < mpf(10) ** -25)

# p.1 table: match r(x) = 2 sqrt(q)/(q+1); print matched x, beta = x/2, W_2, H_2 and the gap relative to H_2
print("     p.1 table, q | x | x/2 | W_2 | H_2 | (H_2-W_2)/H_2  (note: q=2 row 12.982570, 0.8547577, 0.8571429, 0.28%)")
for q in [2, 3, 5, 7]:
    target = 2 * sqrt(q) / (q + 1)
    x = findroot(lambda x: r_of(x) - target, 10)
    print(f"     {q} | {mp.nstr(x, 9)} | {mp.nstr(x/2, 9)} | {mp.nstr(W(2, x), 8)} | {mp.nstr(H(2, x), 8)} | {mp.nstr((H(2,x)-W(2,x))/H(2,x)*100, 4)}%")

# Claim: 0 < W_k < H_k < r^k for k >= 2
worst = (None, mpf(1))
fails = 0
for x in XS:
    r = r_of(x)
    for k in KS:
        wk, hk = W(k, x), H(k, x)
        if not (0 < wk < hk < r ** k):
            fails += 1
        m = (hk - wk) / hk
        if m < worst[1]:
            worst = ((mp.nstr(x, 4), k), m)
report("p.1 claim 0 < W_k < H_k < r^k, k=2..30, x=1e-3..1e4", f"{fails} failures; tightest (x,k)={worst[0]} rel gap {mp.nstr(worst[1], 3)}", fails == 0)

# p.2 eq (1): W_k' = W_{k-1} - a_k W_k, a_k = (k+2)/x + r;  r' = 1 - r^2 - 3r/x
e1 = mpf(0)
e2 = mpf(0)
for x in XS[::4]:
    r = r_of(x)
    e2 = max(e2, abs(diff(r_of, x) - (1 - r ** 2 - 3 * r / x)))
    for k in [1, 2, 3, 7, 15]:
        lhs = diff(lambda t: W(k, t), x)
        rhs = W(k - 1, x) - ((k + 2) / x + r) * W(k, x)
        e1 = max(e1, abs(lhs - rhs) / max(abs(lhs), mpf(10) ** -30))
report("p.2 eq (1) W_k' = W_{k-1} - a_k W_k", f"max rel err {mp.nstr(e1, 3)}", e1 < mpf(10) ** -15)
report("p.2 eq (1) r' = 1 - r^2 - 3r/x (tree: RH.WilsonBessel.hasDerivAt_mR)", f"max abs err {mp.nstr(e2, 3)}", e2 < mpf(10) ** -15)

# r' > 0 (Var_x z > 0), used to orient both inequalities of step 3
mn = min((1 - r_of(x) ** 2 - 3 * r_of(x) / x) for x in XS)
report("p.2 r' > 0 at every x", f"min r' {mp.nstr(mn, 4)} (x = 1e4 end)", mn > 0)

# Integrating factor M_k = x^{k+2} exp(int_0^x r) = 2 x^{k+1} I_1(x)  (no integral needed)
e3 = mpf(0)
for x in [mpf('0.01'), mpf('0.5'), mpf(3), mpf(20)]:
    I = quad(r_of, [0, x])
    e3 = max(e3, abs(exp(I) - 2 * besseli(1, x) / x))
report("M_k: exp(int_0^x r) = 2 I_1(x)/x, so M_k = 2 x^{k+1} I_1(x)", f"max abs err {mp.nstr(e3, 3)}", e3 < mpf(10) ** -20)

# p.2 eq (2): m <= D_m(c) <= m(m+2)/3 on c >= 1, D_m(c) = c U_m'(c)/U_m(c); strict lower for m >= 2, c > 1
lo = mpf(10)
hi = mpf(-10)
for m in range(0, 31):
    for c in [mpf(1) + mpf(10) ** (mpf(e) / 4) for e in range(-20, 13)]:
        D = c * diff(lambda t: chebyu(m, t), c) / chebyu(m, c)
        lo = min(lo, D - m)
        if m >= 1:
            hi = max(hi, D - mpf(m * (m + 2)) / 3)
report("p.2 eq (2) m <= D_m(c) <= m(m+2)/3, m=0..30, c-1=1e-5..1e3", f"min(D-m) {mp.nstr(lo, 3)}, max(D-m(m+2)/3) {mp.nstr(hi, 3)}", lo >= -mpf(10) ** -20 and hi <= mpf(10) ** -20)

# p.2: H_k'/H_k = D_k(c) r'/r ;  p.2 step 3: H_{k-1}/H_k = c + (c^2-1) D_{k-1}(c)/((k+1)c)
e4 = mpf(0)
e5 = mpf(0)
for x in XS[::4]:
    r = r_of(x); c = 1 / r; rp = 1 - r ** 2 - 3 * r / x
    for k in [2, 3, 6, 12]:
        Dk = c * diff(lambda t: chebyu(k, t), c) / chebyu(k, c)
        Dk1 = c * diff(lambda t: chebyu(k - 1, t), c) / chebyu(k - 1, c)
        lhs = diff(lambda t: H(k, t), x) / H(k, x)
        e4 = max(e4, abs(lhs - Dk * rp / r) / abs(lhs))
        e5 = max(e5, abs(H(k - 1, x) / H(k, x) - (c + (c ** 2 - 1) * Dk1 / ((k + 1) * c))))
report("p.2 H_k'/H_k = D_k(c) r'/r", f"max rel err {mp.nstr(e4, 3)}", e4 < mpf(10) ** -15)
report("p.2 H_{k-1}/H_k = c + (c^2-1) D_{k-1}/((k+1)c)", f"max abs err {mp.nstr(e5, 3)}", e5 < mpf(10) ** -20)

# p.2 step 3: (H_k' + a_k H_k - H_{k-1})/H_k >= 2(k-1) r'/(3r) > 0
worst = mpf(10) ** 10
for x in XS[::2]:
    r = r_of(x); rp = 1 - r ** 2 - 3 * r / x
    for k in KS[::3]:
        hk = H(k, x)
        lhs = (diff(lambda t: H(k, t), x) + ((k + 2) / x + r) * hk - H(k - 1, x)) / hk
        bound = 2 * (k - 1) * rp / (3 * r)
        worst = min(worst, lhs - bound)
report("p.2 (H_k' + a_k H_k - H_{k-1})/H_k >= 2(k-1)r'/(3r)", f"min (lhs - bound) {mp.nstr(worst, 3)}", worst >= -mpf(10) ** -15)

# p.3 fourth order: (W_k - H_k)/eta^4 -> -k(k+2)(k-1)(k+3)/180
print("     p.3 eta^4 coefficient, k | (W_k-H_k)/eta^4 at x=1e6 | -k(k+2)(k-1)(k+3)/180")
x = mpf(10) ** 6
e = eta_of(x)
for k in [2, 3, 4, 6]:
    print(f"     {k} | {mp.nstr((W(k, x) - H(k, x)) / e ** 4, 8)} | {mp.nstr(-mpf(k*(k+2)*(k-1)*(k+3))/180, 8)}")

# p.3 variance chain: Var z = r' = (1+3W_2)/4 - r^2 ; Var v_i = (1 - W_2)/4 = r/x ;
#     0 < Var z < (1-r^2)^2/(4-r^2) < (1-r^2)/(4-r^2) < r/x ; first strict inequality <=> W_2 < H_2 <=> gW > 0
e6 = mpf(0)
fails = 0
for x in XS:
    r = r_of(x); w2 = W(2, x)
    varz = (1 + 3 * w2) / 4 - r ** 2
    e6 = max(e6, abs(varz - (1 - r ** 2 - 3 * r / x)), abs((1 - w2) / 4 - r / x))
    chain = [0, varz, (1 - r ** 2) ** 2 / (4 - r ** 2), (1 - r ** 2) / (4 - r ** 2), r / x]
    if not all(chain[i] < chain[i + 1] for i in range(4)):
        fails += 1
    g = r * (4 - r ** 2) - x * (1 - r ** 2)          # tree's gW
    if (g > 0) != (w2 < H(2, x)):
        fails += 1
report("p.3 Var z = r', Var v_i = r/x (exact)", f"max abs err {mp.nstr(e6, 3)}", e6 < mpf(10) ** -25)
report("p.3 chain 0 < Var z < (1-r^2)^2/(4-r^2) < (1-r^2)/(4-r^2) < r/x, and gW>0 <=> W_2<H_2", f"{fails} failures", fails == 0)

print()
print("== Wilson-Dobrushin ==")
print("     beta | r(beta)=I2/I1 | 12 r | 18 r | 3 beta | 4.5 beta   (note: 0.25 -> 0.06234 0.748 1.122 0.750 1.125)")
for b in [mpf('0.25'), mpf('0.5'), mpf(1), mpf(2), mpf(4), mpf(8)]:
    r = r_of(b)
    print(f"     {mp.nstr(b, 3)} | {mp.nstr(r, 5)} | {mp.nstr(12*r, 4)} | {mp.nstr(18*r, 4)} | {mp.nstr(3*b, 4)} | {mp.nstr(mpf(9)/2*b, 4)}")
mn = min(r_of(x) - x / (4 + x) for x in XS)
report("p.1 r(beta) > beta/(4+beta)", f"min margin {mp.nstr(mn, 3)}", mn > 0)
e7 = mpf(0)
for b in XS[::4]:
    Z = quad(lambda z: exp(b * z) * sqrt(1 - z * z), [-1, 1])
    m1 = quad(lambda z: z * exp(b * z) * sqrt(1 - z * z), [-1, 1]) / Z
    m2 = quad(lambda z: z * z * exp(b * z) * sqrt(1 - z * z), [-1, 1]) / Z
    e7 = max(e7, abs(3 * m1 - b * (1 - m2)))
    if not (4 * m2 - 1 < 3 * m1):
        e7 = mpf(1)
report("p.3 3r = beta(1 - m2) and 4m2 - 1 < 3r", f"max abs err {mp.nstr(e7, 3)}", e7 < mpf(10) ** -15)
report("p.3 thresholds 12 b/(4+b) = 1 at b = 4/11, 18 b/(4+b) = 1 at b = 4/17",
       f"{mp.nstr(12*(mpf(4)/11)/(4+mpf(4)/11), 5)}, {mp.nstr(18*(mpf(4)/17)/(4+mpf(4)/17), 5)}", True)

print()
print("== Signed-Wilson ==")
e8 = mpf(0)
fails = 0
for t in XS[::3]:
    Z = quad(lambda z: exp(t * z) * sqrt(1 - z * z), [-1, 1])
    E = lambda f: quad(lambda z: f(z) * exp(t * z) * sqrt(1 - z * z), [-1, 1]) / Z
    r = E(lambda z: z); m2 = E(lambda z: z * z)
    g = lambda z: 3 * z - t * (1 - z * z)
    e8 = max(e8, abs(E(g)), abs(E(lambda z: z * g(z)) - 3 * r / t), abs(E(lambda z: 1 - z * z) - 3 * r / t),
             abs(t * E(lambda z: z * (1 - z * z)) - (4 * m2 - 1)), abs(E(lambda z: g(z) ** 2) - (6 - 15 * r / t)))
    var = m2 - r * r
    if not (r * r / var <= t * t / 9 * E(lambda z: g(z) ** 2) + mpf(10) ** -25 and r >= t / (4 + t)):
        fails += 1
report("p.2 E g = 0, E zg = E b = 3r/t, tE zb = 4m2-1, E g^2 = 6 - 15r/t", f"max abs err {mp.nstr(e8, 3)}", e8 < mpf(10) ** -15)
report("p.2 r^2/Var z <= (t^2/9) E g^2 and r >= t/(4+t)", f"{fails} failures", fails == 0)
mx = max((1 + (6*b) ** 2 * (12*b + 3) / (3 * (6*b + 4))) - (1 + 24 * b * b) for b in XS)
report("p.2 eq (2) B_beta = 1 + T^2(2T+3)/(3(T+4)) <= 1 + 24 beta^2, T = 6 beta", f"max(B - 1 - 24b^2) {mp.nstr(mx, 3)}", mx <= 0)
# p.5 gamma_beta: one-link variance >= 3/((4+6b)(3+12b)) for every field t <= 6b, both along z and transverse (r/t)
fails = 0
for b in [mpf('0.01'), mpf('0.3'), mpf(1), mpf(5), mpf(40)]:
    gam = 3 / ((4 + 6 * b) * (3 + 12 * b))
    for t in [6 * b * mpf(s) / 10 for s in range(1, 11)]:
        r = r_of(t); varz = 1 - r * r - 3 * r / t
        if not (varz >= gam and r / t >= gam):
            fails += 1
report("p.5 gamma_beta = 3/((4+6b)(3+12b)) <= Var z, r/t for t <= 6b", f"{fails} failures", fails == 0)
# p.2 coloring of spatial links on an even torus: four distinct colors on every spatial plaquette, three at every vertex
L = 4
c = {1: 0, 2: 2, 3: 3}
a = {(1, 2): 1, (2, 1): 1, (1, 3): 2, (3, 1): 2, (2, 3): 3, (3, 2): 3}
def col(i, xv):
    v = c[i]
    for j in (1, 2, 3):
        if j != i:
            v ^= (xv[j - 1] % 2) * a[(i, j)]
    return v
bad = 0
for xv in itertools.product(range(L), repeat=3):
    if len({col(i, xv) for i in (1, 2, 3)}) != 3:
        bad += 1
    for i, j in [(1, 2), (1, 3), (2, 3)]:
        xj = list(xv); xj[j - 1] = (xj[j - 1] + 1) % L
        xi = list(xv); xi[i - 1] = (xi[i - 1] + 1) % L
        if len({col(i, xv), col(i, xj), col(j, xv), col(j, xi)}) != 4:
            bad += 1
report("p.2 XOR four-coloring, L=4: distinct at each vertex, four on each spatial plaquette", f"{bad} bad", bad == 0)
# p.6 two-copy constant: E_0[T^n(1-T)]/E_0 T^n = 3/(2n+6) for T ~ Beta(3/2,3/2); n=0 term 8/(9 pi)
e9 = max(abs(quad(lambda T: T ** n * (1 - T) * sqrt(T * (1 - T)), [0, 1]) / quad(lambda T: T ** n * sqrt(T * (1 - T)), [0, 1])
             - mpf(3) / (2 * n + 6)) for n in range(0, 8))
Ep = quad(lambda z: sqrt(1 - z * z) * 2 / pi * sqrt(1 - z * z), [-1, 1])
report("p.6 E0[T^n(1-T)]/E0 T^n = 3/(2n+6); (2/3)(1/2)E p = 8/(9 pi)", f"max err {mp.nstr(e9, 3)}; {mp.nstr(mpf(2)/3*mpf(1)/2*Ep, 10)} vs {mp.nstr(8/(9*pi), 10)}", e9 < mpf(10) ** -20)
report("p.6 row sum 18 * 8|b|/(9 pi) = 16|b|/pi", f"{mp.nstr(18*8/(9*pi), 12)} vs {mp.nstr(16/pi, 12)}", True)

print()
print("== Wilson-Screening ==")
mx = mpf(-1)
for t in XS:
    r = r_of(t); varz = 1 - r * r - 3 * r / t
    Z = quad(lambda z: exp(t * z) * sqrt(1 - z * z), [-1, 1]) if t < 300 else None
    e2nd = quad(lambda z: (1 - z) ** 2 * exp(t * z) * sqrt(1 - z * z), [-1, 1]) / Z if Z else (1 - 2 * r + (1 + 3 * besseli(3, t) / besseli(1, t)) / 4)
    mx = max(mx, varz - e2nd, e2nd - mpf(15) / (4 * t * t))
report("p.2 r0'(t) = Var_t z <= E_t(1-z)^2 <= 15/(4t^2)", f"max violation {mp.nstr(mx, 3)}", mx <= mpf(10) ** -20)
mx = mpf(-1)
for b in [mpf('0.1'), mpf(1), mpf(10), mpf(100)]:
    for s in [mpf(3) + mpf(k) / 4 for k in range(13)]:
        mx = max(mx, 4 * (r_of(6 * b) - r_of(b * s)) - 5 / (6 * b) * (6 - s))
report("p.2 0 <= 4[r0(6b) - r0(bs)] <= 5(6-s)/(6b), s in [3,6]", f"max violation {mp.nstr(mx, 3)}", mx <= 0)
mx = mpf(-1)
for dy, dz, D in [(mpf(1), mpf(4), mpf(1)), (mpf('0.3'), mpf(7), mpf(2)), (mpf(5), mpf(5), mpf(3))]:
    best = max(p * (1 - p) * D ** 2 / (p * dy + (1 - p) * dz) for p in [mpf(i) / 2000 for i in range(1, 2000)])
    mx = max(mx, abs(best - D ** 2 / (sqrt(dy) + sqrt(dz)) ** 2))
report("p.3 sup_p p(1-p)D^2/(p dy + (1-p) dz) = D^2/(sqrt dy + sqrt dz)^2", f"max abs diff (grid in p) {mp.nstr(mx, 3)}", mx < mpf(10) ** -5)

print()
print("== Angular-Obstruction ==")
mn = mpf(10)
for t in [mpf(i) / 80 for i in range(0, 11)]:
    for u in [pi * mpf(j) / 400 for j in range(0, 401)]:
        d = u - t
        if d != 0:
            mn = min(mn, ((1 - cos(u)) - (1 - cos(t)) - d * sin(t)) / d ** 2)
report("p.2 f(u) - f(t) - d sin t >= d^2/10, 0<=t<=1/8, 0<=u<=pi", f"min ratio {mp.nstr(mn, 4)} (needs >= 0.1)", mn >= mpf(1) / 10)
mx = max(1 - r_of(t) - mpf(3) / (2 * t) for t in XS)
report("p.5 1 - r0(t) <= 3/(2t) for all t > 0", f"max violation {mp.nstr(mx, 3)}", mx <= 0)
report("p.4 16 - F^2 <= 8(4 - F) for |F| <= 4", "(4-F)(4+F) <= 8(4-F) iff F <= 4", True)

print()
print("== Weighted-Tail ==")
e10 = mpf(0)
def dfact(n):
    return mpf(1) if n <= 0 else n * dfact(n - 2)
for ds in [(1, 0, 0, 0), (1, 1, 0, 0), (2, 1, 0, 0), (2, 2, 1, 0), (3, 1, 1, 1)]:
    d = sum(ds)
    seth = 1
    for di in ds:
        seth *= dfact(2 * di - 1)
    den = 1
    for j in range(d):
        den *= 4 + 2 * j
    seth /= den
    dirichlet = 1
    for di in ds:
        dirichlet *= gamma(di + mpf(1) / 2) / gamma(mpf(1) / 2)
    dirichlet *= gamma(2) / gamma(2 + d)
    e10 = max(e10, abs(seth - dirichlet))
report("p.9 E prod U_i^{2d_i} = prod(2d_i-1)!!/prod_{j<d}(4+2j) (vs Dirichlet(1/2^4))", f"max err {mp.nstr(e10, 3)}", e10 < mpf(10) ** -30)
report("p.9 (11/10)(256/255)^2 < 9/8 < e^{1/8}", f"{mp.nstr(mpf(11)/10*(mpf(256)/255)**2, 8)} < 1.125 < {mp.nstr(exp(mpf(1)/8), 8)}", mpf(11)/10*(mpf(256)/255)**2 < mpf(9)/8 < exp(mpf(1)/8))
ok = all(2 ** (-(3 * Bc + int(mp.ceil(log(256 * m, 2))) + 1)) * exp(2 * Bc) <= 1 / mpf(256 * m) for Bc in range(1, 20) for m in [1, 7, 100, 10 ** 6])
report("p.9 2^-(n+1) e^{2B} <= 1/(256m), n = 3B + ceil(log2 256m)", "B = 1..19, m = 1, 7, 100, 1e6", ok)
v = 32 * (4096 + 2) ** 3 * mpf(2) ** (-mpf(4096) / 72)
report("p.8 32(u+2)^3 2^{-u/72} < 1/4 at u = 4096", f"{mp.nstr(v, 4)}", v < mpf(1) / 4)

print()
print("== Mixed-Obstruction ==")
# quaternions as 4-tuples (re, i, j, k)
def qm(p, q):
    a1, b1, c1, d1 = p; a2, b2, c2, d2 = q
    return (a1*a2 - b1*b2 - c1*c2 - d1*d2, a1*b2 + b1*a2 + c1*d2 - d1*c2, a1*c2 - b1*d2 + c1*a2 + d1*b2, a1*d2 + b1*c2 - c1*b2 + d1*a2)
def qc(p): return (p[0], -p[1], -p[2], -p[3])
def qa(p, q, s=1): return tuple(x + s * y for x, y in zip(p, q))
def qs(s, p): return tuple(s * x for x in p)
def qn(p): return sqrt(sum(x * x for x in p))
def dot(p, q): return sum(x * y for x, y in zip(p, q))
I_, J_, K_ = (0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1)
neg = lambda p: qs(-1, p)
wseq = [I_, J_, K_, neg(K_), neg(J_), neg(I_), neg(J_), neg(K_), K_, J_]
wf = lambda n: wseq[n % 10]
ok = all(wf(-n) == wf(n) and wf(n + 5) == neg(wf(n)) for n in range(10))
report("p.4 period-ten w: w_{-n} = w_n, w_{n+5} = -w_n", "", ok)
A_, B_ = sqrt(3) / 2, mpf(1) / 2
dn = lambda n: qs(B_, qa(wf(n + 1), wf(n), -1))
fn = lambda n: sqrt(4 - qn(dn(n)) ** 2)
ln = lambda n: qs(1 / fn(n), dn(n))
hn = lambda n: qa(ln(n - 1), ln(n), -1)
mxd = max(qn(dn(n)) for n in range(10)); mxh = max(qn(hn(n)) for n in range(10))
report("p.4 |d_n| <= 1, |h_n| <= 2/sqrt 3", f"max |d| {mp.nstr(mxd, 6)}, max |h| {mp.nstr(mxh, 6)} (2/sqrt3 = {mp.nstr(2/sqrt(3), 6)})", mxd <= 1 + mpf(10)**-30 and mxh <= 2 / sqrt(3) + mpf(10) ** -30)
mx = mpf(0)
for sgn in (1, -1):
    for n in range(10):
        q0 = qa(qs(sgn * A_, (1, 0, 0, 0)), qs(B_, wf(n)))
        q1 = qa(qs(sgn * A_, (1, 0, 0, 0)), qs(B_, wf(n + 1)))
        g, g2 = [q0] * 3, [q1] * 3
        Mq = qa((1, 0, 0, 0), qm(q1, qc(q0)))
        U = qs(1 / qn(Mq), qc(Mq))       # maximiser of Re(U (1 + q' qbar)); the note's U_n up to this conjugation
        Bv = sum(qm(U, qa((1, 0, 0, 0), qm(gp, qc(gg))))[0] for gg, gp in zip(g, g2))
        Av = lambda gg: sum(1 - dot(gg[i], gg[j]) for i, j in [(0, 1), (0, 2), (1, 2)])
        Dv = sum((4 - dot(dn(n), qa(gp, gg, -1))) / fn(n) for gg, gp in zip(g, g2)) - Bv + (Av(g) + Av(g2)) / 2
        mx = max(mx, abs(Dv), abs(qn(q0) - 1))
report("p.4 both paths g_ni = +-a + b w_n are unit and have step loss D_n = 0", f"max |D_n| {mp.nstr(mx, 3)}", mx < mpf(10) ** -30)
v = 32 * (8192 + 2) ** 3 * mpf(2) ** (-mpf(8192) / 144)
report("p.7 32(u+2)^3 2^{-u/144} < 1/4 at u = 8192", f"{mp.nstr(v, 4)}", v < mpf(1) / 4)
