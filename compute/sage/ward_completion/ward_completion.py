"""ward_completion: is the Ward counterterm the far completion of the level kernel Ex?
Proposal: compute/receipts/2026-11-16_ward_completion/proposal.md (registered before the run).
Usage: sage -python ward_completion.py <outdir>"""
import sys, json, math, time
import numpy as np
import mpmath as mp

out = sys.argv[1]
t0 = time.time()
LEVELS = [3, 4, 5, 6, 8, 10]
tau = 0.0025 * np.arange(1, 160001)

def primes_le(x):
    return [p for p in range(2, int(x) + 1) if all(p % q for q in range(2, int(p ** 0.5) + 1))]

# archimedean kernel on the grid (mpmath digamma, double precision is enough)
mp.mp.dps = 20
k = np.array([float(mp.re(mp.digamma(mp.mpf(1) / 4 + 1j * t / 2))) for t in tau]) - math.log(math.pi)

def poissonK(r, th):
    return (1 - r * r) / (1 - 2 * r * np.cos(th) + r * r)

def Ex(x, t, kk):
    s = kk.copy()
    for p in primes_le(x):
        s += math.log(p) * (1 - poissonK(1 / math.sqrt(p), t * math.log(p)))
    return s

def W(x, t):
    L = math.log(x)
    return 2 * math.sqrt(x) * (0.5 * np.cos(t * L) + t * np.sin(t * L)) / (0.25 + t * t)

def photonK(L, t):
    def F(a):
        return (np.exp(a * L) * (a * np.cos(t * L) + t * np.sin(t * L)) - a) / (a * a + t * t)
    return F(0.5) + F(-0.5)

def maximin(A, B):
    # maximise over c of min_tau (A + c B); concave in c: golden-section search
    f = lambda c: float(np.min(A + c * B))
    lo, hi = -2000.0, 2000.0
    g = (math.sqrt(5) - 1) / 2
    a, b = hi - g * (hi - lo), lo + g * (hi - lo)
    fa, fb = f(a), f(b)
    for _ in range(200):
        if fa < fb:
            lo, a, fa = a, b, fb
            b = lo + g * (hi - lo); fb = f(b)
        else:
            hi, b, fb = b, a, fa
            a = hi - g * (hi - lo); fa = f(a)
    c = (lo + hi) / 2
    v = A + c * B
    i = int(np.argmin(v))
    return c, float(v[i]), float(tau[i])

res = {'levels': {}}
for x in LEVELS:
    L = math.log(x)
    E = Ex(x, tau, k); Wv = W(x, tau); Pk = photonK(L, tau)
    i0 = int(np.argmin(E + Wv)); r0 = int(np.argmin(E))
    c1, m1, t1 = maximin(E + Wv, Pk)
    c1r, m1r, t1r = maximin(E, Pk)
    res['levels'][str(x)] = {
        'm0': float((E + Wv)[i0]), 'tau_m0': float(tau[i0]),
        'm0_raw': float(E[r0]), 'tau_m0_raw': float(tau[r0]),
        'm1': m1, 'c_m1': c1, 'tau_m1': t1,
        'm1_raw': m1r, 'c_m1_raw': c1r, 'tau_m1_raw': t1r,
        'frac_neg_m1': float(np.mean((E + Wv + c1 * Pk) < 0)),
    }
    print(x, res['levels'][str(x)], flush=True)

# C1: W against the numerical derivative of -E1((s-1)L)
c1 = []
mp.mp.dps = 30
for x in (3, 7):
    L = mp.log(x)
    for t in (0.3, 2, 9.06, 25):
        s = mp.mpf(0.5) + 1j * mp.mpf(t)
        h = mp.mpf('1e-6')
        f = lambda z: -mp.e1((z - 1) * L)
        d = (f(s + h) - f(s - h)) / (2 * h)
        num = float(-2 * mp.re(d))
        ana = float(W(x, np.array([t]))[0])
        c1.append({'x': x, 'tau': t, 'numerical': num, 'W': ana, 'rel': abs(num - ana) / max(abs(ana), 1e-300)})
res['C1'] = {'cases': c1, 'pass': all(c['rel'] < 1e-6 for c in c1)}

# C2: the Ward term pairs to zero with a window's transform squared
c2 = []
tt = 0.0005 * np.arange(1, 4000001)  # to 2000
for x in (3, 7):
    L = math.log(x); a = L / 2; om = 2 * math.pi / L
    def sinc_part(b):
        b = np.where(np.abs(b) < 1e-12, 1e-12, b)
        return np.sin(b * a) / b
    gh = sinc_part(tt) + 0.5 * (sinc_part(tt + om) + sinc_part(tt - om))   # ∫ cos²(πw/L) cos(τw) dw on |w| ≤ L/2
    Wt = W(x, tt)
    I = np.trapezoid(gh ** 2 * Wt, tt) / math.pi
    Iabs = np.trapezoid(gh ** 2 * np.abs(Wt), tt) / math.pi
    c2.append({'x': x, 'pairing': float(I), 'abs_pairing': float(Iabs), 'ratio': float(abs(I) / Iabs)})
res['C2'] = {'cases': c2, 'pass': all(c['ratio'] < 1e-6 for c in c2)}

# C3: Ex against its loop expansion
c3 = []; ok3 = True
for x in (3, 10):
    for t in np.linspace(0.1, 50, 10):
        e = float(Ex(x, np.array([t]), np.array([float(mp.re(mp.digamma(mp.mpf(1)/4 + 1j*t/2))) - math.log(math.pi)]))[0])
        loop = float(mp.re(mp.digamma(mp.mpf(1)/4 + 1j*t/2))) - math.log(math.pi)
        for p in primes_le(x):
            loop -= 2 * sum(math.log(p) * p ** (-kk / 2) * math.cos(kk * t * math.log(p)) for kk in range(1, 61))
        c3.append(abs(e - loop)); ok3 &= abs(e - loop) < 1e-9
res['C3'] = {'max_err': max(c3), 'pass': ok3}

# C4: photonK closed form against quadrature
c4 = []; ok4 = True
for x in (3, 10):
    L = math.log(x)
    for t in np.linspace(0.05, 40, 10):
        q = float(mp.quad(lambda u: mp.cosh(u / 2) * mp.cos(t * u), [-L, 0, L]))
        cf = float(photonK(L, np.array([t]))[0])
        c4.append(abs(q - cf)); ok4 &= abs(q - cf) < 1e-9
res['C4'] = {'max_err': max(c4), 'pass': ok4}

lv = res['levels'].values()
H1 = 'POS' if all(v['m0'] >= 0 for v in lv) else 'NEG'
H2 = 'POS' if all(v['m1'] >= 0 for v in lv) else 'NEG'
ctrl = all(res[c]['pass'] for c in ('C1', 'C2', 'C3', 'C4'))
res['H1'], res['H2'] = H1, H2
res['VERDICT'] = (H2 if ctrl else 'INCONCLUSIVE')
res['seconds'] = time.time() - t0
json.dump(res, open(out + '/results.json', 'w'), indent=1)
print('H1', H1, 'H2', H2, 'controls', {c: res[c]['pass'] for c in ('C1','C2','C3','C4')}, 'VERDICT', res['VERDICT'])
print('C1', res['C1']); print('C2', res['C2']); print('C3', res['C3']['max_err'], 'C4', res['C4']['max_err'])
