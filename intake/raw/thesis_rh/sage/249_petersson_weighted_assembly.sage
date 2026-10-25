"""
249_petersson_weighted_assembly.sage (2026-08-31) — the Petersson-weighted
full-embedding assembly of the shifted-convolution L (DMO transfer term),
done properly. Fixes 248 (which used one embedding per orbit).

A(m;s) = Sum_{j=1..14} L-hat(f_j,m;s) / ||f_j||^2, j over EVERY embedding
of both Galois orbits (deg 2 + deg 12 = 14 = genus).
- all embeddings: K.complex_embeddings() (Hecke fields totally real -> all real).
- ||f_j||^2 via Rankin-Selberg leading constant C_j: S_j(X)=sum_{n<=X}a_j(n)^2 ~ C_j X^2,
  C_j prop ||f_j||^2 (const common to all level-167 wt-2 forms). weight = 1/C_j.
- L-hat(f,m;s)=sum a(n)a(n+m)/n^s - sum a(n)a(n-m)/n^s, s=2 (DMO convention).
  convergence: sharp T=600/1500/3000 + Hann taper at T=3000.
"""
import json, os
from math import cos, pi

p = 167; s = 2
X_LIST = [1000, 2000, 4000]      # Rankin-Selberg norm fit points
T_LIST = [600, 1500, 3000]       # sharp truncations for L-hat
T_HANN = 3000                    # Hann-tapered truncation
M_LIST = [1, 2, 3, 4, 5]
N_MAX = max(max(X_LIST), max(T_LIST)) + max(M_LIST) + 2

res = {'p': int(p), 's': int(s),
       'X_list': [int(x) for x in X_LIST], 'T_list': [int(t) for t in T_LIST],
       'T_hann': int(T_HANN), 'forms': [], 'assembled': {}}
OUT = 'sage/_out/249_petersson_weighted_assembly.json'
os.makedirs('sage/_out', exist_ok=True)

def save():
    json.dump(res, open(OUT, 'w'), indent=1)

NF = list(Newforms(p, 2, names='a'))
print('orbits:', [f.hecke_eigenvalue_field().degree() for f in NF])

# --- per orbit: q-expansion once, then every embedding -> a real form ---
forms = []   # each: dict(orbit, emb_idx, a[list of floats length N_MAX+1])
for oi, f in enumerate(NF):
    K = f.hecke_eigenvalue_field()
    d = K.degree()
    qexp = f.qexp(N_MAX + 1)
    coeffs_K = [K(0)] + [qexp[n] for n in range(1, N_MAX + 1)]  # index 1..N_MAX
    embs = K.complex_embeddings()
    assert len(embs) == d, "embedding count %d != degree %d" % (len(embs), d)
    for ei, emb in enumerate(embs):
        a = [0.0] * (N_MAX + 1)
        for n in range(1, N_MAX + 1):
            z = emb(coeffs_K[n])
            a[n] = float(z.real())   # totally real: imag ~ 0
        forms.append({'orbit': int(oi), 'deg': int(d), 'emb_idx': int(ei), 'a': a})
    print('orbit %d deg %d: %d embeddings expanded' % (oi, d, d))

assert len(forms) == 14, "expected 14 forms, got %d" % len(forms)

# --- Petersson weight via Rankin-Selberg leading constant C = S(X)/X^2 ---
for fm in forms:
    a = fm['a']
    partial = {}
    running = 0.0
    xi = 0
    Xs = sorted(X_LIST)
    cum = 0.0
    idx = 0
    for X in Xs:
        while idx < X:
            idx += 1
            cum += a[idx] * a[idx]
        partial[X] = cum
    fm['S_of_X'] = {str(X): float(partial[X]) for X in Xs}
    fm['C_of_X'] = {str(X): float(partial[X] / X**2) for X in Xs}
    Xbig = Xs[-1]
    fm['C'] = float(partial[Xbig] / Xbig**2)          # relative ||f||^2
    fm['weight'] = float(1.0 / fm['C'])               # 1/||f||^2
    # X^2-law check: slope of log S vs log X between last two X
    X1, X2 = Xs[-2], Xs[-1]
    fm['slope_check'] = float((log(partial[X2]) - log(partial[X1])) / (log(X2) - log(X1)))

# --- L-hat per form, sharp at each T and Hann-tapered ---
def Lhat_sharp(a, m, T):
    Lp = sum(a[n] * a[n + m] / float(n)**s for n in range(1, T - m))
    Lm = sum(a[n] * a[n - m] / float(n)**s for n in range(m + 1, T - m))
    return float(Lp - Lm)

def Lhat_hann(a, m, T):
    Lp = 0.0; Lm = 0.0
    for n in range(1, T - m):
        w = 0.5 * (1.0 + cos(pi * n / T))
        Lp += a[n] * a[n + m] / float(n)**s * w
    for n in range(m + 1, T - m):
        w = 0.5 * (1.0 + cos(pi * n / T))
        Lm += a[n] * a[n - m] / float(n)**s * w
    return float(Lp - Lm)

for fm in forms:
    a = fm['a']
    fm['Lhat'] = {}
    for m in M_LIST:
        row = {('sharp_T%d' % T): Lhat_sharp(a, m, T) for T in T_LIST}
        row['hann_T%d' % T_HANN] = Lhat_hann(a, m, T_HANN)
        fm['Lhat']['m%d' % m] = row
    # drop the big a[] before saving
    fm_out = {k: v for k, v in fm.items() if k != 'a'}
    res['forms'].append(fm_out)
save()

# --- assemblies ---
# use the best-converged L-hat estimate: Hann at T_HANN
def lhat_best(fm_out, m):
    return fm_out['Lhat']['m%d' % m]['hann_T%d' % T_HANN]

for m in M_LIST:
    unw = float(sum(lhat_best(fm, m) for fm in res['forms']))          # ~ field trace, real
    wtd = float(sum(fm['weight'] * lhat_best(fm, m) for fm in res['forms']))
    # also sharp-T3000 assembly for cross-check
    unw_sharp = float(sum(fm['Lhat']['m%d' % m]['sharp_T3000'] for fm in res['forms']))
    wtd_sharp = float(sum(fm['weight'] * fm['Lhat']['m%d' % m]['sharp_T3000'] for fm in res['forms']))
    res['assembled']['m%d' % m] = {
        'unweighted_hann': unw, 'weighted_hann': wtd,
        'unweighted_sharp3000': unw_sharp, 'weighted_sharp3000': wtd_sharp,
        'sign_weighted_hann': int(sign(wtd)),
    }
save()

print('=== weights (relative ||f||^2 = C, weight=1/C) ===')
for fm in res['forms']:
    print('  orbit%d emb%02d: C=%.4g  w=%.4g  slope=%.3f' %
          (fm['orbit'], fm['emb_idx'], fm['C'], fm['weight'], fm['slope_check']))
print('=== assembly A(m;2) ===')
for m in M_LIST:
    A = res['assembled']['m%d' % m]
    print('  m=%d: weighted(hann)=%+.4g  sign=%+d | unweighted(hann)=%+.4g | weighted(sharp3000)=%+.4g'
          % (m, A['weighted_hann'], A['sign_weighted_hann'], A['unweighted_hann'], A['weighted_sharp3000']))
signs = [res['assembled']['m%d' % m]['sign_weighted_hann'] for m in M_LIST]
print('=== sign vector (weighted, m=1..5):', signs, '===')
print('SIGN-DEFINITE' if len(set(signs)) == 1 else 'SIGN-INDEFINITE')
save()
print('saved', OUT)
