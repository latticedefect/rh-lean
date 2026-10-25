"""
250_born_krein_weighted_assembly.sage (2026-08-31) — the Born-Krein (flip-sign)
weighting of the shifted-convolution assembly, vs the automorphic Petersson
weighting (H-249). Tom: the physics weight is sgn(S_2) = sign of the flip =
sgn(a_f(2)) (time-orientation rel [111]), not 1/||f||^2.

Reuses 249's converged L-hat(f_j,m;2) (hann_T3000) and Petersson weights.
Recomputes flip sign sgn(a_f(2)) per embedded form (same embedding order).
Assembles under: unweighted, Petersson (1/C), Krein sign (sgn a2),
Krein x Petersson (sgn a2 / C). Checks the (8,7) Krein-signature split.
"""
import json, os

p = 167
M_LIST = [1, 2, 3, 4, 5]
IN = 'sage/_out/249_petersson_weighted_assembly.json'
OUT = 'sage/_out/250_born_krein_weighted_assembly.json'
d249 = json.load(open(IN))

# --- flip sign sgn(a_f(2)) per embedded form, SAME embedding order as 249 ---
NF = list(Newforms(p, 2, names='a'))
flip = {}   # (orbit, emb_idx) -> {'a2':float,'sgn':int}
for oi, f in enumerate(NF):
    K = f.hecke_eigenvalue_field()
    a2 = f.qexp(3)[2]                      # a_f(2) in K
    embs = K.complex_embeddings()
    for ei, emb in enumerate(embs):
        val = float(emb(a2).real())
        flip[(oi, ei)] = {'a2': val, 'sgn': int(sign(val))}

# --- attach flip data to 249's forms, build weight vectors ---
forms = []
for fm in d249['forms']:
    key = (fm['orbit'], fm['emb_idx'])
    a2 = flip[key]['a2']; sg = flip[key]['sgn']
    Lh = {m: fm['Lhat']['m%d' % m]['hann_T3000'] for m in M_LIST}   # converged L-hat
    forms.append({
        'orbit': fm['orbit'], 'emb_idx': fm['emb_idx'], 'deg': fm['deg'],
        'C': fm['C'], 'w_pet': fm['weight'], 'a2': a2, 'flip_sgn': sg,
        'Lhat': {str(m): float(Lh[m]) for m in M_LIST},
    })

# --- Krein signature check: cuspidal +/- split, + Eisenstein/photon (+1) ---
n_plus = sum(1 for f in forms if f['flip_sgn'] > 0)
n_minus = sum(1 for f in forms if f['flip_sgn'] < 0)
n_zero = sum(1 for f in forms if f['flip_sgn'] == 0)
# photon = Eisenstein T_2 eigenvalue = 2+1 = 3 > 0 -> forward (+)
krein = {'cuspidal_plus': int(n_plus), 'cuspidal_minus': int(n_minus),
         'cuspidal_zero': int(n_zero),
         'with_photon': [int(n_plus + 1), int(n_minus)]}

# --- assemblies under each weighting ---
def assemble(weightfn):
    out = {}
    for m in M_LIST:
        val = float(sum(weightfn(f) * f['Lhat'][str(m)] for f in forms))
        out['m%d' % m] = val
    return out

W = {
    'unweighted':        lambda f: 1.0,
    'petersson':         lambda f: f['w_pet'],
    'krein_sign':        lambda f: float(f['flip_sgn']),
    'krein_x_petersson': lambda f: float(f['flip_sgn']) * f['w_pet'],
}
assembled = {}
for name, wf in W.items():
    A = assemble(wf)
    signs = [int(sign(A['m%d' % m])) for m in M_LIST]
    assembled[name] = {'A': {k: float(v) for k, v in A.items()},
                       'signs': signs,
                       'definite': bool(len(set(signs)) == 1)}

res = {'p': int(p), 'source': IN, 'krein_signature': krein,
       'forms': forms, 'assembled': assembled}
os.makedirs('sage/_out', exist_ok=True)
json.dump(res, open(OUT, 'w'), indent=1)

# --- report ---
print('=== flip sign sgn(a_f(2)) per embedded form ===')
for f in forms:
    print('  orbit%d emb%02d: a2=%+.4f  flip=%+d  (C=%.3g)' %
          (f['orbit'], f['emb_idx'], f['a2'], f['flip_sgn'], f['C']))
print('=== Krein signature check ===')
print('  cuspidal split: %d(+) / %d(-) / %d(0)' % (n_plus, n_minus, n_zero))
print('  with photon(+): (%d, %d)   [target (8,7)]' % (n_plus + 1, n_minus))
print('=== assemblies A(m;2), m=1..5 ===')
for name in ['unweighted', 'petersson', 'krein_sign', 'krein_x_petersson']:
    a = assembled[name]
    vals = ' '.join('%+.4g' % a['A']['m%d' % m] for m in M_LIST)
    tag = 'SIGN-DEFINITE' if a['definite'] else 'sign-indefinite'
    print('  %-18s [%s]  signs=%s  %s' % (name, vals, a['signs'], tag))
print('saved', OUT)
