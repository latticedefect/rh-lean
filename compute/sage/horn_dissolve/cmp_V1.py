"""V1: compare eigenvalue lists from different expansion vertices. Usage: python3 -I cmp_V1.py <receipt> n1,n2 Rcmp"""
import json, sys
R = sys.argv[1]; ns = [int(x) for x in sys.argv[2].split(',')]; Rc = float(sys.argv[3])
def load(n, V):
    d = json.load(open(f"{R}/data/V1_n{n}_{V}.json"))
    out = {}
    for s, L in d['cand'].items():
        out[s] = sorted(b for a, b, c, dd in L if c < 1e-6 and a == 'r' and b <= Rc)
        out[s + '_lam'] = sorted(b for a, b, c, dd in L if c < 1e-6 and a == 'lam')
    return out
ok = True
for n in ns:
    L = {V: load(n, V) for V in 'ABC'}
    for s in ('N', 'D'):
        for key in (s, s + '_lam'):
            cnt = {V: len(L[V][key]) for V in 'ABC'}
            same = len(set(cnt.values())) == 1
            md = max((max(abs(L['A'][key][i] - L[V][key][i]) for i in range(len(L['A'][key]))) for V in 'BC') if same and L['A'][key] else [0.0]) if same else float('nan')
            print(f"n={n} sector {key}: counts {cnt}  max |diff| over vertices = {md:.2e}")
            ok &= same and (md < 1e-6 if same else False)
        print("   A:", [round(x, 8) for x in L['A'][s]], "lam:", [round(x, 8) for x in L['A'][s + '_lam']])
print("V1", "PASS" if ok else "FAIL")
