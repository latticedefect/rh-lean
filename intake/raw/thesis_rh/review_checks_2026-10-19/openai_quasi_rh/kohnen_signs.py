import json, math, re, sys
d = json.load(open(sys.argv[1]))
cs = d['c_0_to_400']
phi = (1 + 5 ** 0.5) / 2
def ev(s, y):
    s = s.replace(' ', '')
    m = re.fullmatch(r'([+-]?\d*)\*?y?([+-]\d+)?', s) if 'y' in s else None
    if 'y' not in s: return float(s)
    a, b = s.split('y')[0], s.split('y')[1]
    a = a.rstrip('*'); coef = -1.0 if a == '-' else (1.0 if a in ('', '+') else float(a))
    const = float(b) if b else 0.0
    return coef * y + const
def squarefree(n):
    return all(n % (p * p) for p in range(2, int(n ** 0.5) + 1))
def fundamental(n):        # D = -n
    if n % 4 == 3: return squarefree(n)
    if n % 4 == 0: m = n // 4; return m % 4 in (1, 2) and squarefree(m)
    return False
def kron(D, p):
    if p == 2:
        if D % 2 == 0: return 0
        return 1 if D % 8 in (1, 7) else -1
    r = pow(D % p, (p - 1) // 2, p)
    return 0 if r == 0 else (1 if r == 1 else -1)
rows = []
for n, s in enumerate(cs):
    if s == '0' or not fundamental(n): continue
    rows.append((n, ev(s, phi), ev(s, 1 - phi)))
print(f"fundamental D=-n with c != 0, n <= 400: {len(rows)}")
for emb, idx in (("y=phi", 1), ("y=1-phi", 2)):
    sg = [1 if r[idx] > 0 else -1 for r in rows]
    print(f"  {emb}: signs +{sg.count(1)} / -{sg.count(-1)}")
    for p in (2, 3, 5, 7, 11, 13):
        pairs = [(sgn, kron(-r[0], p)) for sgn, r in zip(sg, rows) if kron(-r[0], p) != 0]
        agree = sum(1 for a, b in pairs if a == b) / len(pairs)
        print(f"     sign vs (D/{p}): agreement {agree:.2f} over {len(pairs)}  (0.5 = no relation)")
both = [(1 if r[1] > 0 else -1) * (1 if r[2] > 0 else -1) for r in rows]
print(f"  sign(c^phi)*sign(c^(1-phi)) = +1 in {both.count(1)}/{len(both)} (norm sign)")
