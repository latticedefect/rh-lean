# phi_spiral: tables.md from data/part{1,2,3}.json and the thesis's 154 / 364 outputs (read-only). /usr/bin/python3.
#   /usr/bin/python3 compute/sage/phi_spiral/ps_tables.py <receipt_dir> [parts...]
import json, sys, os
from math import comb

R = sys.argv[1]
parts = sys.argv[2:] or ['1', '2', '3']
D = os.path.join(R, 'data')
TH = 'intake/raw/thesis_rh/sage/_out'
out = []


def fisher(a, b, c, d):
    """two-sided Fisher exact p for [[a,b],[c,d]] (sum of probabilities <= observed)."""
    r1, r2, c1, n = a + b, c + d, a + c, a + b + c + d
    def pr(x):
        return comb(r1, x) * comb(r2, c1 - x) / comb(n, c1)
    p0 = pr(a)
    lo, hi = max(0, c1 - r2), min(r1, c1)
    return min(1.0, sum(pr(x) for x in range(lo, hi + 1) if pr(x) <= p0 * (1 + 1e-9)))


if '1' in parts:
    P1 = json.load(open(os.path.join(D, 'part1.json')))['results']
    th = {r['level']: r for r in json.load(open(os.path.join(TH, '364_strict_golden_brandt_matrix_census.json')))['levels']}
    out.append('## Part 1 — T_ℓ on the integral golden lattice L = V ∩ ℤ^H (V = ker(B₂² + B₂ − I))\n')
    out.append('| p | H | dim V | B(p) on V | all T_ℓ integral (ℓ ≤ 47) | T₂ on L | charpoly T₂ | [O(L) : ℤ[T₂]] | conductor of ℤ[T₂] in ℤ[φ] | [O(L) : ℤ-span{I, T_ℓ}] | P with P⁻¹(−T₂)P = [[1,1],[1,0]] | Fibonacci basis in ℤ^H | 364 affine (q ≤ 11) reproduced |')
    out.append('|---|---|---|---|---|---|---|---|---|---|---|---|---|')
    for r in P1:
        p = r['p']
        rep = all(r['T_l'][q]['affine_in_T2'] == th[p]['affine_in_T2'][q] for q in ['3', '5', '7', '11'] if q in r['T_l']) if p in th else 'n/a'
        out.append('| %d | %d | %d | %s | %s | %s | %s | %s | %s | %s | %s | %s | %s |' % (
            p, r['H'], r['golden_block_dim'], r['B_p_on_block'], r['all_integral'], r['T2_lattice'], r['T2_charpoly'],
            r.get('index_ZT2_in_centraliser'), r.get('conductor_of_ZT2_in_Zphi'), r.get('index_Hecke_span_in_centraliser'),
            r.get('fibonacci_P'), r.get('fibonacci_basis_in_ZH'), rep))
    out.append('\na_ℓ = x + yφ in the embedding a₂ = φ − 1 = 1/φ (T_ℓ = a·I + b·T₂ on L, x = a − b, y = b); every charpoly matched (x − a_ℓ)(x − a_ℓ′), every (a, b) integral: %s\n' % all(
        v['charpoly_matches_conjugate_pair'] and v['integral_coeffs'] and v['affine_exact'] for r in P1 for v in r['T_l'].values()))
    ls = sorted({int(l) for r in P1 for l in r['T_l']})
    out.append('| ℓ | ' + ' | '.join(str(r['p']) for r in P1) + ' |')
    out.append('|---|' + '---|' * len(P1))
    for l in ls:
        cells = []
        for r in P1:
            v = r['T_l'].get(str(l))
            if v is None:
                cells.append('—')
                continue
            xx, yy = int(v['a_l_x_plus_y_phi'][0]), int(v['a_l_x_plus_y_phi'][1])
            cells.append('%d %s %dφ' % (xx, '+' if yy >= 0 else '−', abs(yy)))
        out.append('| %d | %s |' % (l, ' | '.join(cells)))
    out.append('\nT_ℓ matrices on L (lattice basis = columns `lattice_basis_in_ZH`) are in data/part1.json.\n')

if '2' in parts:
    P2 = json.load(open(os.path.join(D, 'part2.json')))['results']
    th334 = {}
    for line in open(os.path.join(TH, '334_golden_primes_ground_up.jsonl')):
        try:
            j = json.loads(line)
        except Exception:
            continue
        if j.get('tag') == 'zeta_line' and j.get('label') == '-phi':
            th334.setdefault(j['p'], []).append(j)
    out.append('## Part 2 — signs, rank, L(f, 1) of the golden orbit; W-split of S₂(Γ₀(p))\n')
    out.append('| p | w_p | a_p | ε = −w_p | B(p) on V (Part 1) | order at centre (emb 1, 2) | L(f,1) (a₂ = −φ, 1/φ) | L′(f,1) | thesis 334 L(1) / L′(1) | dim S₂ | dim w=+1 | dim w=−1 |')
    out.append('|---|---|---|---|---|---|---|---|---|---|---|---|')
    P1d = {r['p']: r for r in json.load(open(os.path.join(D, 'part1.json')))['results']} if os.path.exists(os.path.join(D, 'part1.json')) else {}
    for r in P2:
        g, e = r['golden_orbit'], r['embeddings']
        t = th334.get(r['p'], [])
        out.append('| %d | %+d | %+d | %+d | %s | %s | %s | %s | %s | %d | %d | %d |' % (
            r['p'], g['w_p'], g['a_p'], g['eps'], P1d.get(r['p'], {}).get('B_p_on_block'),
            ', '.join(str(x['order_at_centre']) for x in e), ', '.join('%.6f' % x['L_at_1'] for x in e),
            ', '.join('%.6f' % x['Lprime_at_1'] for x in e),
            '; '.join('%.6f / %.6f' % (x['L1'], x['L1p']) for x in t), r['dim_S2'], r['dim_w_plus'], r['dim_w_minus']))
    out.append('\nRegistered features (twisted = ε = −1):\n')
    feats = ['mod5', 'mod8', 'mod12', 'mod120', 'leg_5_p', 'leg_p_5', 'pm1_mod5']
    out.append('| p | ε | ' + ' | '.join(feats) + ' |')
    out.append('|---|---|' + '---|' * len(feats))
    for r in P2:
        out.append('| %d | %+d | %s |' % (r['p'], r['golden_orbit']['eps'], ' | '.join(str(r['features'][f]) for f in feats)))
    sep = {}
    for f in feats:
        A = {str(r['features'][f]) for r in P2 if r['golden_orbit']['eps'] == -1}
        B = {str(r['features'][f]) for r in P2 if r['golden_orbit']['eps'] == 1}
        sep[f] = (sorted(A), sorted(B), not (A & B))
    out.append('\n| feature | values at ε = −1 | values at ε = +1 | separates |')
    out.append('|---|---|---|---|')
    for f, (A, B, s) in sep.items():
        out.append('| %s | %s | %s | %s |' % (f, A, B, s))
    # extension on the thesis's 154 sequence (28 strict golden primes <= 3600, Brandt sign = a_p = eps)
    seq = json.load(open(os.path.join(TH, '154_golden_sign_sequence.json')))['data']['sequence']
    out.append('\nExtension on the thesis\'s 154 sequence (28 strict golden primes ≤ 3600; its sign = Brandt B(p) = a_p = ε): sign-pure classes with ≥ 2 members.\n')
    out.append('| modulus / feature | pure classes (class: n, sign) | mixed classes |')
    out.append('|---|---|---|')
    def leg5(p):
        return 1 if p % 5 in (1, 4) else -1
    for name, fn in [('mod 4', lambda p: p % 4), ('mod 5', lambda p: p % 5), ('mod 8', lambda p: p % 8),
                     ('mod 12', lambda p: p % 12), ('mod 20', lambda p: p % 20), ('mod 24', lambda p: p % 24),
                     ('mod 60', lambda p: p % 60), ('mod 120', lambda p: p % 120), ('(5/p)', leg5)]:
        cl = {}
        for p, s in seq:
            cl.setdefault(fn(p), []).append(s)
        pure = ['%s: %d, %+d' % (k, len(v), v[0]) for k, v in sorted(cl.items()) if len(v) >= 2 and len(set(v)) == 1]
        mixed = sum(1 for v in cl.values() if len(set(v)) > 1)
        out.append('| %s | %s | %d |' % (name, '; '.join(pure) or 'none', mixed))
    npos = sum(1 for _, s in seq if s == 1)
    n11 = [p for p, s in seq if p % 20 == 11]
    out.append('\nSequence: %d primes, %d with sign +1, %d with −1. Class 11 mod 20 members: %s. Probability that a fixed class '
               'of 4 random draws (without replacement) from this sequence is all −1: C(%d,4)/C(28,4) = %.4f.\n' % (
                   len(seq), npos, len(seq) - npos, n11, len(seq) - npos, comb(len(seq) - npos, 4) / comb(28, 4)))

if '3' in parts:
    P3 = json.load(open(os.path.join(D, 'part3.json')))['results']
    q = [r for r in P3 if r['deg'] == 2]
    out.append('## Part 3 — all newform orbits, weight 2, prime level p ≤ %d\n' % max(r['p'] for r in P3))
    out.append('Orbits: %d (degree 1: %d, degree 2: %d, degree ≥ 3: %d) at %d prime levels.\n' % (
        len(P3), sum(r['deg'] == 1 for r in P3), len(q), sum(r['deg'] >= 3 for r in P3), len({r['p'] for r in P3})))
    out.append('| p | d (ℚ(√d)) | fundamental unit | N(u) | w_p | ε | a₂ minpoly |')
    out.append('|---|---|---|---|---|---|---|')
    for r in q:
        out.append('| %d | %d | %s | %+d | %+d | %+d | %s |' % (r['p'], r['d'], r['fund_unit'], r['unit_norm'], r['w_p'], r['eps'], r['minpoly_a2']))
    out.append('\nFields that appear (degree 2): ' + ', '.join('ℚ(√%d) ×%d' % (d, sum(r['d'] == d for r in q)) for d in sorted({r['d'] for r in q})) + '\n')
    out.append('Degree ≥ 3 orbits:\n')
    out.append('| p | degree | field discriminant | contains √5 | w_p | a₂ minpoly |')
    out.append('|---|---|---|---|---|---|')
    for r in P3:
        if r['deg'] >= 3:
            out.append('| %d | %d | %d | %s | %+d | %s |' % (r['p'], r['deg'], r['field_disc'], r['contains_sqrt5'], r['w_p'], r['minpoly_a2']))
    gs = sorted({r['p'] for r in P3 if r['strict_golden']})
    gb = sorted({r['p'] for r in P3 if r['contains_sqrt5']})
    out.append('\nStrict golden levels (a₂ minpoly x² + x − 1): %s. Levels with an orbit field ⊇ ℚ(√5): %s.\n' % (gs, gb))
    def table(rowpred, colpred, rname, cname):
        a = sum(1 for r in q if rowpred(r) and colpred(r)); b = sum(1 for r in q if rowpred(r) and not colpred(r))
        c = sum(1 for r in q if not rowpred(r) and colpred(r)); d = sum(1 for r in q if not rowpred(r) and not colpred(r))
        out.append('| | %s | not %s | total |' % (cname, cname))
        out.append('|---|---|---|---|')
        out.append('| %s | %d | %d | %d |' % (rname, a, b, a + b))
        out.append('| not %s | %d | %d | %d |' % (rname, c, d, c + d))
        out.append('| total | %d | %d | %d |' % (a + c, b + d, a + b + c + d))
        out.append('\nFisher exact two-sided p = %.4f\n' % fisher(a, b, c, d))
    out.append('### N(u) = −1 vs ε = −1 (quadratic orbits)\n')
    table(lambda r: r['unit_norm'] == -1, lambda r: r['eps'] == -1, 'N(u) = −1', 'ε = −1')
    out.append('### N(u) = −1 vs w_p = −1 (ε = +1; the same table, columns swapped)\n')
    table(lambda r: r['unit_norm'] == -1, lambda r: r['w_p'] == -1, 'N(u) = −1', 'w_p = −1')
    out.append('### K = ℚ(√5) vs ε = −1 (quadratic orbits)\n')
    table(lambda r: r['d'] == 5, lambda r: r['eps'] == -1, 'K = ℚ(√5)', 'ε = −1')
    out.append('### strict golden (a₂ minpoly x² + x − 1) vs ε = −1 (quadratic orbits; post hoc, labelled)\n')
    table(lambda r: r['strict_golden'], lambda r: r['eps'] == -1, 'strict golden', 'ε = −1')

hdr = '# phi_spiral — tables (generated by compute/sage/phi_spiral/ps_tables.py from data/part{1,2,3}.json and the thesis _out 154 / 334 / 364)\n'
open(os.path.join(R, 'tables.md'), 'w').write(hdr + '\n' + '\n'.join(out) + '\n')
print('wrote tables.md')
