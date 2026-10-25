# pent_brandt.sage -- the golden-census CM rows on the Brandt module (2026-10-24)
# For each golden-census discriminant D (receipt 141: -15, -43, -120, -163) with (D/p) != 1 (p non-split in Q(sqrt D), so
# the CM points of disc D reduce to supersingular classes): the CM cells of BrandtModule(p) (classes whose left order
# holds an embedding of O_D; O_D maximal, so every embedding is optimal), the character rows P_chi = sum_k chi(x_k) e_{x_k}
# for the characters of Cl(D) (2-torsion for all four D, so any labelling of the h cells by Cl(D) is affine and the
# character set is well defined up to sign), and the pairings S_chi(n) = <<P_chi, M(n) P_chi>> (M(n)_ab = theta coefficient
# of I_a conj(I_b), as ../brandt_rows/rows_data.sage), checked against C * a_chi(n), a_chi = coefficients of
# L(chi_d1) L(chi_d2) (the genus factorization), C fitted at n = 1, and the cross pairings against 0.
# Usage: sage pent_brandt.sage p [NCPU=12]
import sys, json, time, os
p = int(sys.argv[1]); NCPU = int(sys.argv[2]) if len(sys.argv) > 2 else 12
HERE = os.path.dirname(os.path.abspath(sys.argv[0]))
t0 = time.time()
def say(*a):
    print('[p=%d %6.1fs]' % (p, time.time() - t0), *a, flush=True)
DLIST = {-15: (1, 4), -43: (1, 11), -120: (0, 30), -163: (1, 41)}     # D: (trace t, norm n) of a generator of O_D
Br = BrandtModule(p); Lid = Br.right_ideals(); H = len(Lid); orders = [I.left_order() for I in Lid]
say('H = %d' % H)
active = {D: tn for D, tn in DLIST.items() if kronecker_symbol(D, p) != 1}
say('golden-census D non-split at p: %s; split (no supersingular CM points): %s' % (
    sorted(active), sorted(D for D in DLIST if D not in active)))
NMAXN = max(tn[1] for tn in active.values()) if active else 0

@parallel(ncpus=NCPU)
def emb_count(i):
    O = orders[i]; b = O.basis()
    Q = QuadraticForm(ZZ, matrix(ZZ, 4, 4, lambda r, s: (b[r] * b[s].conjugate()).reduced_trace()))
    sv = Q.short_vector_list_up_to_length(NMAXN + 1)
    res = {}
    for D, (t, n) in active.items():
        m = 0
        for v in sv[n]:
            x = sum(ZZ(v[k]) * b[k] for k in range(4))
            if x.reduced_trace() == t:
                m += 1
        res[D] = m
    return res, len(sv[1])

units = [0] * H; emb = {D: {} for D in active}
for (args, kw), (res, u) in emb_count(list(range(H))):
    i = args[0]; units[i] = int(u)
    for D in active:
        if res[D]:
            emb[D][i] = res[D]
out = {'p': p, 'H': H, 'active': {str(D): list(tn) for D, tn in active.items()},
       'split': [D for D in DLIST if D not in active], 'D': {}}

def chi_list(d, N):
    return [0] + [kronecker_symbol(d, n) for n in range(1, N + 1)]

@parallel(ncpus=NCPU)
def theta_pair(a, b, prec):
    return [int(t) for t in Lid[a].multiply_by_conjugate(Lid[b]).theta_series_vector(prec + 1)]

for D, (t, n) in active.items():
    h = QuadraticField(D).class_number()
    cells = sorted(emb[D])
    ecount = {i: emb[D][i] for i in cells}
    # number of embedding classes per cell: elements x with trd = t, nrd = n, modulo conjugation by O^x (center +-1 acts trivially)
    ncls = {i: QQ(2 * emb[D][i]) / units[i] for i in cells}
    say('D = %d (h = %d, (D/p) = %d): cells %s, elements per cell %s, units %s, embedding classes 2m/u %s, total %s (expect 2h(1 - (D/p))/2 = %s)' % (
        D, h, kronecker_symbol(D, p), cells, [ecount[i] for i in cells], [units[i] for i in cells], [ncls[i] for i in cells],
        sum(ncls.values()), h * (1 - kronecker_symbol(D, p))))
    W = p // abs(D)
    NT = min(max(2 * W + 40, 120), 4000)
    pairs = sorted(set((max(a, b), min(a, b)) for a in cells for b in cells))
    th = {}
    for (args, kw), val in theta_pair([(a, b, NT) for (a, b) in pairs]):
        th[(args[0], args[1])] = val
    M = lambda a, b, m: th[(max(a, b), min(a, b))][m]
    # rows: if the cells are h distinct classes, label by Cl(D) (any bijection is affine for Cl = 1, Z/2, (Z/2)^2)
    rec = {'h': int(h), 'cells': cells, 'elements_per_cell': [int(ecount[i]) for i in cells],
           'units': [int(units[i]) for i in cells], 'embedding_classes': [str(ncls[i]) for i in cells],
           'window p//|D|': int(W), 'NT': int(NT)}
    if len(cells) != h:
        rec['note'] = 'number of cells %d != h = %d: rows not labelled' % (len(cells), h)
        say(rec['note'])
        out['D'][str(D)] = rec
        continue
    if h == 1:
        chars = [[1]]
    elif h == 2:
        chars = [[1, 1], [1, -1]]
    else:
        labels = [(0, 0), (1, 0), (0, 1), (1, 1)]
        chars = [[(-1) ** (i * l[0] + j * l[1]) for l in labels] for (i, j) in [(0, 0), (1, 0), (0, 1), (1, 1)]]
    # genus factorizations
    prs = []
    for d1 in [1] + [s * d for d in divisors(abs(D)) for s in (1, -1)]:
        if D % d1 == 0:
            d2 = D // d1
            ok = lambda d: d == 1 or (d != 0 and fundamental_discriminant(d) == d)
            if ok(d1) and ok(d2) and tuple(sorted((d1, d2))) not in prs:
                prs.append(tuple(sorted((d1, d2))))
    acoef = {pr: [0] + [sum(kronecker_symbol(pr[0], dd) * kronecker_symbol(pr[1], m // dd) for dd in divisors(m)) for m in range(1, NT + 1)] for pr in prs}
    rows = []
    S = {}
    for ci, ch in enumerate(chars):
        S[ci] = [sum(ch[a] * ch[b] * M(cells[a], cells[b], m) for a in range(h) for b in range(h)) for m in range(NT + 1)]
    for ci, ch in enumerate(chars):
        Sv = S[ci]
        C = Sv[1]
        match = None
        for pr in prs:
            first_fail = next((m for m in range(1, NT + 1) if Sv[m] != C * acoef[pr][m]), None)
            if first_fail is None or first_fail > 1:
                if match is None or (first_fail or NT + 1) > (match[1] or NT + 1):
                    match = (pr, first_fail)
        cross = []
        for cj, chj in enumerate(chars):
            if cj != ci:
                Sx = [sum(ch[a] * chj[b] * M(cells[a], cells[b], m) for a in range(h) for b in range(h)) for m in range(NT + 1)]
                cross.append(next((m for m in range(1, NT + 1) if Sx[m] != 0), None))
        row = {'chi_on_cells': ch, 'S(1) = C': int(C), 'S(0)': int(Sv[0]), 'matched L(chi_d1)L(chi_d2)': list(match[0]) if match else None,
               'first n with S(n) != C a(n)': match[1] if match else None, 'first nonzero cross pairing (per other char)': cross,
               'S(n), n<=60': [int(x) for x in Sv[:61]]}
        rows.append(row)
        say('  D=%d chi=%s: C = S(1) = %d (= #units x h? units %s, h %d), matches %s exactly for n < %s (window p/|D| = %.1f); cross pairings first nonzero at %s' % (
            D, ch, C, [units[i] for i in cells], h, match[0] if match else None, match[1] if match else None, p / abs(D), cross))
    rec['rows'] = rows
    out['D'][str(D)] = rec
json.dump(out, open(os.path.join(HERE, 'pent_brandt_%d.json' % p), 'w'), indent=1, default=str)
say('wrote pent_brandt_%d.json' % p)
