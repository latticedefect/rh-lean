# Step 2/3: right ideal classes of O by (2)-neighbours, Eichler weights, mass check; Brandt matrices B(P).
# Usage (repo root):
#   sage -python compute/sage/icosian_167/ic_classes.py classes <data_dir>
#   sage -python compute/sage/icosian_167/ic_classes.py brandt <data_dir> <name> <x> <y> <ell> <inert 0/1>   (pi_P = x + y*phi)
import sys, os, json, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from ic_core import *
from sage.all import QQ, ZZ, matrix, vector

TINV = 40   # invariant bound: Tr(nrd(x)/nu) <= 40


def load_O(D):
    d = json.load(open(os.path.join(D, 'build.json')))
    return Ideal(matrix(QQ, [[QQ(x) for x in r] for r in d['O_basis_rows']]), 1)


def ideal_to_json(I):
    den = I.M.denominator()
    return {'den': int(den), 'M': [[int(x) for x in r] for r in (den * I.M).rows()], 'nu': [str(x) for x in kco(I.nu)]}


def ideal_from_json(r):
    M = matrix(QQ, r['M']) / r['den']
    x, y = [QQ(t) for t in r['nu']]
    return Ideal(M, x + y * phi)


class Identifier:
    def __init__(self):
        self.classes = []; self.invs = []; self.bucket = {}; self.ntests = 0

    def find(self, J, inv=None):
        inv = invariant(J, TINV) if inv is None else inv
        for c in self.bucket.get(inv, []):
            self.ntests += 1
            if equivalent(self.classes[c], J):
                return c, inv
        return None, inv

    def add(self, J, inv):
        self.classes.append(J); self.invs.append(inv); self.bucket.setdefault(inv, []).append(len(self.classes) - 1)
        return len(self.classes) - 1


def run_classes(D):
    t0 = time.time()
    O = load_O(D)
    P2 = PrimeData(O, 2, 2, True)
    idf = Identifier()
    idf.add(O, invariant(O, TINV))
    rows = []
    i = 0
    while i < len(idf.classes):
        I = idf.classes[i]
        row = {}
        for J in neighbours(I, P2):
            assert abs(J.M.det() / I.M.det()) == 16 and is_sub(J.M, I.M)
            c, inv = idf.find(J)
            if c is None:
                c = idf.add(J, inv)
            row[c] = row.get(c, 0) + 1
        rows.append(row)
        i += 1
        if i % 50 == 0:
            print(f'{i} done, {len(idf.classes)} classes, {idf.ntests} tests, {time.time() - t0:.1f}s', flush=True)
    h = len(idf.classes)
    units = [left_order_units(I) for I in idf.classes]          # #O_l(I)^1 (reduced norm 1), = 2 e_i
    e = [u // 2 for u in units]
    mass = sum(QQ(1) / x for x in e)
    mass_formula = QQ(1) / 60 * (167 ** 2 + 1)
    B = [[rows[a].get(b, 0) for b in range(h)] for a in range(h)]
    nb = {}
    for v in idf.invs:
        nb[len(idf.bucket[v])] = nb.get(len(idf.bucket[v]), 0) + 1
    from collections import Counter
    res = {'h': h, 'e': e, 'unit_group_orders_Ol1': units, 'e_distribution': {str(k): v for k, v in sorted(Counter(e).items())},
           'mass': str(mass), 'mass_formula': str(mass_formula), 'mass_ok': bool(mass == mass_formula),
           'invariant_T': TINV, 'bucket_size_hist_by_class': {str(k): v for k, v in sorted(nb.items())},
           'exact_tests': idf.ntests, 'secs': round(time.time() - t0, 1)}
    json.dump(res, open(os.path.join(D, 'classes_summary.json'), 'w'), indent=1)
    json.dump({'classes': [ideal_to_json(I) for I in idf.classes], 'e': e,
               'invariants': [[[list(k), c] for k, c in v] for v in idf.invs]}, open(os.path.join(D, 'classes.json'), 'w'))
    json.dump({'prime': '2', 'pi': ['2', '0'], 'norm': 4, 'h': h,
               'B_sparse_rows': [[[j, v] for j, v in enumerate(r) if v] for r in B]}, open(os.path.join(D, 'B_2.json'), 'w'))
    print(json.dumps({k: v for k, v in res.items() if k not in ('e', 'unit_group_orders_Ol1')}, indent=1))


def run_brandt(D, name, x, y, ell, inert):
    t0 = time.time()
    O = load_O(D)
    dat = json.load(open(os.path.join(D, 'classes.json')))
    idf = Identifier()
    for r, inv in zip(dat['classes'], dat['invariants']):
        idf.add(ideal_from_json(r), tuple((tuple(k), c) for k, c in inv))
    h = len(idf.classes)
    piP = QQ(x) + QQ(y) * phi
    assert all(s > 0 for s in K(piP).complex_embeddings())
    Pd = PrimeData(O, piP, ell, inert)
    B = []
    for i, I in enumerate(idf.classes):
        row = [0] * h
        for J in neighbours(I, Pd):
            c, inv = idf.find(J)
            assert c is not None, 'neighbour outside the closed class set'
            row[c] += 1
        B.append([[j, v] for j, v in enumerate(row) if v])
    json.dump({'prime': name, 'pi': [str(x), str(y)], 'norm': Pd.norm, 'h': h, 'B_sparse_rows': B, 'exact_tests': idf.ntests,
               'secs': round(time.time() - t0, 1)}, open(os.path.join(D, f'B_{name}.json'), 'w'))
    print(name, 'norm', Pd.norm, 'h', h, 'tests', idf.ntests, f'{time.time() - t0:.1f}s', flush=True)


if __name__ == '__main__':
    if sys.argv[1] == 'classes':
        run_classes(sys.argv[2])
    else:
        run_brandt(sys.argv[2], sys.argv[3], sys.argv[4], sys.argv[5], int(sys.argv[6]), sys.argv[7] == '1')
