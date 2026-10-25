"""
149_golden_block_winding.sage
Carrier-winding instrument: does the Fricke involution W = hecke_matrix(p)
mix the two golden eigenvectors of B2 = hecke_matrix(2), or does it act
as a pure sign on each?  For each golden prime p in
{23, 67, 107, 167, 191, 199, 251, 383, 461, 499} (golden = ker(B2^2+B2-I)
nonzero on BrandtModule(p)'s hecke_matrix(2) -- verified fresh per prime,
skipped honestly if empty):
  1. B = BrandtModule(p); B2 = hecke_matrix(2); W = hecke_matrix(p).
  2. Golden block V = ker(B2^2+B2-I) over QQ (dim = 2*multiplicity).
  3. Base-change to K = QQ(sqrt5). Restriction C_B2 of B2 to V (in the
     V-coordinate basis) satisfies C_B2^2+C_B2-I=0 exactly, hence splits
     into eigenspaces E+ (eigenvalue (-1+sqrt5)/2) and E- (eigenvalue
     (-1-sqrt5)/2), each of dimension = multiplicity. P = [basis(E+) |
     basis(E-)] is the eigenbasis change matrix.
  4. C_W = restriction of W to V (V-coordinate basis, exact over QQ);
     M = P^-1 * C_W * P is W|_V expressed in the eigenbasis, entries
     recorded exactly over K. Classified as diagonal (E+/E- blocks
     zero cross terms), anti-diagonal (diagonal blocks zero), or mixed.
  5. Galois conjugation sigma: sqrt5 -> -sqrt5 applied entrywise to M
     (M^sigma), and whether M^sigma == M (i.e. M is already defined
     over QQ) recorded.
Registered predictions (checks dict, before any run):
  P-149a: W preserves the golden block at every golden prime
          (Vcols*C_W == W*Vcols exactly).
  P-149b: W|_V in the eigenbasis is EXACTLY diagonal or exactly
          anti-diagonal at every prime -- no mixed angles.
  P-149c: the diagonal/anti-diagonal (and +I/-I sign) pattern across
          primes matches the 138 parity split: {23,67,199} one class,
          {107,167,191,251,383,461,499} the other.
MacBook rules: hecke_matrix(p) only for p<=499 (all here qualify),
@parallel(ncpus=7), ascending order, exact QQ / K=QQ(sqrt5) arithmetic
throughout, atomic per-prime cells in _out/149_cells/ (tmp+os.replace),
resumable; summary assembled from cells only. Date 2026-07-03.
"""
from sage.all import (BrandtModule, Matrix, QQ, QuadraticField,
                      identity_matrix, vector, parallel)
import json, os, time

T0 = time.time()
try:
    BASE = os.path.dirname(os.path.abspath(__file__))
except NameError:
    BASE = os.getcwd()
OUTDIR = os.path.join(BASE, "_out")
CELLS = os.path.join(OUTDIR, "149_cells")
os.makedirs(CELLS, exist_ok=True)

GOLDEN = [23, 67, 107, 167, 191, 199, 251, 383, 461, 499]
PARITY_PLUS = {23, 67, 199}
PARITY_MINUS = {107, 167, 191, 251, 383, 461, 499}


def cell_path(p):
    return os.path.join(CELLS, "p%d.json" % p)


def save_cell(p, rec):
    tmp = cell_path(p) + ".tmp"
    with open(tmp, "w") as f:
        json.dump(rec, f, default=str)
    os.replace(tmp, cell_path(p))


@parallel(ncpus=7)
def analyze(p):
    K = QuadraticField(5, 's5')
    s5 = K.gen()
    lam_plus = (-1 + s5) / 2
    lam_minus = (-1 - s5) / 2
    sigma = K.hom([-s5])

    B = BrandtModule(p)
    n = B.dimension()
    B2 = B.hecke_matrix(2).change_ring(QQ)
    W = B.hecke_matrix(p).change_ring(QQ)
    I_n = identity_matrix(QQ, n)

    rec = {'p': int(p), 'n_classes': int(n),
           'lam_plus': str(lam_plus), 'lam_minus': str(lam_minus)}
    rec['W_is_involution'] = bool(W * W == I_n)
    rec['W_commutes_B2'] = bool(W * B2 == B2 * W)

    # golden block, verified fresh
    Vspace = (B2 * B2 + B2 - I_n).right_kernel()
    dimK = Vspace.dimension()
    rec['golden_block_dim'] = int(dimK)
    if dimK == 0:
        rec['skip'] = 'empty golden block'
        return rec
    mult = dimK // 2
    rec['multiplicity'] = int(mult)

    Vb = Vspace.basis_matrix()          # dimK x n rows = basis
    Vcols = Vb.transpose()              # n x dimK columns = basis vectors

    # restriction of B2 to V (V-coordinates), exact over QQ
    B2V = B2 * Vcols
    C_B2 = Vcols.solve_right(B2V)
    rec['C_B2_satisfies_golden_eq'] = bool(
        C_B2 * C_B2 + C_B2 - identity_matrix(QQ, dimK) == 0)

    # restriction of W to V (V-coordinates), exact over QQ
    WV = W * Vcols
    C_W = Vcols.solve_right(WV)
    rec['W_preserves_block'] = bool(Vcols * C_W == WV)   # P-149a per-prime
    rec['C_W_is_involution'] = bool(
        C_W * C_W == identity_matrix(QQ, dimK))

    # base-change to K = QQ(sqrt5), split into B2-eigenspaces
    C_B2_K = C_B2.change_ring(K)
    C_W_K = C_W.change_ring(K)
    I_K = identity_matrix(K, dimK)

    Eplus = (C_B2_K - lam_plus * I_K).right_kernel()
    Eminus = (C_B2_K - lam_minus * I_K).right_kernel()
    rec['dim_Eplus'] = int(Eplus.dimension())
    rec['dim_Eminus'] = int(Eminus.dimension())
    rec['eigenspace_split_ok'] = bool(
        Eplus.dimension() == mult and Eminus.dimension() == mult)

    Pplus = Eplus.basis_matrix().transpose()    # dimK x mult
    Pminus = Eminus.basis_matrix().transpose()  # dimK x mult
    P = Pplus.augment(Pminus)                   # dimK x dimK eigenbasis
    rec['P_invertible'] = bool(P.is_invertible())
    if not rec['P_invertible']:
        rec['skip'] = 'eigenbasis change matrix singular'
        return rec

    Pinv = P.inverse()
    M = Pinv * C_W_K * P   # W|_V in the eigenbasis, exact over K
    rec['M_entries'] = [[str(M[i, j]) for j in range(dimK)]
                        for i in range(dimK)]

    Mpp = M.submatrix(0, 0, mult, mult)
    Mpm = M.submatrix(0, mult, mult, mult)
    Mmp = M.submatrix(mult, 0, mult, mult)
    Mmm = M.submatrix(mult, mult, mult, mult)
    off_zero = bool(Mpm.is_zero() and Mmp.is_zero())
    diag_zero = bool(Mpp.is_zero() and Mmm.is_zero())
    rec['off_diag_zero'] = off_zero
    rec['diag_zero'] = diag_zero
    if off_zero and not diag_zero:
        rec['pattern'] = 'diagonal'
    elif diag_zero and not off_zero:
        rec['pattern'] = 'anti-diagonal'
    else:
        rec['pattern'] = 'mixed'

    Im = identity_matrix(K, mult)
    rec['Mpp_is_plus_I'] = bool(Mpp == Im)
    rec['Mpp_is_minus_I'] = bool(Mpp == -Im)
    rec['Mmm_is_plus_I'] = bool(Mmm == Im)
    rec['Mmm_is_minus_I'] = bool(Mmm == -Im)
    if rec['Mpp_is_plus_I'] and rec['Mmm_is_plus_I']:
        rec['scalar_sign'] = '+1'
    elif rec['Mpp_is_minus_I'] and rec['Mmm_is_minus_I']:
        rec['scalar_sign'] = '-1'
    else:
        rec['scalar_sign'] = None

    # Galois conjugation sqrt5 -> -sqrt5 applied entrywise to M
    M_sigma = M.apply_map(sigma)
    rec['M_sigma_entries'] = [[str(M_sigma[i, j]) for j in range(dimK)]
                              for i in range(dimK)]
    rec['M_galois_invariant'] = bool(M_sigma == M)

    return rec


todo = [int(p) for p in GOLDEN if not os.path.exists(cell_path(int(p)))]
print("cells present: %d/%d ; to compute: %s"
      % (len(GOLDEN) - len(todo), len(GOLDEN), todo), flush=True)

for (args, kwds), rec in analyze(todo):
    p = int(args[0])
    if isinstance(rec, str):
        save_cell(p, {'p': p, 'error': rec[:400]})
        print("  p=%d ERROR %s" % (p, rec[:200]), flush=True)
        continue
    save_cell(p, rec)
    if 'skip' in rec:
        print("  p=%-4d SKIP %s" % (p, rec['skip']), flush=True)
    else:
        print("  p=%-4d n=%-3d gdim=%s mult=%s pattern=%-13s sign=%s "
              "preserves=%s galois_inv=%s"
              % (p, rec['n_classes'], rec['golden_block_dim'],
                 rec['multiplicity'], rec['pattern'], rec['scalar_sign'],
                 rec['W_preserves_block'], rec['M_galois_invariant']),
              flush=True)

cells = []
for q in GOLDEN:
    pth = cell_path(int(q))
    if os.path.exists(pth):
        with open(pth) as f:
            cells.append(json.load(f))

live = [c for c in cells if 'error' not in c and 'skip' not in c]
checks = {}
checks['P-149a W preserves the golden block at every golden prime'] = bool(
    live and all(c.get('W_preserves_block') for c in live))
checks['P-149b W|_V exactly diagonal or exactly anti-diagonal '
       '(no mixed angles)'] = bool(
    live and all(c.get('pattern') in ('diagonal', 'anti-diagonal')
                 for c in live))


def expected_class(p):
    if p in PARITY_PLUS:
        return '+1'
    if p in PARITY_MINUS:
        return '-1'
    return None


checks['P-149c pattern matches 138 parity split '
       '({23,67,199} vs {107,167,191,251,383,461,499})'] = bool(
    live and all(c.get('pattern') == 'diagonal'
                 and c.get('scalar_sign') == expected_class(c['p'])
                 for c in live))

data = {'per_level': cells,
        'runtime_seconds': float(time.time() - T0)}
print("=" * 78)
nfail = 0
for k, v in checks.items():
    print("  [%s] %s" % ("PASS" if v else "FAIL", k))
    nfail += 0 if v else 1
print("  %d/%d checks  (%.0fs)" % (len(checks) - nfail, len(checks),
                                   data['runtime_seconds']))
with open(os.path.join(OUTDIR, "149_golden_block_winding.json"),
          "w") as f:
    json.dump({"checks": {c_: bool(v) for c_, v in checks.items()},
               "data": data,
               "params": {"golden": GOLDEN,
                          "parity_plus": sorted(PARITY_PLUS),
                          "parity_minus": sorted(PARITY_MINUS),
                          "ncpus": 7}}, f, indent=2, default=str)
print("saved -> _out/149_golden_block_winding.json")
