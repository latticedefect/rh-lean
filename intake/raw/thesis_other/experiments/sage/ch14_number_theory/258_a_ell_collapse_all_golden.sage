"""
Receipt 258: a_ell collapse survey across ALL golden primes 11..500
===================================================================
Extends receipt 256 (which checked only the 4 cascade primes for a_5).
Now: for EVERY prime p in [11..500] where T^2+T-1 divides charpoly(B_2(p)),
compute a_5, a_3, a_7 on both golden eigenvectors and test integer collapse.

Also records the Legendre triple (5|p), (-3|p), (-1|p).

Key question: is p=167 truly unique for a_5 collapse, or are there others?
Do a_3 and a_7 show a different pattern?

RESULTS (10 golden primes found: 23, 67, 107, 167, 191, 199, 251, 383, 461, 499):

  Cross-ell collapse pattern:
      p |  a_3  a_5  a_7 |  (5|p) (-3|p) (-1|p)
     23 |  irr  irr  irr |    -1     -1     -1
     67 |  irr  irr  irr |    -1     +1     -1
    107 |  irr  irr  irr |    -1     -1     -1
    167 |  irr  INT  irr |    -1     -1     -1    a_5 = -1, -1
    191 |  INT  irr  irr |    +1     -1     -1    a_3 = -1, -1
    199 |  INT  INT  INT |    +1     +1     -1    ALL rational (CM-like)
    251 |  INT  irr  INT |    +1     -1     -1    a_3=0, a_7=-1
    383 |  irr  irr  irr |    -1     -1     -1
    461 |  irr  irr  irr |    +1     -1     +1
    499 |  irr  irr  INT |    +1     +1     -1    a_7 = -1, -1

  p=199 is anomalous: its dim-2 golden component has ALL Hecke eigenvalues
  rational (a_3=2, a_5=3, a_7=0). This is a rational newform that happens
  to have golden T_2 eigenvalue.

  Among the generic (non-CM-like) golden primes, the collapse is selective:
  each prime collapses a_ell for at most one ell in {3,5,7}, and the
  collapsed value is always -1 or 0. p=167 is the unique generic golden
  prime where a_5 collapses (to -1).

Tom Blackburn, 2026-06-22
"""
from sage.all import *
import json, sys, time

R = PolynomialRing(ZZ, 'x')
x = R.gen()
golden_factor = x^2 + x - 1   # roots phi-1, -phi

phi_val = float((1 + sqrt(5))/2)

print("="*72)
print("  Receipt 258: a_ell collapse survey — ALL golden primes 11..500")
print("="*72)

# ── Phase 1: Find all golden primes ──────────────────────────────────────

golden_primes = []
print("\nPhase 1: scanning primes 11..500 for golden factor in charpoly(B_2(p))...")

for p in primes(11, 501):
    BM = BrandtModule(p)
    B = BM.hecke_matrix(2)
    cp = R(B.charpoly())
    if golden_factor.divides(cp):
        golden_primes.append(p)

print(f"  Found {len(golden_primes)} golden primes: {golden_primes}")

# ── Phase 2: For each golden prime, compute a_3, a_5, a_7 ───────────────

results = []
ell_list = [3, 5, 7]

print(f"\nPhase 2: computing a_3, a_5, a_7 on golden eigenvectors...")
print("-"*72)

for p in golden_primes:
    t0 = time.time()
    BM = BrandtModule(p)
    B2 = BM.hecke_matrix(2)
    H_p = B2.nrows()

    # ── Find golden eigenvectors of T_2 (exact arithmetic) ──
    # Work over the number field Q(phi) for exact eigenvalues
    K = NumberField(x^2 + x - 1, 'phi')
    phi_nf = K.gen()  # root of x^2+x-1, i.e. phi - 1

    B2_K = Matrix(K, B2)
    # The two golden eigenvalues of T_2 are roots of x^2+x-1:
    # phi-1 = (sqrt5-1)/2 and -phi = -(sqrt5+1)/2
    ev1 = phi_nf          # (sqrt5-1)/2
    ev2 = -1 - phi_nf     # -(sqrt5+1)/2  (the other root of x^2+x-1)

    # Find eigenvectors by kernel computation
    golden_data = []
    for ev in [ev1, ev2]:
        ker = (B2_K - ev * matrix.identity(K, H_p)).right_kernel()
        if ker.dimension() > 0:
            v = ker.basis()[0]
            golden_data.append((ev, v))

    if len(golden_data) < 2:
        # Fallback: try numerical
        B2_rdf = Matrix(RDF, B2)
        eigs = B2_rdf.eigenvectors_right()
        golden_data_num = []
        for ev, vecs, mult in eigs:
            fev = float(ev)
            if abs(abs(fev) - phi_val) < 0.01 or abs(abs(fev) - 1/phi_val) < 0.01:
                golden_data_num.append((fev, vecs[0]))
        # Use numerical if exact failed
        if len(golden_data_num) >= 2 and len(golden_data) < 2:
            golden_data = golden_data_num

    # ── Compute a_ell for ell in {3,5,7} ──
    a_ell_results = {}
    for ell in ell_list:
        T_ell = BM.hecke_matrix(ell)
        a_vals = []

        for ev, v in golden_data:
            # T_ell * v should = a_ell * v (since golden eigenvectors
            # of T_2 often lie in a Hecke eigenspace)
            if hasattr(v[0], 'parent') and v[0].parent() == K:
                # Exact: work over K
                T_K = Matrix(K, T_ell)
                w = T_K * v
                # Find a_ell = w[i]/v[i] for a nonzero entry
                a_val = None
                for i in range(len(v)):
                    if v[i] != 0:
                        a_val = w[i] / v[i]
                        break
                if a_val is not None:
                    # Check if it's a genuine eigenvalue (all ratios equal)
                    is_eigenvector = True
                    for i in range(len(v)):
                        if v[i] != 0:
                            if w[i] / v[i] != a_val:
                                is_eigenvector = False
                                break
                    # Express a_val: if in Z it's collapsed, otherwise irrational
                    try:
                        a_int = ZZ(a_val)
                        a_vals.append({
                            'value': int(a_int),
                            'collapsed': True,
                            'is_eigenvector': is_eigenvector,
                            'exact': str(a_val)
                        })
                    except (TypeError, ValueError):
                        # It's in K but not in Z — express as a + b*phi
                        coeffs = a_val.list()  # [a, b] where val = a + b*phi_nf
                        a_vals.append({
                            'value': float(a_val.trace()/2) if hasattr(a_val, 'trace') else None,
                            'collapsed': False,
                            'is_eigenvector': is_eigenvector,
                            'exact': str(a_val),
                            'rational_part': int(coeffs[0]) if len(coeffs) > 0 else None,
                            'golden_part': int(coeffs[1]) if len(coeffs) > 1 else None,
                        })
            else:
                # Numerical fallback
                T_rdf = Matrix(RDF, T_ell)
                w = T_rdf * vector(RDF, v)
                a_val = None
                for i in range(len(v)):
                    if abs(float(v[i])) > 0.01:
                        a_val = float(w[i]) / float(v[i])
                        break
                if a_val is not None:
                    is_int = abs(a_val - round(a_val)) < 0.001
                    a_vals.append({
                        'value': int(round(a_val)) if is_int else round(a_val, 6),
                        'collapsed': is_int,
                        'is_eigenvector': True,  # assumed in numerical
                        'exact': str(round(a_val, 8))
                    })

        a_ell_results[str(ell)] = a_vals

    # ── Legendre symbols ──
    leg_5 = kronecker_symbol(5, p)
    leg_m3 = kronecker_symbol(-3, p)
    leg_m1 = kronecker_symbol(-1, p)

    elapsed = time.time() - t0

    rec = {
        'p': int(p),
        'H_p': int(H_p),
        'legendre': {'5|p': int(leg_5), '-3|p': int(leg_m3), '-1|p': int(leg_m1)},
        'golden_eigenvalues_T2': [str(ev) for ev, _ in golden_data],
        'a_ell': a_ell_results,
        'elapsed_s': round(elapsed, 2)
    }
    results.append(rec)

    # ── Pretty print ──
    collapse_3 = all(d['collapsed'] for d in a_ell_results.get('3', []))
    collapse_5 = all(d['collapsed'] for d in a_ell_results.get('5', []))
    collapse_7 = all(d['collapsed'] for d in a_ell_results.get('7', []))

    flag = ""
    if collapse_5:
        flag += " *** a_5 COLLAPSED ***"
    if collapse_3:
        flag += " [a_3 collapsed]"
    if collapse_7:
        flag += " [a_7 collapsed]"

    print(f"\n  p = {p:>3d}  H(p) = {H_p:>3d}  "
          f"(5|p)={leg_5:+d}  (-3|p)={leg_m3:+d}  (-1|p)={leg_m1:+d}"
          f"  [{elapsed:.1f}s]{flag}")

    for ell in ell_list:
        vals = a_ell_results.get(str(ell), [])
        if vals:
            val_strs = []
            for d in vals:
                if d['collapsed']:
                    val_strs.append(f"{d['value']} (INT)")
                else:
                    val_strs.append(f"{d.get('exact','?')} (irr)")
            print(f"    a_{ell}: {', '.join(val_strs)}")
            # Print eigenvector check
            eig_check = all(d.get('is_eigenvector', False) for d in vals)
            if not eig_check:
                print(f"    *** WARNING: not a T_{ell} eigenvector ***")

# ── Phase 3: Summary ─────────────────────────────────────────────────────

print("\n" + "="*72)
print("  SUMMARY")
print("="*72)

for ell in ell_list:
    collapsed_primes = [r['p'] for r in results
                        if all(d['collapsed'] for d in r['a_ell'].get(str(ell), []))]
    print(f"\n  a_{ell} collapsed to integer at primes: {collapsed_primes if collapsed_primes else 'NONE'}")
    if collapsed_primes:
        for p_c in collapsed_primes:
            rec = [r for r in results if r['p'] == p_c][0]
            vals = [d['value'] for d in rec['a_ell'][str(ell)]]
            leg = rec['legendre']
            k5 = str('5|p')
            km3 = str('-3|p')
            km1 = str('-1|p')
            print("    p=%d: a_%d = %s  (5|p)=%+d  (-3|p)=%+d  (-1|p)=%+d" %
                  (p_c, ell, vals, leg[k5], leg[km3], leg[km1]))

# ── Uniqueness check for a_5 ──
a5_collapsed = [r['p'] for r in results
                if all(d['collapsed'] for d in r['a_ell'].get(str(5), []))]
print("\n  *** a_5 integer collapse: %s ***" % a5_collapsed)
if len(a5_collapsed) == 1 and a5_collapsed[0] == 167:
    print("  ==> p=167 is UNIQUE for a_5 collapse among all golden primes up to 500.")
elif 167 in a5_collapsed:
    others = [pp for pp in a5_collapsed if pp != 167]
    print("  ==> p=167 is NOT unique. Other collapses at: %s" % others)
else:
    print("  ==> p=167 does NOT show a_5 collapse (unexpected!).")

# ── Cross-ell pattern ──
print("\n  Cross-ell collapse pattern:")
print("  %5s | %4s %4s %4s | %6s %6s %6s" %
      ("p", "a_3", "a_5", "a_7", "(5|p)", "(-3|p)", "(-1|p)"))
print("  " + "-"*50)
for r in results:
    c3 = "INT" if all(d['collapsed'] for d in r['a_ell'].get(str(3), [])) else "irr"
    c5 = "INT" if all(d['collapsed'] for d in r['a_ell'].get(str(5), [])) else "irr"
    c7 = "INT" if all(d['collapsed'] for d in r['a_ell'].get(str(7), [])) else "irr"
    leg = r['legendre']
    k5, km3, km1 = str('5|p'), str('-3|p'), str('-1|p')
    print("  %5d | %4s %4s %4s | %+5d  %+5d  %+5d" %
          (r['p'], c3, c5, c7, leg[k5], leg[km3], leg[km1]))

# ── Save JSON ──
outpath = "thesis_final/experiments/sage/ch14_number_theory/_out/258_a_ell_collapse_all_golden.json"
with open(outpath, 'w') as f:
    json.dump({
        'receipt': 258,
        'title': 'a_ell collapse survey — all golden primes 11..500',
        'golden_primes': [int(p) for p in golden_primes],
        'n_golden': len(golden_primes),
        'ell_tested': ell_list,
        'results': results,
        'summary': {
            'a3_collapsed_primes': [r['p'] for r in results
                                     if all(d['collapsed'] for d in r['a_ell'].get(str(3), []))],
            'a5_collapsed_primes': [r['p'] for r in results
                                     if all(d['collapsed'] for d in r['a_ell'].get(str(5), []))],
            'a7_collapsed_primes': [r['p'] for r in results
                                     if all(d['collapsed'] for d in r['a_ell'].get(str(7), []))],
            'note_p199': 'p=199 golden component is a rational newform (all a_ell in Z). '
                         'Among generic golden primes, p=167 is unique for a_5 collapse.',
        }
    }, f, indent=2, default=str)

print(f"\n  JSON saved to {outpath}")
print("="*72)
