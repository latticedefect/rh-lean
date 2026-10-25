"""
193_golden_prime_rules_pass1.sage
Pass 1 at pulling numerical rules out of the golden-prime census (128-131).
Two parts:
  (A) EXTEND the census from 3601 to 6000 (resumable cells, same pattern
      as 131), so the pattern tests below run on the largest available
      base [23, 6000].
  (B) On the FULL assembled census [23, 6000]: gap statistics on the
      golden-prime sequence (mean, std, coefficient of variation) vs the
      same statistic on ALL primes in range (a non-golden control, no
      simulation needed); residue-class counts mod {4,5,8,12,20,24} for
      golden vs all-scanned; multiplicity histogram vs range; h(-p) for
      golden primes vs a size-matched sample of non-golden primes
      (mean/median of h(-p)/sqrt(p)).
Data only. Date 2026-07-09.
"""
from sage.all import (BrandtModule, QQ, ZZ, RR, PolynomialRing, primes,
                      QuadraticField, parallel, mean, variance, sqrt)
import json, os, time

T0 = time.time()
try:
    BASE = os.path.dirname(os.path.abspath(__file__))
except NameError:
    BASE = os.getcwd()
OUTDIR = os.path.join(BASE, "_out")
CELLS = os.path.join(OUTDIR, "193_cells")
os.makedirs(CELLS, exist_ok=True)

R = PolynomialRing(QQ, 'x')
x = R.gen()
GOLD = x ** 2 + x - 1

# ---------------------------------------------------------------------
# (A) extend census 3601 -> 6000, resumable
# ---------------------------------------------------------------------
PMIN, PMAX = 3607, 6000


def cell_path(p):
    return os.path.join(CELLS, "p%d.json" % p)


def save_cell(p, rec):
    tmp = cell_path(p) + ".tmp"
    with open(tmp, "w") as f:
        json.dump(rec, f, default=str)
    os.replace(tmp, cell_path(p))


@parallel(ncpus=6)
def golden_check(p):
    B = BrandtModule(p)
    cp = R(B.hecke_matrix(2).charpoly())
    mult = 0
    q = cp
    while (q % GOLD) == 0:
        mult += 1
        q = q // GOLD
    rec = {'p': int(p), 'H': int(B.dimension()), 'gold_multiplicity': int(mult)}
    if mult > 0:
        rec['h_minus_p'] = int(QuadraticField(-p, 'a').class_number())
        rec['mod4'] = int(p % 4)
        rec['mod5'] = int(p % 5)
        rec['mod8'] = int(p % 8)
        rec['mod12'] = int(p % 12)
        rec['mod20'] = int(p % 20)
        rec['mod24'] = int(p % 24)
        rec['factor_degrees'] = sorted(
            int(R(f).degree()) for f, m in cp.factor() for _ in range(m))
    return rec


todo = [int(p) for p in primes(PMIN, PMAX + 1)
        if not os.path.exists(cell_path(int(p)))]
print("193 extension: cells present=%d ; to compute=%d"
      % (len([f for f in os.listdir(CELLS) if f.endswith('.json')]),
         len(todo)), flush=True)

for (args, kwds), rec in golden_check(todo):
    p = int(args[0])
    if isinstance(rec, str):
        save_cell(p, {'p': p, 'error': rec})
        print("  p=%d ERROR %s" % (p, rec[:80]), flush=True)
        continue
    save_cell(p, rec)
    if rec['gold_multiplicity'] > 0:
        print("  GOLDEN p=%-5d H=%-4d h=%-4s mult=%d"
              % (p, rec['H'], rec.get('h_minus_p'), rec['gold_multiplicity']),
              flush=True)

ext_cells = []
for fn in sorted(os.listdir(CELLS)):
    if fn.endswith('.json'):
        with open(os.path.join(CELLS, fn)) as f:
            ext_cells.append(json.load(f))

print("extension done: %d cells, %.0fs" % (len(ext_cells), time.time() - T0),
      flush=True)

# ---------------------------------------------------------------------
# (B) assemble the FULL census [23, 6000] from receipts 129/130 + 193
# ---------------------------------------------------------------------
prior = []
for fn in ["129_golden_prime_census.json", "130_golden_census_extended.json",
           "131_deep_golden_census.json"]:
    with open(os.path.join(OUTDIR, fn)) as f:
        d = json.load(f)['data']
        prior.extend(d['golden'])

golden_all = sorted(prior + [c for c in ext_cells if c.get('gold_multiplicity', 0) > 0],
                     key=lambda c: c['p'])
golden_ps = [g['p'] for g in golden_all]

all_primes_scanned = [int(p) for p in primes(23, PMAX + 1)]
nongolden_ps = [p for p in all_primes_scanned if p not in set(golden_ps)]

print("=" * 78, flush=True)
print("FULL CENSUS [23, %d]: %d golden / %d scanned" %
      (PMAX, len(golden_ps), len(all_primes_scanned)), flush=True)

# --- gap statistics: golden-prime gaps vs all-prime gaps in same range ---
def gap_stats(seq):
    gaps = [seq[i + 1] - seq[i] for i in range(len(seq) - 1)]
    m = float(mean(gaps))
    s = float(sqrt(variance(gaps)))
    return {'n_gaps': len(gaps), 'mean': m, 'std': s,
            'cv': (s / m if m > 0 else None), 'gaps': gaps}

golden_gap_stats = gap_stats(golden_ps)
allprime_gap_stats = gap_stats(all_primes_scanned)
print("golden-prime gaps: mean=%.2f std=%.2f CV=%.3f (n=%d)"
      % (golden_gap_stats['mean'], golden_gap_stats['std'],
         golden_gap_stats['cv'], golden_gap_stats['n_gaps']), flush=True)
print("all-prime gaps:    mean=%.2f std=%.2f CV=%.3f (n=%d)"
      % (allprime_gap_stats['mean'], allprime_gap_stats['std'],
         allprime_gap_stats['cv'], allprime_gap_stats['n_gaps']), flush=True)

# --- residue class counts, golden vs all-scanned, several moduli ---
residue_report = {}
for mod in [4, 5, 8, 12, 20, 24]:
    g_counts = {}
    a_counts = {}
    for p in golden_ps:
        g_counts[p % mod] = g_counts.get(p % mod, 0) + 1
    for p in all_primes_scanned:
        a_counts[p % mod] = a_counts.get(p % mod, 0) + 1
    residue_report[str(mod)] = {
        'golden_counts': {str(k): v for k, v in sorted(g_counts.items())},
        'all_counts': {str(k): v for k, v in sorted(a_counts.items())}}
    print("mod %d  golden=%s  all=%s" % (mod, g_counts, a_counts), flush=True)

# --- multiplicity histogram vs range ---
mult_hist = {}
for g in golden_all:
    m = g['gold_multiplicity']
    mult_hist[m] = mult_hist.get(m, 0) + 1
print("multiplicity histogram:", mult_hist, flush=True)

mult_by_range = {}
for lo, hi in [(23, 1200), (1201, 2600), (2601, 3600), (3601, 6000)]:
    band = [g for g in golden_all if lo <= g['p'] <= hi]
    scanned_band = [p for p in all_primes_scanned if lo <= p <= hi]
    mult_by_range[str((lo, hi))] = {
        'golden': len(band), 'scanned': len(scanned_band),
        'freq_pct': round(100.0 * len(band) / len(scanned_band), 2) if scanned_band else None,
        'mult_ge2': len([g for g in band if g['gold_multiplicity'] >= 2])}
    print("range %s: %d/%d golden (%.2f%%), mult>=2: %d"
          % ((lo, hi), len(band), len(scanned_band),
             mult_by_range[str((lo, hi))]['freq_pct'] or -1,
             mult_by_range[str((lo, hi))]['mult_ge2']), flush=True)

# --- h(-p) for golden vs a size-matched non-golden sample ---
# match: for each golden prime, take the two nearest non-golden primes
# (one below, one above) as its size-matched controls.
h_compare = []
for g in golden_all:
    if 'h_minus_p' not in g:
        continue
    p = g['p']
    below = max([q for q in nongolden_ps if q < p], default=None)
    above = min([q for q in nongolden_ps if q > p], default=None)
    ctrl_hs = []
    for c in (below, above):
        if c is not None:
            ctrl_hs.append(int(QuadraticField(-c, 'a').class_number()))
    h_compare.append({'p': p, 'h_golden': g['h_minus_p'],
                       'h_golden_over_sqrtp': g['h_minus_p'] / float(sqrt(p)),
                       'controls': ctrl_hs,
                       'controls_over_sqrtp': [h / float(sqrt(p)) for h in ctrl_hs]})

golden_ratio_vals = [c['h_golden_over_sqrtp'] for c in h_compare]
control_ratio_vals = [v for c in h_compare for v in c['controls_over_sqrtp']]
print("h(-p)/sqrt(p): golden mean=%.4f (n=%d)  matched-control mean=%.4f (n=%d)"
      % (float(mean(golden_ratio_vals)), len(golden_ratio_vals),
         float(mean(control_ratio_vals)), len(control_ratio_vals)), flush=True)

# ---------------------------------------------------------------------
# save everything
# ---------------------------------------------------------------------
out = {
    'params': {'pmax': PMAX, 'extension_range': [PMIN, PMAX]},
    'golden_list_full': golden_ps,
    'n_golden': len(golden_ps),
    'n_scanned': len(all_primes_scanned),
    'gap_stats': {'golden': {k: v for k, v in golden_gap_stats.items() if k != 'gaps'},
                  'all_primes': {k: v for k, v in allprime_gap_stats.items() if k != 'gaps'},
                  'golden_gaps_raw': golden_gap_stats['gaps']},
    'residue_report': residue_report,
    'multiplicity_histogram': {str(k): v for k, v in mult_hist.items()},
    'multiplicity_by_range': mult_by_range,
    'h_compare': h_compare,
    'h_ratio_means': {'golden': float(mean(golden_ratio_vals)),
                       'matched_control': float(mean(control_ratio_vals))},
    'runtime_seconds': float(time.time() - T0),
}
with open(os.path.join(OUTDIR, "193_golden_prime_rules_pass1.json"), "w") as f:
    json.dump(out, f, indent=2, default=str)
print("=" * 78, flush=True)
print("saved -> _out/193_golden_prime_rules_pass1.json  (%.0fs total)"
      % out['runtime_seconds'], flush=True)
