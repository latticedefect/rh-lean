#!/usr/bin/env sage
"""
Receipt 164b: CF convergent mod-12 test for ALL prime pairs up to 7.
Does the Dirac dominance of the commensuration ladder hold universally?

Pairs: {2,3}, {2,5}, {2,7}, {3,5}, {3,7}, {5,7}
"""

import json, os

if __name__ == '__main__':

    print("=" * 72)
    print("RECEIPT 164b — CF DIRAC TEST, ALL PRIME PAIRS")
    print("=" * 72)

    pairs = [(2,3), (2,5), (2,7), (3,5), (3,7), (5,7)]
    all_results = {}

    for p1, p2 in pairs:
        print(f"\n=== PAIR ({p1}, {p2}): CF of log({p1})/log({p2}) ===")

        theta = log(p1) / log(p2)
        cf = continued_fraction(theta)

        convs = []
        pqs = []
        for i in range(20):
            try:
                c = cf.convergent(i)
                q = int(c.denominator())
                convs.append(q)
                pqs.append(int(cf.quotient(i)))
            except: break

        print(f"  Convergent denoms: {convs[:15]}")
        print(f"  Partial quotients: {pqs[:15]}")

        dirac_count = 0
        non_dirac_count = 0
        unknown_count = 0
        details = []

        for q in convs:
            if q <= 1: continue
            np_val = None
            for delta in range(10):
                if is_prime(int(q + delta)):
                    np_val = int(q + delta); break
                if q - delta > 1 and is_prime(int(q - delta)):
                    np_val = int(q - delta); break
            if np_val is None:
                unknown_count += 1
                details.append((q, None, None, '?'))
                continue
            mod12 = np_val % 12
            is_dirac = mod12 in [7, 11]
            if is_dirac:
                dirac_count += 1
            else:
                non_dirac_count += 1
            tag = 'DIRAC' if is_dirac else ''
            details.append((q, np_val, mod12, tag))
            print(f"    q={q:>10} nearest_p={np_val:>10} mod12={mod12:>2} {tag}")

        total_id = dirac_count + non_dirac_count
        pct = float(100*dirac_count/total_id) if total_id > 0 else 0.0
        print(f"  RESULT: {dirac_count} Dirac / {total_id} identifiable = {pct:.0f}%"
              f" (unknown: {unknown_count})")

        # Flag framework constants in partial quotients
        fw_ints = {1:'1', 2:'sigma_1^b', 3:'n_c', 4:'sigma_1', 5:'S',
                   6:'Z_B', 7:'b', 8:'rank', 11:'beta_0', 12:'Z_A',
                   13:'N_+', 14:'dim_G2', 17:'H(197)', 23:'H(263)',
                   29:'H(349)', 47:'L_8', 55:'F_10'}
        fw_hits = []
        for i, pq in enumerate(pqs):
            if pq in fw_ints and pq > 1:
                fw_hits.append((i, pq, fw_ints[pq]))
        if fw_hits:
            print(f"  Framework PQs: {[(f'PQ[{i}]={pq} ({name})') for i,pq,name in fw_hits]}")

        all_results[f'{p1},{p2}'] = {
            'convergents': convs,
            'partial_quotients': pqs,
            'dirac': dirac_count,
            'non_dirac': non_dirac_count,
            'unknown': unknown_count,
            'pct_dirac': round(pct, 1),
            'fw_pqs': fw_hits,
        }

    # Summary table
    print("\n" + "=" * 72)
    print("SUMMARY")
    print("=" * 72)
    print(f"{'pair':>8} {'dirac':>6} {'non-D':>6} {'total':>6} {'%dirac':>7} {'fw PQs'}")
    print("-" * 60)
    total_d = 0
    total_nd = 0
    for p1, p2 in pairs:
        r = all_results[f'{p1},{p2}']
        t = r['dirac'] + r['non_dirac']
        total_d += r['dirac']
        total_nd += r['non_dirac']
        fw_str = ', '.join(f"{pq}={name}" for _,pq,name in r['fw_pqs']) if r['fw_pqs'] else ''
        print(f"  ({p1},{p2}){r['dirac']:>6}{r['non_dirac']:>6}{t:>6}{r['pct_dirac']:>6.0f}%  {fw_str}")

    grand_total = total_d + total_nd
    grand_pct = float(100*total_d/grand_total) if grand_total > 0 else 0.0
    print(f"  {'TOTAL':>6}{total_d:>6}{total_nd:>6}{grand_total:>6}{grand_pct:>6.0f}%")
    print(f"\n  Null (Dirichlet equidistribution): 50%")
    print(f"  Measured: {grand_pct:.1f}%")

    # Save
    out_dir = os.path.join(os.path.dirname(os.path.abspath(__file__)), '_out')
    os.makedirs(out_dir, exist_ok=True)
    with open(os.path.join(out_dir, '164b_dirac_all_pairs.json'), 'w') as fp:
        json.dump(all_results, fp, indent=2, default=str)
    print(f"\nSaved to _out/164b_dirac_all_pairs.json")
    print("DONE")
