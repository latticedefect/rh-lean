"""Every door of dag/ROUTES.md §2 (from dag/routes.jsonl) against the claims of 8_letter_to_send.md (claims_1..6.md).

Each door is put in one family by what its hypotheses take; the family's verdict says which letter claims (if any)
bear on those hypotheses. The families and verdicts are written by hand from the six claim tables; the assignment of
doors to families is mechanical (regexes on the hypothesis text, first match wins). Output: doors_vs_letter.tsv.
Run from the repository root: /usr/bin/python3 -I intake/raw/plans_2026-11-16/turok_letter/doors_vs_letter.py
"""
import csv, json, os, re

HERE = os.path.dirname(os.path.abspath(__file__))
FAMILIES = [
    ('brandt_tower',
     r'BrandtTower|FillM8\.BrandtCert|FillM8\.RamCert|CertTower|TowerLimit\.BrandtSystem|BrandtSites|CascadeBridge|'
     r'CascadeLevel|PencilGaps|HilbertPolya\.Tower|SymmetricLevel|PhotonTower|RenormalizedTower|WCascade|DimCascade|'
     r'HornWick\.Shed|NaturalHodge|HodgeRealisation|windowRealisation|limitWindowRealisation|BornHeight|'
     r'CurveTowerLimit|EichlerRealisation|LinearGoldenFold',
     'needs an infinite family of Brandt levels (or a direct limit) with a realisation of the Weil form/kernel or '
     'convergence to Xi; the letter gives finite data at single levels (167; also 173, 181, 197, 263, 349: claims '
     '1.14, 1.40, 2.81, 4.64-4.81) and no realisation, limit or window map. Closest: 1.23 (local factors D_q = '
     'sealed LeeYangPrimes.site_eq_heckePoly), 1.37/1.46 (Krein form of B itself, index 7: not a Gram realisation), '
     '5.x (Gross-Zagier height of one newform; root number -1 so its Gross-Waldspurger weight is 0, 1.45)'),
    ('golden_field', r'Golden\.|GoldenResidue|chi5',
     'needs zero-free information on L(s, chi5) or zeta_Q(sqrt5); the letter uses Q(sqrt5) only as the coefficient '
     'field of the golden newform (1.30, 1.47, 1.49, 3.50, 4.7) and says nothing about L(s, chi5)'),
    ('leeyang', r'ConnectLeeYang|ConnectRuelle|VitaliLeeYang|PrimonFerromagnet|LeeYang',
     'needs Lee-Yang / ferromagnet stages converging to Xi; the letter has no such sequence (6.58 asks about '
     'partition-function zeros only as a question)'),
    ('weil_form',
     r'PFLevel|weilForm|IsWindow|poleMoment|WeilParity|LevinsonStep|WidenShell|NullWindow|Sections\.|Thesis\.Fib|Bet\.|'
     r'WidenPrime|WeilCohnElkies|Horn\.|ConnesVS|Thesis\.CC|Throat|archKernel|PhotonFree|DedekindGaussian|EisChain|'
     r'QiChain|QiCheck|QiCriterion|weilFormK|BostConnes|Companion|RiemannRoch|WeilHodge|E8Lines|D4Lines|D2Lines|'
     r'DimensionCollapse|WardSpectral|DoorWiden|FillM3M7|GroundLimit|QiGround|SpecialQ|cosTransform',
     'needs positivity of the Weil explicit-formula form (windows, levels, sectors, certificates) or an equivalent; '
     'the letter contains no statement about the Weil form, the explicit formula or zeta windows (its only zeta '
     'statements: 5.26, the level-167 Eisenstein L-function is finite at s = 1; 6.26, it claims no proof of RH). '
     'Its "Ward identity" is the row sum B1 = 3*1 (1.21, sealed Thesis.Ward.brandt_row_sum), not WardSpectral'),
    ('zeta_analytic',
     r'xi|riemannZeta|zeta|regularizedL|Leta0|OneSided|Collab\.Mellin|RungRoute|rungM|FoldOrbits|FoldStep|DoorDeBruijn|'
     r'Hurwitz|Mertens|LambdaT|deBruijn|Jensen|KerrComplexTime|Thesis\.Xi|LSeries|Polya',
     'needs analytic input on zeta/xi (zero-free regions, one-sided bounds, rungs, de Bruijn-Newman, resonances); '
     'the letter has none'),
]
OTHER = ('other', None,
         'analytic input on zeta (zero-free region, Euler-product or prime-sum convergence, Mertens, rungs), RH '
         'itself, or a hypothesis that cannot hold (WiringAuto doors with inputs such as "forall x : R, x <= 2"); '
         'the letter has none. KerrModeMap.Wire.riemannHypothesis_of_hecke_bound asks |l^rho + l^(1-rho)| <= 2 sqrt l '
         'at every zero of zeta: the same inequality as the letter\'s real Satake angle / Ramanujan bound (1.24, 1.32, '
         '1.83), but the letter has it at the Hecke eigenvalues of B2(167) (sealed Ramanujan167.brandt167_ramanujan), '
         'not at zeros of zeta')
NONE = ('none', None, 'the root (no hypotheses; rests on the open widen_core_ge_three)')


def main():
    rows, opens = [], []
    for line in open('dag/routes.jsonl'):
        d = json.loads(line)
        if d['open']:
            opens.append(d)
        if not d['door']:
            continue
        h = ' '.join(d['hyps'])
        fam = next((f for f in FAMILIES if re.search(f[1], h)), NONE if not h.strip() else OTHER)
        rows.append([d['name'], 'LIVE' if d['live'] else '', fam[0], fam[2], ' '.join(h.split())])
    with open(os.path.join(HERE, 'doors_vs_letter.tsv'), 'w', newline='') as f:
        w = csv.writer(f, delimiter='\t')
        w.writerow(['door', 'live', 'family', 'letter_bearing', 'hypotheses'])
        w.writerows(sorted(rows, key=lambda r: (r[2], r[0])))
        for d in opens:
            w.writerow([d['name'], 'OPEN', 'open_statement', '', ' '.join((' '.join(d['hyps']) + ' ⊢ ' + d['concl']).split())])
    counts = {}
    for r in rows:
        counts[r[2]] = counts.get(r[2], 0) + 1
    print(len(rows), 'doors', counts, '|', len(opens), 'open statements')


if __name__ == '__main__':
    main()
