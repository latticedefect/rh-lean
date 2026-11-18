# Quick test (H102), not a receipt. Run from the repository root:
#   /usr/bin/python3 -I intake/raw/plans_2026-11-17/eisenstein_congruence/scratch/door_scan.py
# Every door, equivalence and open statement of dag/routes.jsonl (the sealed DAG, ROUTES.md §2 and the open
# statements) and every intake door, equivalence and open statement of dag/intake_graph.jsonl, with each hypothesis classified: does it
# name an object the Eisenstein congruence is about (a Brandt certificate or level, Hecke or Brandt matrices, masses,
# cusp/photon vectors, integral lattices, ZMod, congruences, towers of levels, Gram/Born/height realisations)?
# Writes door_scan.tsv (one row per door or open statement) and prints the doors with such a hypothesis.
import json, re, sys

KEYS = re.compile(r'Brandt|FillM8|BrandtCert|RamCert|LevelData|CascadeLevel|LevelBundle|Eichler|Hecke|hecke|heckeLap|'
                  r'\bmass\b|\.m\b|photon|cusp|Cusp|ZMod|AddSubgroup|Submodule|index|Lattice|lattice|Satake|Ramanujan|'
                  r'Tower|tower|Realisation|realisation|Realization|Gram|gram|Born|height|Height|Construction|Gross|'
                  r'supersingular|ssCount|quaternion|Theta|theta|congr|Fin \S+ → ℤ|→ ℤ\)|Matrix \(Fin')

def load(path):
    return [json.loads(l) for l in open(path)]

rows = []
seal = load('dag/routes.jsonl')
for d in seal:
    if d.get('door') or d.get('equiv') or d.get('open'):
        kind = 'open' if d.get('open') else ('door' if d.get('door') else 'equiv')
        rows.append(('sealed', kind, d['name'], d.get('module', ''), d.get('hyps', []), d.get('concl', '')))
intake = load('dag/intake_graph.jsonl')
for d in intake:
    if d.get('door') or d.get('equiv') or d.get('open'):
        kind = 'open' if d.get('open') else ('door' if d.get('door') else 'equiv')
        rows.append(('intake', kind, d['name'], d.get('module', ''), d.get('hyps', []), d.get('concl', '')))

out = open('intake/raw/plans_2026-11-17/eisenstein_congruence/scratch/door_scan.tsv', 'w')
out.write('layer\tkind\tname\tmodule\tn_hyps\tbrandt_hyps\tconclusion_brandt\n')
flag = []
for layer, kind, name, mod, hyps, concl in rows:
    bh = [h for h in hyps if KEYS.search(h)]
    cb = bool(KEYS.search(concl))
    out.write('%s\t%s\t%s\t%s\t%d\t%s\t%s\n' % (layer, kind, name, mod, len(hyps),
              ' ¦ '.join(h.replace('\t', ' ').replace('\n', ' ') for h in bh), cb))
    if bh or (kind == 'open' and cb):
        flag.append((layer, kind, name, bh, concl if kind == 'open' else ''))
out.close()

from collections import Counter
print('rows:', len(rows), Counter((r[0], r[1]) for r in rows))
print('with a Brandt/Hecke/lattice hypothesis (or an open statement about one):', len(flag))
for layer, kind, name, bh, concl in flag:
    print('\n[%s %s] %s' % (layer, kind, name))
    for h in bh:
        print('    hyp: ' + h.replace('\n', ' ')[:300])
    if concl:
        print('    concl: ' + concl.replace('\n', ' ')[:300])
