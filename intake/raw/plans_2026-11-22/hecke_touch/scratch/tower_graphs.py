# Extracts the icosian tower's pages as graphs for the viewer (scratch). Pages 1..4: the classes of the icosian Eichler orders
# of level 3^n, their unit orders e (mass 1/e), and the Hecke neighbour counts at the probe prime (2) (norm q = 4), built by the
# record's plans_2026-11-21/hconv/scratch/tower_fill.py (classes_at_power). Also the spectra of pages 1..5 at (2) from its saved
# tower_fill_spec_n.npy. Writes tower_graphs.json. Run: sage -python tower_graphs.py
import json, os, sys, time
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__))
TF = os.path.join(HERE, '..', '..', '..', 'plans_2026-11-21', 'hconv', 'scratch')
sys.path.insert(0, TF)
import tower_fill as T
out = {"q": 4, "probe": "(2)", "compression": "(3)", "pages": []}
for n in range(1, 5):
    t0 = time.time()
    O, classes, bucket, rows, e, mass_ok = T.classes_at_power(3, n)
    h = len(rows)
    B = [[int(rows[i].get(j, 0)) for j in range(h)] for i in range(h)]
    assert all(sum(r) == 5 for r in B), "ward: q + 1 = 5 neighbours"
    m = [1.0 / float(x) for x in e]
    for i in range(h):
        for j in range(h):
            assert abs(m[i] * B[i][j] - m[j] * B[j][i]) < 1e-12, "balance"
    x = list(np.load(os.path.join(TF, f'tower_fill_spec_{n}.npy'), allow_pickle=True)[0])
    out["pages"].append({"page": n, "level": 3 ** n, "classes": h, "units": [int(v) for v in e], "B": B,
                         "spectrum": [float(v) * 4.0 for v in x], "mass_ok": bool(mass_ok)})
    print(f"page {n}: level {3 ** n}, {h} classes, ward and balance checked, {time.time() - t0:.0f} s", flush=True)
x5 = list(np.load(os.path.join(TF, 'tower_fill_spec_5.npy'), allow_pickle=True)[0])
out["page5_spectrum"] = [float(v) * 4.0 for v in x5]
json.dump(out, open(os.path.join(HERE, 'tower_graphs.json'), 'w'))
print("wrote tower_graphs.json")
