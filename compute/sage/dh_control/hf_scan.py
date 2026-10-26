"""hf_scan.py -- specificity scan: HF span {cos((oc + 2 pi j/L) w) beta, j=-3..3} centred at oc, DH vs baselines, inertia of Q (W for pole-bearing)."""
import sys, json, math
import numpy as np
import fl_windows as fw, funcs
N = int(sys.argv[1])
R = funcs.build(60)
names = ['DH', 'chi-4', 'L2_20', 'zeta']
ocs = [20, 30, 40, 50, 60, 70, 75, 80, 82, 84, 85.69934849, 87, 88, 90, 95, 100, 110]
out = {}
for oc in ocs:
    fw.HF['omega_c'] = oc
    r = fw.run(N, 'hf', names, R)
    out[str(oc)] = {k: {'inertia_Q': v['inertia_Q'], 'inertia_W': v.get('inertia_W'), 'low3': v['eig_low3'], 'tol': v['tol']} for k, v in r.items()}
    print('N=%d oc=%7.2f ' % (N, oc) + '  '.join('%s: nneg=%d min=%.3g' % (k, (v.get('inertia_W') or v['inertia_Q'])[2], (v['eigW_low3'] if 'eigW_low3' in v else v['eig_low3'])[0]) for k, v in r.items()), flush=True)
json.dump(out, open('hf_scan_N%d.json' % N, 'w'), indent=1)
