import sys, json
import fl_windows as fw, funcs
R = funcs.build(60)
rows = []
for N in (46, 100, 185, 463):
    for oc in (114.16334273, 105.0, 120.0, 85.69934849):
        fw.HF['omega_c'] = oc
        r = fw.run(N, 'hf', ['DH', 'chi-4', 'L2_20', 'zeta'], R)
        print('N=%d oc=%7.2f ' % (N, oc) + '  '.join('%s: nneg=%d min=%.4g' % (k, (v.get('inertia_W') or v['inertia_Q'])[2], (v['eigW_low3'] if 'eigW_low3' in v else v['eig_low3'])[0]) for k, v in r.items()), flush=True)
