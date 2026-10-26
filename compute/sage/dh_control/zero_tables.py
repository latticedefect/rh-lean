import json
for nm, H in (('DH', 130), ('B0.5', 100), ('B3', 100)):
    Z = json.load(open('zeros_%s.json' % nm))
    print('#### %s: zeros with 0 < Im <= %g (box [%.2f, %.2f] x [%.1f, %g])' % (nm, Z['H'], Z['sigma_box'][0], Z['sigma_box'][1], Z['T1'], Z['H']))
    print('line zeros (sign changes of the real function on a 0.02 grid, refined): %d; N_box total = %.3f; N_line total = %d; excess = %.3f = 2 x %d off-line pairs' % (
        len(Z['line_zeros']), Z['N_box_total'], Z['N_line_total'], Z['N_box_total'] - Z['N_line_total'], len(Z['offline_right_halfplane'])))
    print('first line zeros: ' + ', '.join('%.4f' % g for g in Z['line_zeros'][:12]))
    print('| beta | gamma | delta = beta - 1/2 | partner 1-beta |'); print('|---|---|---|---|')
    for (b, g, m) in Z['offline_right_halfplane']:
        print('| %.10f | %.8f | %.6f | %.10f |' % (b, g, b - 0.5, 1 - b))
    print('strips with N_box != N_line: ' + '; '.join('[%.1f,%.1f]: %.0f vs %d' % (r['t0'], r['t1'], r['N_box'], r['N_line']) for r in Z['strips'] if abs(r['N_box'] - r['N_line']) > 0.4))
    print()
