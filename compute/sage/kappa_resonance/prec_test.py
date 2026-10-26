import sys, time
span, dps, gln = sys.argv[1], sys.argv[2], sys.argv[3]
import os; os.environ['GLN'] = gln
sys.argv = ['sweep.py', span, dps, '1', '7', '0.005', '1', '1', '/dev/null', 'zeta,eta,DH']
exec(open('sweep.py').read().split("if __name__ == '__main__':")[0])
t0 = time.time(); init(); print('span', span, 'dps', dps, 'GLN', gln, 'init %.1fs' % (time.time() - t0))
for Lf in (3.0, 5.0, 7.0):
    r = one(Lf)
    print('L=%.1f %.2fs' % (Lf, r['sec']))
    for k in ('zeta', 'W_zeta', 'eta', 'DH'):
        print('  %-7s' % k, ' '.join('%.3e' % x for x in r['eig'][k]))
