import sys, time
sys.argv = ['sweep.py', 'T', '40', '1', '7', '0.005', '1', '1', '/dev/null']
exec(open('sweep.py').read().split("if __name__ == '__main__':")[0])
t0 = time.time(); init(); print('init %.1fs' % (time.time() - t0))
for Lf in (2.0, 5.0, 7.0):
    r = one(Lf)
    print(Lf, 'sec %.2f ncomb %d' % (r['sec'], r['ncomb']), 'zeta', r['eig']['zeta'][:3], 'eta', r['eig']['eta'][:2], 'DH', r['eig']['DH'][:2])
    print('  extra', r['zeta_extra'])
    print('  arch_zeta neg', sum(1 for x in r['eig']['arch_zeta'] if x < 0), 'arch_eta neg', sum(1 for x in r['eig']['arch_eta'] if x < 0),
          'shuf zeta kappa', [sum(1 for x in r['eig']['zeta_shuf%d' % s] if x < 0) for s in range(1, 11)],
          'shuf eta kappa', [sum(1 for x in r['eig']['eta_shuf%d' % s] if x < 0) for s in range(1, 11)])
    print('  perpM0 low', r['eig']['zeta_perpM0'][:2], 'W low', r['eig']['W_zeta'][:2])
