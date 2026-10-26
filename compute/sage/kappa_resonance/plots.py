import json, math, sys
import numpy as np
import matplotlib; matplotlib.use('Agg')
import matplotlib.pyplot as plt
def load(span):
    recs = {}
    for line in open('data/sweep_%s.jsonl' % span):
        r = json.loads(line); recs[r['L']] = r
    Ls = np.array(sorted(recs)); R = [recs[L] for L in Ls]
    return Ls, R
PP = [n for n in range(2, 40) if len([p for p in range(2, n + 1) if n % p == 0 and all(p % q for q in range(2, p))]) == 1]
TOL = 1e-70
fig, axs = plt.subplots(3, 2, figsize=(13, 11), sharex=True)
for c, span in enumerate(('T', '0')):
    Ls, R = load(span)
    for r_, lab in enumerate(('zeta', 'eta', 'DH')):
        ax = axs[r_, c]
        ev = np.array([r['eig'][lab] for r in R])
        for i in range(ev.shape[1]):
            y = ev[:, i]
            ax.plot(Ls, np.log10(np.maximum(np.abs(y), 1e-80)), lw=0.7, color=('C3' if (y < 0).any() else 'C0'))
        for n in PP:
            ax.axvline(math.log(n), color='0.8', lw=0.5, zorder=0)
        ax.set_ylabel('log10 |eigenvalue|')
        ax.set_title('%s, span %s (red: negative branch)' % ({'zeta': 'zeta: Q = Arch - Comb', 'eta': 'L(eta)', 'DH': 'Davenport-Heilbronn'}[lab], 'S_T (cos^2 taper)' if span == 'T' else 'S_0 (untapered)'), fontsize=9)
        ax.set_ylim(-80, 2)
for ax in axs[-1]: ax.set_xlabel('window length L  (grey: log of prime powers < 40)')
plt.tight_layout(); plt.savefig('fig_tracks.png', dpi=110); plt.close()

fig, axs = plt.subplots(2, 2, figsize=(13, 7), sharex=True)
for c, span in enumerate(('T', '0')):
    Ls, R = load(span)
    for r_, base in enumerate(('zeta', 'eta')):
        ax = axs[r_, c]
        for s in range(1, 11):
            k = [(np.array(r['eig']['%s_shuf%d' % (base, s)]) < -TOL).sum() for r in R]
            ax.step(Ls, np.array(k) + 0.03 * s, where='mid', lw=0.6, color='0.6', label='shuffled combs (10 seeds)' if s == 1 else None)
        k = [(np.array(r['eig']['arch_' + base]) < -TOL).sum() for r in R]
        ax.step(Ls, k, where='mid', color='C1', lw=1.2, label='arch alone (comb removed)')
        k = [(np.array(r['eig'][base]) < -TOL).sum() for r in R]
        ax.step(Ls, k, where='mid', color='C0', lw=2, label='true comb')
        ax.set_title('kappa(L), %s, span %s' % ('zeta' if base == 'zeta' else 'L(eta)', span), fontsize=9)
        ax.set_ylabel('kappa'); ax.legend(fontsize=7, loc='upper left')
for ax in axs[-1]: ax.set_xlabel('L')
plt.tight_layout(); plt.savefig('fig_kappa.png', dpi=110); plt.close()

# targeted DH
fig, axs = plt.subplots(1, 2, figsize=(13, 4.5))
cr = json.load(open('data/targeted_crossings.json'))
for c, (oc, br, beta) in enumerate((('85', (3.829, 4.605), 4.046449), ('114', (4.605, 5.220), 4.657905))):
    ax = axs[c]
    for tp, col in (('cos2', 'C0'), ('none', 'C2')):
        recs = [json.loads(l) for l in open('data/targeted_%s_%s.jsonl' % (oc, tp))]
        L = np.array([r['L'] for r in recs])
        ax.plot(L, [r['DH'][0] for r in recs], color=col, label='DH, taper %s' % tp)
        ax.plot(L, [r['chi4'][0] for r in recs], color=col, ls=':', label='chi_-4 baseline, taper %s' % tp)
    ax.axvspan(*br, color='0.9', label='dh_control bracket (N levels)')
    ax.axvline(beta, color='k', ls='--', lw=0.8, label='dh_control beta instrument, fine L: %.3f' % beta)
    ax.axhline(0, color='k', lw=0.5)
    ax.set_ylim(-3.5, 3); ax.set_xlabel('L'); ax.set_ylabel('lowest eigenvalue of Q')
    ax.set_title('targeted span at the %s off-line pair' % ('0.8085+85.699i' if oc == '85' else '0.6508+114.163i'), fontsize=9)
    ax.legend(fontsize=7)
plt.tight_layout(); plt.savefig('fig_dh_targeted.png', dpi=110); plt.close()

fig, axs = plt.subplots(1, 2, figsize=(13, 4))
for span, col in (('T', 'C0'), ('0', 'C2')):
    Ls, R = load(span)
    zx = lambda k: np.array([r['zeta_extra'][k] for r in R])
    axs[0].plot(Ls, zx('cos_s'), color=col, label='cos_s (vs span projection), span %s' % span)
    axs[0].plot(Ls, zx('cos_w'), color=col, ls=':', label='cos_w (vs cosh(u/2) on window), span %s' % span)
    axs[1].semilogy(Ls, 1 - zx('Phi'), color=col, label='1 - Phi = (lam1 + R_pole)/R_pole, span %s' % span)
axs[0].set_xlabel('L'); axs[0].legend(fontsize=7); axs[0].set_title('zeta: lowest eigenvector vs the mirror mode', fontsize=9)
axs[1].set_xlabel('L'); axs[1].legend(fontsize=7); axs[1].set_title('zeta: lam1(Q) against minus the pole Rayleigh quotient', fontsize=9)
plt.tight_layout(); plt.savefig('fig_mirror.png', dpi=110); plt.close()
print('plots written')
