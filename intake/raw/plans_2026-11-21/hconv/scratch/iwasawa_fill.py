"""Quick test (not a receipt): can a Hecke-equivariant realisation on the Iwasawa tower fill zeta's Weil form on a finite span?

On cusp vectors the pages' Hecke matrix B(q) has its spectrum in [-2 sqrt q, 2 sqrt q] (Ramanujan, every level). A linear map
intertwining T_q with B, whose Gram forms tend to W, makes the T_q-moments of W those of a positive measure on that interval:
    H_K = [C_{i+j}]_{i,j<=K} >= 0   and   L_K = [4q C_{i+j} - C_{i+j+2}]_{i,j<=K} >= 0,     C_k[a,b] = W(g_a, T_q^k g_b),
and for a measure on an interval these conditions (all K) are also enough. Here, on the record's localized pole-free windows
(phi4_lower.loc_space, imported unchanged):
  prime side  C_k = (1/pi) int ghat_a ghat_b m^k (archK - 2 comb_{y q^k}) dtau,  m(tau) = 2 sqrt q cos(tau log q)
              (T_q g = sqrt q (g(. + log q) + g(. - log q)), the record's avec);
  zero side   C_k = c * sum over zeros gamma in (0, T] of ghat_a ghat_b m(gamma)^k  (c fitted on C_0, reported);
  fake        the zero side with the zero nearest gamma0 replaced by an off-line quartet at gamma0 +- i eta.
Usage: sage -python iwasawa_fill.py  (from the repository root) > iwasawa_fill.out
"""
import os, sys, time, importlib.util
import numpy as np

spec = importlib.util.spec_from_file_location('pl', os.path.join('intake', 'raw', 'plans_2026-11-20', 'level_join', 'scratch', 'phi4_lower.py'))
pl = importlib.util.module_from_spec(spec); sys.modules['pl'] = pl; spec.loader.exec_module(pl)
be = pl.be
T, NQ = 3000.0, 6000


def comb(Y, t):
    return sum(be.vonmangoldt(n) / np.sqrt(n) * np.cos(t * np.log(n)) for n in range(2, int(Y) + 1))


def ghat(sp, taus):
    out = []
    for a0 in range(0, len(taus), 1500):
        out.append(np.cos(np.outer(taus[a0:a0 + 1500], sp['wn'])) @ sp['F'])
    return np.vstack(out)


def moments_prime(sp, y, q, kmax):
    taus, tw = be.tau_grid(T)
    m = 2 * np.sqrt(q) * np.cos(taus * np.log(q))
    arch = be.archK(taus)
    gh = ghat(sp, taus)
    return [gh.T @ (gh * ((arch - 2 * comb(y * q ** k, taus)) * tw / np.pi * m ** k)[:, None]) for k in range(kmax + 1)]


def moments_zero(sp, zs, q, kmax, extra=()):
    m = 2 * np.sqrt(q) * np.cos(zs * np.log(q))
    gz = ghat(sp, zs)
    C = [gz.T @ (gz * (m ** k)[:, None]) for k in range(kmax + 1)]
    for z in extra:                                     # an off-line quartet: 2 Re[ghat(z)^2 m(z)^k], z = gamma0 + i eta
        gzc = pl.ghat_complex(sp, z)
        mz = 2 * np.sqrt(q) * np.cos(z * np.log(q))
        for k in range(kmax + 1):
            C[k] = C[k] + 2 * np.real(np.outer(gzc, gzc) * mz ** k)
    return C


def blocks(C, K, q, loc):
    n = C[0].shape[0]
    M = np.zeros(((K + 1) * n, (K + 1) * n))
    for i in range(K + 1):
        for j in range(K + 1):
            M[i * n:(i + 1) * n, j * n:(j + 1) * n] = (4 * q * C[i + j] - C[i + j + 2]) if loc else C[i + j]
    return (M + M.T) / 2


def rel_min(M):
    ev = np.linalg.eigvalsh(M)
    return ev.min() / max(abs(ev).max(), 1e-300), ev.min()


def run():
    t0 = time.time()
    zs = pl.zeros_upto(T)
    print(f'zeros up to {T:.0f}: {len(zs)}; tau grid to {T:.0f}', flush=True)
    for (q, y, N) in [(2, 5.0, 4), (2, 5.0, 8), (2, 11.0, 4), (2, 11.0, 8), (3, 5.0, 4), (3, 11.0, 4)]:
        sp = pl.loc_space(y, N, T, NQ)
        Cp = moments_prime(sp, y, q, 4)
        Cz = moments_zero(sp, zs, q, 4)
        c = np.trace(Cp[0]) / np.trace(Cz[0])
        Cz = [c * M for M in Cz]
        agree = max(np.abs(Cp[k] - Cz[k]).max() / np.abs(Cp[k]).max() for k in range(5))
        g0 = 30.0 if y < 8 else 60.0
        i0 = np.argmin(np.abs(zs - g0))
        Cf = moments_zero(sp, np.delete(zs, i0), q, 4, extra=[zs[i0] + 0.25j])
        Cf = [c * M for M in Cf]
        print(f'\nq={q} y={y:g} N={N}  (normalisation c={c:.6f}, prime vs zero side max rel diff {agree:.2e}, '
              f'fake quartet at {zs[i0]:.3f} +- 0.25i)', flush=True)
        print(f'  {"matrix":<8} {"prime side":>24} {"zero side":>24} {"fake off-line":>24}   (relative min eig, min eig)')
        for name, K, loc in [('W=C0', 0, False), ('H1', 1, False), ('H2', 2, False), ('L0', 0, True), ('L1', 1, True)]:
            row = []
            for C in (Cp, Cz, Cf):
                r, e = rel_min(blocks(C, K, q, loc))
                row.append(f'{r:+.2e} ({e:+.2e})')
            print(f'  {name:<8} ' + ' '.join(f'{s:>24}' for s in row), flush=True)
    print(f'\ntotal {time.time() - t0:.0f} s')


if __name__ == '__main__':
    run()
