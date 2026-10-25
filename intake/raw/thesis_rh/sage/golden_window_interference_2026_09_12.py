"""Numerical probe of literal Polya window interference, without fitted scales.

Numpy only. This is floating-point quadrature, not an interval certificate.
Checks both raw Hecke coefficients and a_n/sqrt(n), with von Mangoldt weights.
"""
import json
from pathlib import Path
import numpy as np

HERE = Path(__file__).resolve().parent
DATA = json.loads((HERE / '_out/golden_cross_prime_interference_2026_09_12.json').read_text())
from fractions import Fraction
rs = np.array([[float(Fraction(x)) for x in c]
               for c in DATA['coefficients_r_plus_s_sqrt5']])
primes = np.array(DATA['recorded_primes'], dtype=float)
K = np.outer(rs[:, 0], rs[:, 0]) + 5*np.outer(rs[:, 1], rs[:, 1])
shifts = np.log(primes)


def phi(w):
    x = np.abs(np.asarray(w))
    e = np.exp(2*x)
    ans = np.zeros_like(x)
    for n in range(1, 9):
        ans += (2*np.pi**2*n**4*np.exp(4.5*x)
                - 3*np.pi*n**2*np.exp(2.5*x))*np.exp(-np.pi*n*n*e)
    return ans


def window(w, radius, freq):
    z = np.asarray(w)/radius
    bump = np.zeros_like(z)
    inside = np.abs(z) < 1
    bump[inside] = np.exp(1-1/(1-z[inside]**2))
    return bump*np.cos(freq*np.asarray(w))


def probe(step):
    w = np.linspace(-6, 6, round(12/step)+1)
    dx = w[1]-w[0]
    quadrature = np.full(len(w), dx)
    quadrature[[0, -1]] *= .5
    p0 = phi(w)
    pn = phi(w[None, :]+shifts[:, None])
    rho = 4*np.cosh(w/2)*p0
    mass = np.dot(quadrature, rho)
    results = []
    for radius in (.35, .7, 1.4, 2.8):
        for freq in (0., 4., 12.):
            f0 = window(w, radius, freq)
            fn = window(w[None, :]+shifts[:, None], radius, freq)
            df = fn-f0
            var = np.dot(quadrature*rho, f0*f0)-np.dot(quadrature*rho, f0)**2
            for normalization in ('raw', 'unitary'):
                h = np.sqrt(np.log(primes)/np.sqrt(primes))
                if normalization == 'unitary':
                    h /= np.sqrt(primes)
                t = h[:, None]*np.sqrt(pn)
                weighted_df = t*df
                # Direct complete-square evaluation in the two embeddings.
                X = rs[:, 0] @ weighted_df
                Y = rs[:, 1] @ weighted_df
                B = np.dot(quadrature*p0, X*X+5*Y*Y)
                diagonal = np.dot(quadrature*p0,
                                  np.sum(np.diag(K)[:, None]*weighted_df**2, axis=0))
                # Same form as weighted base edges plus endpoint-ratio edges.
                base = np.dot(quadrature*p0, np.sum(t*(K@t)*df**2, axis=0))
                ratio = 0.
                for m in range(len(primes)):
                    for n in range(m+1, len(primes)):
                        ratio -= K[m, n]*np.dot(quadrature*p0,
                                               t[m]*t[n]*(fn[m]-fn[n])**2)
                err = abs(B-base-ratio)
                assert err <= 2e-12*max(1., abs(B), abs(base), abs(ratio))
                cross23 = -2*np.dot(quadrature*p0, weighted_df[0]*weighted_df[1])
                ratio23 = np.dot(quadrature*p0, t[0]*t[1]*(fn[0]-fn[1])**2)
                legs23 = np.dot(quadrature*p0, t[0]*t[1]*(df[0]**2+df[1]**2))
                assert abs(cross23-ratio23+legs23) < 2e-12
                results.append(dict(radius=radius, frequency=freq, normalization=normalization,
                                    variance=float(var), variance_eighth=float(var/8),
                                    born=float(B), diagonal=float(diagonal),
                                    cross23=float(cross23), ratio_edge23=float(ratio23),
                                    reweighted_base=float(base), all_ratio_edges=float(ratio),
                                    rewiring_error=float(err),
                                    born_over_variance_eighth=float(B/(var/8)),
                                    minus_cross23_over_variance_eighth=float(-cross23/(var/8))))
    return dict(step=step, probability_mass=float(mass), results=results)


coarse, fine = probe(.002), probe(.001)
max_diff = max(abs(a[k]-b[k]) for a, b in zip(coarse['results'], fine['results'])
               for k in ('variance','born','cross23','ratio_edge23'))
report = dict(status='floating-point probe, no rigorous quadrature error bound',
              source_level=167, prime_support=primes.astype(int).tolist(),
              phi_terms=8, integration_domain=[-6,6],
              max_two_mesh_absolute_difference=max_diff, coarse=coarse, fine=fine)
(HERE / '_out/golden_window_interference_2026_09_12.json').write_text(json.dumps(report, indent=2)+'\n')
print('Probability mass:', fine['probability_mass'])
print('Max difference between two meshes:', max_diff)
for r in fine['results']:
    if r['normalization'] == 'unitary':
        print({k: r[k] for k in ('radius','frequency','born_over_variance_eighth',
                                 'minus_cross23_over_variance_eighth','rewiring_error')})
