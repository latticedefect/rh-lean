#!/usr/bin/env sage
# 029c: COLD SPECTROSCOPY. No poetry. Three blocks with honest statistics.
# A: the 15-level Ihara/BH frequency ladder of B2(167) + all 105 transitions
#    vs the first 10 zeta zeros, WITH the random-match baseline.
# B: the BH momentum-polynomial vocabulary at canonical (Delta, w), x {pi, pi/2},
#    dressed {1, 1-K, 1+K}, vs zeros — with trials counted and expected
#    false-positive rate reported.
# C: look-elsewhere audit of the gamma_1 = (9pi/2)(1-K) hit.
import numpy as np
ZEROS = [14.134725141734693, 21.022039638771555, 25.010857580145688,
         30.424876125859513, 32.935061587739190, 37.586178158825671,
         40.918719012147495, 43.327073280914999, 48.005150881167160,
         49.773832477672302]
K = 3.0/(132.0**2)
B = BrandtModule(167)
T2 = B.hecke_matrix(2)
lams = sorted([float(x) for x in T2.eigenvalues()])
q = 2.0
print("A) the 15-level ladder")
omegas = []
for l in lams:
    r = l/(2*np.sqrt(q))
    if abs(r) <= 1:
        th = np.arccos(r)
        omegas.append((2/np.log(q))*th)
    else:
        omegas.append(None)  # photon: off-circle
om = np.array([w for w in omegas if w is not None])
print("   cuspidal omegas:", np.array2string(np.sort(om), precision=4))
trans = []
for i in range(len(om)):
    for j in range(i+1, len(om)):
        trans.append(abs(om[i]-om[j]))
trans = np.array(sorted(set(np.round(trans, 10))))
lines = np.concatenate([om, trans])
lines = lines[(lines > 1.0) & (lines < 55.0)]
print(f"   spectral lines (singles+transitions) in (1,55): {len(lines)}")
# match statistic: for each zero, distance to nearest line
dists = [min(abs(lines - g)) for g in ZEROS]
print("   per-zero nearest-line distance:", np.array2string(np.array(dists), precision=4))
mean_d = np.mean(dists)
# random baseline: mean nearest-distance if lines were uniform in (1,55)
density = len(lines)/54.0
exp_d = 1.0/(2*density)  # mean dist to nearest of a Poisson field
print(f"   mean dist = {mean_d:.4f}   vs random baseline = {exp_d:.4f}   ratio = {mean_d/exp_d:.3f}")
print("   (ratio ~1 = no signal; <<1 = real spectroscopy)")

print()
print("B) BH momentum vocabulary, dressed, vs zeros")
ws = [np.sqrt(2), 2*np.sqrt(2), 3.0, 1.0, np.sqrt(5)]
vocab = {}
for w in ws:
    vocab[f"4w^2(D2,w={w:.3f})"] = 4*w*w
    vocab[f"w2(4+w2)^2/16(D4,w={w:.3f})"] = w*w*(4+w*w)**2/16.0
    vocab[f"(1+w^2)^2(D3,w={w:.3f})"] = (1+w*w)**2
hits = []
trials = 0
for name, v in vocab.items():
    for mult, mname in [(np.pi, "pi"), (np.pi/2, "pi/2")]:
        for dress, dname in [(1.0,"1"), (1-K,"1-K"), (1+K,"1+K")]:
            cand = v*mult*dress
            trials += 1
            for gi, g in enumerate(ZEROS):
                rel = abs(cand-g)/g
                if rel < 2e-5:
                    hits.append((name, mname, dname, cand, gi+1, rel*1e6))
print(f"   trials = {trials} candidates x 10 zeros = {trials*10} comparisons")
print(f"   expected false hits at 20ppm tolerance ~ {trials*10*2*2e-5*np.mean(ZEROS)/np.mean(np.diff(ZEROS)):.3f}")
for h in hits:
    print(f"   HIT: {h[0]} x {h[1]} x {h[2]} = {h[3]:.6f} ~ gamma_{h[4]}  ({h[5]:.2f} ppm)")
if not hits:
    print("   no hits within 20 ppm")

print()
print("C) look-elsewhere on gamma_1 = (9pi/2)(1-K)")
# how special is 0.55ppm given the vocabulary? count candidates within 1, 10, 100 ppm of ANY zero
for tol, lab in [(1e-6,"1ppm"),(1e-5,"10ppm"),(1e-4,"100ppm")]:
    c = 0
    for name, v in vocab.items():
        for mult in [np.pi, np.pi/2]:
            for dress in [1.0, 1-K, 1+K]:
                cand = v*mult*dress
                if any(abs(cand-g)/g < tol for g in ZEROS):
                    c += 1
    print(f"   candidates within {lab} of any zero: {c} / {trials}")
