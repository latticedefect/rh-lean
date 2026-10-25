# 107_maass_spectrum_on_the_cover_vs_2adic.sage  (2026-09-05)
# Hartnoll-Yang's states are weight-0 Maass forms (archimedean principal series, parameter r).  Their counterpart on
# OUR cover would be the weight-0 Maass spectrum of Gamma_0(p).  LMFDB (fetched 2026-09-05, "Maass forms of weight 0
# on Gamma_0(N), N = 1..105") has no level 167 but has the golden-cascade rungs 23 and 67.  Transcribed below: the first
# 50 forms at each level (label, r, parity, Fricke sign).  Against them: the framework's place-2 parameters
# t_k = theta_k / log 2 (receipt 97) at 23, 67, 107, 167.  Tests: (a) Selberg: smallest r; (b) nearest-neighbour
# distance of each t_k to the Maass r's vs the expected distance for a random point at that density;
# (c) the 2x2 table parity x Fricke (root number of a level-N Maass form = parity sign x Fricke sign).  Data only.
import json, os
OUT = os.path.join(os.path.dirname(os.path.abspath(__file__)), "_out"); os.makedirs(OUT, exist_ok=True)
M23 = [(1,1.39333714,'odd',+1),(2,1.50612663,'odd',-1),(3,1.57958924,'even',+1),(4,1.93525049,'odd',-1),(5,2.43077741,'odd',-1),
 (6,2.46433387,'even',+1),(7,2.49362378,'odd',+1),(8,2.53213432,'even',+1),(9,2.61095996,'even',-1),(10,2.73627771,'odd',+1),
 (11,2.80791494,'odd',-1),(12,3.01662095,'even',-1),(13,3.23574197,'even',+1),(14,3.37233391,'odd',-1),(15,3.52025624,'even',-1),
 (16,3.52454363,'odd',+1),(17,3.58828508,'odd',+1),(18,3.70627053,'odd',-1),(19,3.81675523,'even',-1),(20,3.81892487,'odd',-1),
 (21,3.84003520,'even',+1),(22,3.91221753,'even',+1),(23,4.16025275,'even',+1),(24,4.19680364,'odd',-1),(25,4.23167066,'odd',+1),
 (26,4.30661013,'odd',-1),(27,4.43672242,'even',+1),(28,4.44033811,'even',+1),(29,4.50005039,'odd',+1),(30,4.50100759,'even',-1),
 (31,4.73923930,'odd',+1),(32,4.78525397,'odd',-1),(33,4.83751695,'odd',-1),(34,4.85889850,'even',-1),(35,4.88226240,'even',-1),
 (36,4.98487107,'odd',+1),(37,4.99908300,'odd',+1),(38,5.08831076,'odd',-1),(39,5.12456605,'even',-1),(40,5.20096677,'even',+1),
 (41,5.40643263,'even',+1),(42,5.41744667,'odd',+1),(43,5.43471654,'odd',-1),(44,5.44764770,'even',+1),(45,5.45756578,'even',-1),
 (46,5.46089191,'even',-1),(47,5.47798898,'odd',-1),(48,5.53549856,'odd',+1),(49,5.59306115,'odd',-1),(50,5.69667618,'even',+1)]
M67 = [(1,0.67759020,'odd',-1),(2,0.73138130,'odd',-1),(3,0.84247476,'even',+1),(4,1.01956016,'odd',+1),(5,1.17171372,'even',+1),
 (6,1.30968124,'odd',-1),(7,1.36115647,'even',-1),(8,1.37361414,'odd',-1),(9,1.52534813,'even',+1),(10,1.61385757,'even',+1),
 (11,1.65525940,'odd',-1),(12,1.69107441,'odd',+1),(13,1.75921601,'even',+1),(14,1.79204682,'odd',+1),(15,1.79615576,'even',+1),
 (16,1.82731794,'odd',-1),(17,1.86119529,'odd',+1),(18,1.86137336,'even',-1),(19,2.07979900,'even',-1),(20,2.09344983,'even',+1),
 (21,2.16138394,'odd',-1),(22,2.25785203,'odd',-1),(23,2.32265458,'even',-1),(24,2.32451585,'odd',+1),(25,2.35959005,'odd',-1),
 (26,2.43757553,'odd',None),(27,2.45889321,'odd',-1),(28,2.50773617,'even',-1),(29,2.58049244,'even',+1),(30,2.63000878,'even',+1),
 (31,2.64252932,'even',+1),(32,2.67846495,'even',-1),(33,2.68617909,'odd',-1),(34,2.69561498,'even',+1),(35,2.70319167,'odd',+1),
 (36,2.73815892,'even',-1),(37,2.76711452,'odd',None),(38,2.76748008,'odd',None),(39,2.87984457,'odd',None),(40,2.90355261,'odd',+1),
 (41,2.91717434,'even',+1),(42,2.94664541,'odd',-1),(43,3.05313125,'odd',-1),(44,3.06172069,'even',-1),(45,3.10874351,'odd',None),
 (46,3.12523730,'even',+1),(47,3.17785691,'even',+1),(48,3.20048032,'odd',None),(49,3.22753999,'odd',-1),(50,3.22929657,'even',+1)]
totals = {23: 628, 67: 296}
rec = {"source": "LMFDB Maass forms, levels 23 and 67, first 50 by spectral parameter, fetched 2026-09-05", "levels_available": "1..105 (35416 forms); no level 167"}
def our_t(p):
    B = BrandtModule(p).hecke_matrix(2); n = B.nrows()
    ev = sorted([RDF(x) for x in B.change_ring(RDF).eigenvalues()], reverse=True)
    return [float(acos(l/(2*sqrt(2.0)))/log(2.0)) for l in ev if abs(l-3) > 1e-9 and abs(l) <= 2*sqrt(2.0)]
for p, M in ((23, M23), (67, M67)):
    rs = [m[1] for m in M]; rmax = rs[-1]
    dens = len(rs)/(rmax - rs[0]); spacing = 1/dens
    print("=== level %d : %d Maass forms in LMFDB; first 50 span r in [%.4f, %.4f]; mean spacing %.4f" % (p, totals[p], rs[0], rmax, spacing))
    print("  (a) smallest r = %.6f  ->  lambda_1 = 1/4 + r^2 = %.4f  (Selberg 1/4: holds, far above)" % (rs[0], 0.25 + rs[0]**2))
    ts = our_t(p); print("  our place-2 parameters t_k at level %d:" % p, [round(t, 4) for t in ts])
    hits = []
    for t in ts:
        if t > rmax: print("     t = %.4f beyond the listed range" % t); continue
        j, d = min(((i, abs(t - r)) for i, r in enumerate(rs)), key=lambda x: x[1])
        exp_d = spacing/4    # mean distance of a random point to the nearest of a set with that spacing
        print("     t = %.4f : nearest r = %.6f (%s, Fricke %s), |t - r| = %.4f ; expected for a random point %.4f ; ratio %.2f"
              % (t, rs[j], M[j][2], M[j][3], d, exp_d, d/exp_d))
        hits.append((t, rs[j], M[j][2], M[j][3], d, exp_d))
    tab = {}
    for m in M:
        if m[3] is None: continue
        tab[(m[2], m[3])] = tab.get((m[2], m[3]), 0) + 1
    print("  (c) parity x Fricke among the first 50 (root number = parity sign x Fricke):", {"%s,Fricke %+d" % k: v for k, v in tab.items()})
    rec[str(p)] = {"first50": M, "spacing": spacing, "our_t": ts, "nearest": hits, "parity_fricke_table": {"%s,%s" % k: v for k, v in tab.items()}}
print("\nDictionary (stated, not computed): HY states = weight-0 Maass forms: archimedean principal series r_k, every finite place unramified,")
print("  Ramanujan |c_p| <= 2 ASSUMED.  Ours = weight-2 holomorphic newforms on Gamma_0(167): archimedean discrete series (no continuous")
print("  parameter), place 2 unramified with Deligne |a_2| <= 2 sqrt 2 (theorem) giving t_k, place 167 Steinberg (root number).")
print("  The t_k are Satake parameters at 2, not Wheeler-DeWitt energies; the WDW energies on the cover are the Maass r's above, unrelated to t_k.")
with open(os.path.join(OUT, "107_maass_spectrum_on_the_cover_vs_2adic.json"), "w") as fh: json.dump(rec, fh, indent=1, default=str)
