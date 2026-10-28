# os_tables.py DATA_DIR -> tables.md (from os_<p>.json, os_photon_limit.json, os_diff_<p>.json)
import sys, json, os, glob
D = sys.argv[1]; L = []
def I(t): return "(%d, %d, %d)" % tuple(t)
L.append("## T1. Q^(2.5)_OS = Q^(2.5)(θg, g) on one-sided spans (supports in (0, a)); inertia (n+, n0, n−) against the one-sided L² Gram\n")
L.append("| level | p mod 108 | support | a | span | Q^OS inertia | λ_min | λ_max | λ_min half row | OS₊ (S side) | OS₋ (dual side) | Q_η^OS inertia | Q_η^OS λ_min / λ_max | Weil block of Q^(2.5) | Weil λ_min |")
L.append("|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|")
for p in (5003, 20021, 50021, 1013, 1091, 1571):
    f = os.path.join(D, "os_%d.json" % p)
    if not os.path.exists(f): continue
    d = json.load(open(f))
    for tag, R in d['res'].items():
        for spn in ('oscos', 'ossites'):
            r = R[spn]; q = r['QX_os']; e = r['Qeta_os']
            L.append("| %d | %d | %s | %.4f | %s | %s | %.4g | %.4g | %.4g | %s | %s | %s | %.3g / %.3g | %s | %.4g |" % (p, p % 108, tag, R['a'], spn, I(q['inertia']), q['lmin'], q['lmax'], q['lmin_halfrow'],
                     I(r['QX_osplus']['inertia']), I(r['QX_osminus']['inertia']), I(e['inertia']), e['lmin'], e['lmax'], I(r['QX_weil']['inertia']), r['QX_weil']['lmin']))
L.append("\n## T2. Termwise OS blocks (each term as it enters Q^(2.5); inertia, max |λ|; OS₊ / OS₋ inertia)\n")
L.append("| level | support | span | term | OS inertia | max abs λ | OS₊ inertia | OS₋ inertia |")
L.append("|---|---|---|---|---|---|---|---|")
for p in (5003, 20021, 50021, 1013, 1091, 1571):
    f = os.path.join(D, "os_%d.json" % p)
    if not os.path.exists(f): continue
    d = json.load(open(f))
    for tag, R in d['res'].items():
        for spn in ('oscos', 'ossites'):
            for nm, t in R[spn]['termwise'].items():
                if 'norm' not in t: continue
                L.append("| %d | %s | %s | %s | %s | %.3g | %s | %s |" % (p, tag, spn, nm, I(t['inertia']), t['norm'], I(t['osplus_inertia']), I(t['osminus_inertia'])))
L.append("\n## T3. Single S-comb terms −c_S(n) n^{−½} δ(t − log n) (OS block, oscos)\n")
L.append("| level | support | n | c_S(n) | OS inertia | λ_min | λ_max |")
L.append("|---|---|---|---|---|---|---|")
for p in (5003, 20021, 50021, 1571):
    f = os.path.join(D, "os_%d.json" % p)
    if not os.path.exists(f): continue
    d = json.load(open(f))
    for tag, R in d['res'].items():
        for n, t in R['oscos']['termwise']['-comb_S per n (first 8)'].items():
            L.append("| %d | %s | %s | %.4g | %s | %.3g | %.3g |" % (p, tag, n, t['c_S'], I(t['inertia']), t['lmin'], t['lmax']))
L.append("\n## T4. Controls (OS block; for the Gaussian also its Toeplitz/Weil-type block)\n")
L.append("| level | support | span | control | OS inertia | λ_min | λ_max | Toeplitz inertia |")
L.append("|---|---|---|---|---|---|---|---|")
for p in (5003, 20021, 50021):
    f = os.path.join(D, "os_%d.json" % p)
    if not os.path.exists(f): continue
    d = json.load(open(f))
    for tag, R in d['res'].items():
        for spn in ('oscos', 'ossites'):
            for nm, c in R[spn]['controls'].items():
                L.append("| %d | %s | %s | %s | %s | %.3g | %.3g | %s |" % (p, tag, spn, nm, I(c['os']['inertia']), c['os']['lmin'], c['os']['lmax'], I(c['weil']['inertia']) if 'weil' in c else ''))
f = os.path.join(D, "os_photon_limit.json")
if os.path.exists(f):
    d = json.load(open(f))
    L.append("\n## T5. Photon route, limit object Λ_* = Y^s Γ(s) L_*(s) (pole at s = 0, 1)\n")
    L.append("| support | a | span | Q_*^OS inertia | λ_min | λ_max | pole | arch | arch + pole | −comb_* | Weil block | Weil λ_min |")
    L.append("|---|---|---|---|---|---|---|---|---|---|---|---|")
    for tag, R in d.items():
        for spn in ('oscos', 'ossites'):
            r = R[spn]; t = r['terms']
            L.append("| %s | %.4f | %s | %s | %.4g | %.4g | %s | %s | %s | %s | %s | %.4g |" % (tag, R['a'], spn, I(r['Qstar_os']['inertia']), r['Qstar_os']['lmin'], r['Qstar_os']['lmax'],
                     I(t['pole(photon)']['inertia']), I(t['arch(K part)']['inertia']), I(t['arch+pole']['inertia']), I(t['-comb_*']['inertia']), I(r['Qstar_weil']['inertia']), r['Qstar_weil']['lmin']))
L.append("\n## T6. Does the OS block converge to Q_η's? max |λ| of differences (os_diff.py)\n")
L.append("| level | support | span | ‖OS(Q^(2.5) − Q_η)‖ | ‖OS(Q_η)‖ | ‖Weil(Q^(2.5) − Q_η)‖ | ‖Weil(Q_η)‖ | ‖OS(Γ − I_X)‖ | ‖OS(Γ)‖ |")
L.append("|---|---|---|---|---|---|---|---|---|")
for p in (5003, 20021, 50021):
    f = os.path.join(D, "os_diff_%d.json" % p)
    if not os.path.exists(f): continue
    d = json.load(open(f))
    for tag, R in d.items():
        for spn, r in R.items():
            L.append("| %d | %s | %s | %.4g | %.4g | %.4g | %.4g | %.4g | %.4g |" % (p, tag, spn, r['os_diff'], r['os_Qeta'], r['weil_diff'], r['weil_Qeta'], r['os_Gamma_minus_I'], r['os_Gamma']))
open(os.path.join(os.path.dirname(D.rstrip('/')), "tables.md"), "w").write("# h88_os -- tables (generated by scripts/os_tables.py from data/)\n\n" + "\n".join(L) + "\n")
print("ok", len(L))
