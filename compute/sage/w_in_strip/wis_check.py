# wis_check.py -- verification of the node quadrature: (a) band-edge continuity, (b) mpmath Lean three-piece form at s and 2-s and
# the incomplete-Gamma closed form of E+-, at points in the strip, (c) the line test against the receipt's float EdgeMellin
# (E+ = Re E, E- = i Im E on Re s = 1).   Usage: sage -python wis_check.py p  -> check_<p>.json/.log
import sys, json, math, time; sys.dont_write_bytecode = True
import numpy as np, fl_common as F, wis_common as W
p = int(sys.argv[1]); LOG = open("check_%d.log" % p, "w"); T0 = time.time()
def say(s): s = "[p=%d %6.1fs] %s" % (p, time.time() - T0, s); print(s, flush=True); LOG.write(s + "\n"); LOG.flush()
d = F.load(p); Q = W.Epm("nodes_eta_%d.npz" % p); out = {}
# (a) band edges: both neighbouring rays at the shared t, sigma in {0.2, 1, 1.8}
cont = []
for k in range(len(Q.bands) - 1):
    t = Q.bands[k][1]
    for sg in (0.2, 1.0, 1.8):
        a = Q.at([sg + 1j * t], k=k); b = Q.at([sg + 1j * t], k=k + 1)
        cont.append((t, sg, float(abs(a[0][0] - b[0][0]) / abs(b[0][0])), float(abs(a[1][0] - b[1][0]) / abs(b[1][0]))))
say("(a) band-edge continuity, max rel diff E+ %.2e, E- %.2e" % (max(c[2] for c in cont), max(c[3] for c in cont)))
out["continuity"] = cont
# (b) mpmath
pts = [1 + 2j, 1 + 7j, 0.5 + 3j, 1.5 + 10j, 0.3 + 15j, 1 + 22j, 0.7 + 31j, 1.8 + 38j]
rows = []
for s in pts:
    Es, E2, Ep, Em, Ep2, Em2 = W.mp_refs(d, s)
    P, M = Q.at([s])
    r = dict(s=[s.real, s.imag], Eplus_nodes=[P[0].real, P[0].imag], Eminus_nodes=[M[0].real, M[0].imag],
             Eplus_mp_closed=[Ep.real, Ep.imag], Eminus_mp_closed=[Em.real, Em.imag],
             rel_plus_nodes_vs_closed=float(abs(P[0] - Ep) / abs(Ep)), rel_minus_nodes_vs_closed=float(abs(M[0] - Em) / abs(Em)),
             rel_plus_closed_vs_lean=float(abs(Ep - Ep2) / abs(Ep)), rel_minus_closed_vs_lean=float(abs(Em - Em2) / abs(Em)),
             rel_E_nodes_vs_lean=float(abs(P[0] + M[0] - Es) / abs(Es)))
    rows.append(r)
    say("(b) s=%s: |E+|=%.3e |E-|=%.3e | nodes vs closed: + %.1e - %.1e | closed vs Lean(s),Lean(2-s): + %.1e - %.1e | E nodes vs Lean %.1e"
        % (s, abs(Ep), abs(Em), r["rel_plus_nodes_vs_closed"], r["rel_minus_nodes_vs_closed"], r["rel_plus_closed_vs_lean"], r["rel_minus_closed_vs_lean"], r["rel_E_nodes_vs_lean"]))
out["mp"] = rows
# (c) line test against the receipt's float EdgeMellin
tt = np.arange(0.1, 40.0, 0.1); E = F.E_line(d, tt)
P, M = Q.at(1 + 1j * tt)
lt = dict(max_rel_Eplus_minus_ReE=float(np.max(np.abs(P - E.real) / np.abs(E))), max_rel_Eminus_minus_iImE_over_absE=float(np.max(np.abs(M - 1j * E.imag) / np.abs(E))),
          max_ImEplus_over_absEplus=float(np.max(np.abs(P.imag) / np.abs(P))), max_ReEminus_over_absEminus=float(np.max(np.abs(M.real) / np.abs(M))),
          median_rel_Eminus_vs_iImE=float(np.median(np.abs(M - 1j * E.imag) / np.abs(M))))
say("(c) line: |E+ - Re E|/|E| max %.1e; |E- - i Im E|/|E| max %.1e (median rel to |E-| %.1e); |Im E+|/|E+| max %.1e; |Re E-|/|E-| max %.1e"
    % (lt["max_rel_Eplus_minus_ReE"], lt["max_rel_Eminus_minus_iImE_over_absE"], lt["median_rel_Eminus_vs_iImE"], lt["max_ImEplus_over_absEplus"], lt["max_ReEminus_over_absEminus"]))
out["line"] = lt
json.dump(out, open("check_%d.json" % p, "w"), indent=1)
