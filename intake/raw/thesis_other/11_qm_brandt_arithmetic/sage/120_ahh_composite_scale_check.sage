# 120_ahh_composite_scale_check.sage  (2026-09-05)
# AHH 2017 s5.3: a massive particle of spin >= 5/2 coupled to gravity needs "new particle states with a mass comparable to m".
# Framework objects at the cell's scale: per-constituent amplitude-level energy ~739 MeV and primon size a ~ 0.66 fm (Ch4 s4.1.7);
# glueballs m = N Lambda_QCD, N in {7, 8, 11, 12}, Lambda_QCD = 212.6 MeV (Ch9 s9.2.1).  Ratios only.  Also the AHH spin thresholds
# against the two readings of the cell's spin: J = hbar (4D shadow, Ch12) and J_i = 15 per plane (8D, Ch4 s4.1.4d).
import json, os
OUT = os.path.join(os.path.dirname(os.path.abspath(__file__)), "_out"); os.makedirs(OUT, exist_ok=True)
Lam = 212.6; E_const = 739.0; a_fm = 0.66
gl = {"f0(1500) mix": 7, "0++": 8, "2++": 11, "0-+": 12}
print("glueball m = N*Lambda_QCD vs per-constituent energy 739 MeV:")
rec = {"ratios": {}}
for k, N in gl.items():
    m = N*Lam; rec["ratios"][k] = {"N": N, "m_MeV": m, "m_over_739": m/E_const}
    print("  %-14s N=%2d  m = %7.1f MeV   m/739 = %.3f" % (k, N, m, m/E_const))
hbarc = 197.327
print("primon size 0.66 fm -> hbar c / a = %.1f MeV ; per-constituent 0.27 fm -> %.1f MeV" % (hbarc/a_fm, hbarc/(a_fm/15**(1/3.))))
rec["hbarc_over_a_MeV"] = hbarc/a_fm; rec["hbarc_over_a_const_MeV"] = hbarc/(a_fm/15**(1/3.))
print("AHH thresholds: elementary allowed for S <= 1 (photons), S <= 2 (gravitons); composite forced for S >= 3/2 (charged), S >= 5/2 (gravity)")
for name, J in [("4D shadow, J = hbar (Ch12)", 1), ("8D cell, J_i = 15 per plane", 15)]:
    print("  %-30s S = %2d : gravity-elementary allowed = %s" % (name, J, J <= 2))
rec["thresholds"] = {"J=1_elementary": True, "J=15_elementary": False}
with open(os.path.join(OUT, "120_ahh_composite_scale_check.json"), "w") as fh: json.dump(rec, fh, indent=1, default=int)
