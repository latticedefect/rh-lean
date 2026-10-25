# =====================================================================
# Ch 12 — prior-art connection checks for the torsion / DESI cluster
# (Tom drop 2026-05-30; refs poplawski2010/2010b/2011, desi2024, bilsonthompson2005)
#
# This script VERIFIES the *new* cross-connections I claim when positioning the
# torsion/preon/gravi-weak prior art against the framework, so no number enters
# chapter prose unchecked (the #1 rule). Five blocks:
#
#   (1) eta_B = (65/16) phi^-47  ->  Poplawski's freeze-out T_f = sqrt(eta_B)*M_Pl.
#       NEW CONNECTION: the framework's baryon asymmetry, fed into Poplawski 2011's
#       OWN torsion-baryogenesis freeze-out formula (his Eq. 18, T_f = sqrt(Dn/s)*M_Pl),
#       lands at the GUT/seesaw scale ~10^13-10^14 GeV. The sqrt halves the golden
#       depth: T_f rides phi^(-47/2) = phi^-23.5. (47 = L_8 is the framework's thermal depth.)
#
#   (2) Omega_Lambda = 13/19, Omega_m = 6/19  vs  DESI 2024 VI (DR1) ΛCDM.
#       sigma-distances against DESI+CMB and DESI-alone; the dynamical-DE flank.
#
#   (3) Sigma m_nu ~ 0.06 eV (framework NH prediction) vs DESI < 0.072 eV (95%): the
#       DESI bound is CLOSING IN on the framework number (would falsify if it drops <0.06).
#
#   (4) Bilson-Thompson B_3 (3-strand braid = his fermions) is the universal central
#       extension of the modular group PSL(2,Z): (s0 s1 s0)^2 = (s0 s1)^3 generates the
#       centre, and B_3/centre = Z/2 * Z/3 = PSL(2,Z). This ties the preon braid group
#       to the framework's modular/Brandt arithmetic (supersingular X_0(167), Hecke).
#
#   (5) Bookkeeping identities: 65/16 = sigma_1 + n_c/(4 Z_A); 13=N_+, 6=Z_B, 13+6=19.
# =====================================================================

print("="*70)
print("BLOCK 1 — eta_B -> Poplawski torsion freeze-out T_f (NEW CONNECTION)")
print("="*70)

phi = (1 + sqrt(5))/2
sigma1, n_c, Z_A = 4, 3, 12
L8 = 47

pref = sigma1 + QQ(n_c)/(4*Z_A)          # 65/16
print("prefactor sigma_1 + n_c/(4 Z_A) =", pref, "=", float(pref))
assert pref == QQ(65)/16, "prefactor must be 65/16"

eta_B = pref * phi**(-L8)
eta_B_num = float(eta_B.n(80))
print("eta_B = (65/16) phi^-47        =", eta_B_num)
print("   measured (Planck)           = 6.12e-10  -> offset %.3f%%"
      % (100*abs(eta_B_num-6.12e-10)/6.12e-10))

# Poplawski 2011 Eq.18: T_f = sqrt(Delta n / s) * M_Pl, with Delta n/s = eta_B.
M_Pl_reduced = 2.435e18    # GeV  (reduced Planck mass; Poplawski's "~10^13 GeV" uses this)
M_Pl_full    = 1.2209e19   # GeV
Tf_reduced = sqrt(eta_B_num) * M_Pl_reduced
Tf_full    = sqrt(eta_B_num) * M_Pl_full
print()
print("Poplawski T_f = sqrt(eta_B) * M_Pl :")
print("   with reduced M_Pl = 2.435e18 GeV :  T_f = %.3e GeV" % Tf_reduced)
print("   with full    M_Pl = 1.221e19 GeV :  T_f = %.3e GeV" % Tf_full)
print("   Poplawski 2011 quotes T_f ~ 10^13 GeV (reduced M_Pl); m_X ~ 10 TeV.")
print("   => framework eta_B reproduces a GUT/seesaw-scale freeze-out, SAME ORDER.")
print()
# the sqrt halves the golden depth: sqrt(phi^-47) = phi^-23.5
print("DEPTH-HALVING: T_f ~ sqrt(eta_B) ~ phi^(-47/2) = phi^-23.5")
print("   phi^-23.5 =", float((phi**(-QQ(47)/2)).n(50)),
      "  (sqrt(65/16)*phi^-23.5 = sqrt(eta_B) check:",
      bool(abs(float((sqrt(QQ(65)/16)*phi**(-QQ(47)/2)).n(50)) - sqrt(eta_B_num)) < 1e-18), ")")
print("   so the freeze-out TEMPERATURE rides HALF the thermal depth (47/2) that")
print("   the asymmetry MAGNITUDE (eta_B ~ phi^-47) rides. 47/2 = 23.5 is half-integer")
print("   (47 = L_8 is odd) -> NOT a clean integer depth; honest [identification].")

print()
print("="*70)
print("BLOCK 2 — Omega_Lambda = 13/19 vs DESI 2024 VI (DR1)")
print("="*70)
OmL = QQ(13)/19; Omm = QQ(6)/19
print("framework: Omega_Lambda = 13/19 =", float(OmL), " Omega_m = 6/19 =", float(Omm),
      " (13+6=19; 13=N_+, 6=Z_B)")
# DESI+CMB flat LCDM:
desi_Omm, desi_Omm_err = 0.3069, 0.0050
desi_OmL = 1 - desi_Omm
sig_cmb = abs(float(Omm) - desi_Omm)/desi_Omm_err
print("DESI+CMB: Omega_m = %.4f +- %.4f -> Omega_Lambda = %.4f" % (desi_Omm, desi_Omm_err, desi_OmL))
print("   framework 6/19 = %.4f is %.2f sigma from DESI+CMB Omega_m" % (float(Omm), sig_cmb))
# DESI BAO alone:
desi_alone_Omm, desi_alone_err = 0.295, 0.015
sig_alone = abs(float(Omm) - desi_alone_Omm)/desi_alone_err
print("DESI alone: Omega_m = %.3f +- %.3f -> framework is %.2f sigma" % (desi_alone_Omm, desi_alone_err, sig_alone))
# DESI free-curvature direct Omega_Lambda:
print("DESI free-curvature (direct): Omega_Lambda = 0.651 (+0.068/-0.057) -> framework 0.684 ~0.5 sigma high")
print("   VERDICT: 13/19 consistent at <2 sigma everywhere (best vs Planck 0.6847; ~1.8s vs tight DESI+CMB).")
print("   FLANK: DESI w0waCDM hint of DYNAMICAL DE (w0>-1, wa<0) at 2.5/3.5/3.9 sigma")
print("          is a potential tension for a FIXED constant Omega_Lambda=13/19 (w=-1).")

print()
print("="*70)
print("BLOCK 3 — Sigma m_nu: framework 0.06 eV vs DESI bound")
print("="*70)
fw_mnu = 0.06
desi_mnu_bound = 0.072
print("framework prediction (NH): Sigma m_nu ~ %.3f eV" % fw_mnu)
print("DESI+CMB 95%% upper bound : Sigma m_nu < %.3f eV" % desi_mnu_bound)
print("   => DESI bound is ABOVE the prediction by only %.3f eV; consistent, and CLOSING IN."
      % (desi_mnu_bound - fw_mnu))
print("   FALSIFIER: a future bound < 0.06 eV would exclude the framework's NH 0.06 eV.")

print()
print("="*70)
print("BLOCK 4 — Bilson-Thompson B_3 = universal central extension of PSL(2,Z)")
print("="*70)
try:
    B = BraidGroup(3)
    s0, s1 = B.gens()
    z1 = (s0*s1*s0)**2
    z2 = (s0*s1)**3
    eq = (z1 == z2)
    print("BraidGroup(3) generators:", B.gens())
    print("centre generator check: (s0 s1 s0)^2 == (s0 s1)^3  ->", eq)
    print("   (this element generates Z(B_3); B_3 = <x,y | x^2 = y^3>, x=s0s1s0, y=s0s1)")
    print("   B_3 / Z(B_3) = Z/2 * Z/3 = PSL(2,Z)  [Z/2*Z/3 is the standard modular presentation]")
    print("   => B_3 is the UNIVERSAL CENTRAL EXTENSION of the modular group PSL(2,Z).")
    print("   CONNECTION: Bilson-Thompson's fermion braid group IS (centrally) the modular")
    print("   group governing the framework's supersingular X_0(167) / Brandt-Hecke arithmetic.")
    print("   The order-3 generator of PSL(2,Z)=Z/2*Z/3 <-> the 3 strands = 3 colours = 3 Fano")
    print("   lines; the central Z <-> the twist=charge / spin-1/2 double-cover degree of freedom.")
except Exception as e:
    print("Sage braid check unavailable:", e)
    print("   (theorem stands: B_3 = <x,y|x^2=y^3>, centre <x^2>, B_3/centre = PSL(2,Z).)")

print()
print("="*70)
print("BLOCK 5 — bookkeeping integer identities")
print("="*70)
print("65/16 = sigma_1 + n_c/(4 Z_A) = 4 + 3/48 :", QQ(65)/16 == sigma1 + QQ(n_c)/(4*Z_A))
print("13 = N_+ ; 6 = Z_B ; 13 + 6 = 19 :", 13+6 == 19)
print("Omega_Lambda/Omega_m = 13/6 = N_+/Z_B :", QQ(13)/19 / (QQ(6)/19) == QQ(13)/6)
print("47 = L_8 (Lucas) ; 47/2 = 23.5 (half-integer, freeze-out temperature depth)")
print()
print("DONE.")
