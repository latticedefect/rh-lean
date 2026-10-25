# =====================================================================
# ATTACK on open:orbit-split-is-the-matter-phase-transition (Ch 5 §5.5.8)
#
# Claim under test: the orbit-a/orbit-b spectral split is a genuine phase transition
# in the jitterbug order parameter, with a Landau (Mexican-hat) free energy whose
#   - symmetric saddle  = the vector-equilibrium cuboctahedron (t=1)  -> PHOTON side
#   - broken minima      = the icosahedral (shear/EM) and octahedral (compression/gravity) folds
# and whose fixed points reproduce the three rows of the closure table:
#   photon = the massless GOLDSTONE of the broken closure U(1);
#   lepton = the radial HIGGS mode, mass = the closure deficit (2pi/143 = electron, Ch 4 §4.3.4);
#   quark  = a defect carrying net colour -> no colour-singlet minimum alone -> confined.
#
# What is COMPUTATION vs MODEL is marked inline.
# =====================================================================

phi = (1 + sqrt(5))/2

print("="*68)
print("1. JITTERBUG GEOMETRY  [computation] — the order parameter's endpoints")
print("="*68)
# Fuller jitterbug, 12 vertices (Z_A kissing), edge length 1:
R_cubocta = QQ(1)                 # vector equilibrium (VE) = Higgs saddle = t_max
R_icosa   = sqrt(phi + 2)/2       # golden fold
R_octa    = 1/sqrt(2)             # full contraction
print(f"  R_cubocta (VE, t=1)      = {R_cubocta}                  (the symmetric saddle)")
print(f"  R_icosa  (golden fold)   = {R_icosa.n(8)}  = sqrt(phi+2)/2  golden? "
      f"{bool((R_icosa^2 - (phi+2)/4).simplify_full()==0)}")
print(f"  R_octa   (full contract) = {R_octa.n(8)}  = 1/sqrt(2)")
print(f"  -> contraction t = R/R_VE: VE t=1 > icosa t={R_icosa.n(4)} > octa t={R_octa.n(4)}")
print("  The VE is the MAX-radius/most-symmetric config = the unstable equilibrium")
print("  (Fuller: 'vector equilibrium' = zero net edge tension) = the Higgs saddle.")

print()
print("="*68)
print("2. LANDAU FREE ENERGY in the complex closure defect  d e^{i chi}  [model]")
print("="*68)
var('d a b', domain='positive')
# Mexican hat: symmetric point d=0 is the VE (closed braid, photon); unstable.
F(d) = -a/2*d^2 + b/4*d^4
dF = diff(F(d), d)
v = sqrt(a/b)                              # broken minimum (matter)
print("  F(d) = -a/2 d^2 + b/4 d^4   (d = |closure defect|, chi = its phase)")
print(f"  dF/dd = {dF}")
print(f"  stationary points: d=0 (VE/photon, F''<0 unstable) and d=v=sqrt(a/b) (matter)")
Fpp = diff(F(d), d, 2)
print(f"  F''(0)  = {Fpp.subs(d=0)}        -> d=0 UNSTABLE (saddle): the photon sits here")
print(f"  F''(v)  = {Fpp.subs(d=v).simplify_full()}     -> = 2a  : the RADIAL (Higgs) mode = MASS")
print("  PHASE mode chi (rotating around the hat brim) is FLAT -> massless GOLDSTONE = PHOTON.")
print("  => photon = Goldstone of the broken closure U(1); lepton = radial Higgs (massive).")
print("     This is WHY the photon is massless and why its coupling (the duty cycle) is alpha.")

print()
print("="*68)
print("3. FIX THE SCALE: lepton minimum = the framework closure deficit  [computation+ID]")
print("="*68)
v_e = 2*pi/143                              # electron deficit (Ch 4 §4.3.4: 428 = 429 - 1)
print(f"  electron closure deficit  v_e = 2pi/143 = {v_e.n(8)}")
print(f"  -> sets a/b = v_e^2 = {(v_e^2).n(8)};  Higgs(lepton) mass^2 = 2a = 2 b v_e^2")
print(f"  143 = Z_A^2 - 1 = 144 - 1 = NB6 - 1  (the cavity minus the closed mode)")
print(f"  the photon's cavity count is NB6 - b = 137 -> alpha = 1/137 is the Goldstone coupling")
print(f"     (duty cycle), amplitude sqrt(alpha)=1/sqrt(137).  d=0 photon couples at rate alpha.")

print()
print("="*68)
print("4. THE TWO CHANNELS = the two curvature directions at the saddle  [model]")
print("="*68)
print("  Off the VE there are two rolls: chi toward the ICOSAHEDRON (golden) = transverse SHEAR")
print("  = EM (alpha); chi toward the OCTAHEDRON = COMPRESSION = gravity. The hat is anisotropic")
print("  in chi: the two minima are the two elastic moduli of one substrate (Ch 12 §12.2).")
print("  Quark: a defect with NET colour cannot reach a colour-singlet minimum alone")
print("  (no closed-orbit in the hat) -> rolls forever -> CONFINED until colour-neutralised.")

print()
print("="*68)
print("VERDICT")
print("="*68)
print("  COMPUTATION: jitterbug endpoints (golden icosahedron); the Mexican-hat consequences")
print("    (d=0 unstable, Goldstone massless = photon, radial mass^2 = 2a).")
print("  IDENTIFICATION: that the substrate free energy IS this hat; that chi-shear=EM /")
print("    chi-compress=gravity; that the lepton minimum = 2pi/143.")
print("  STILL OPEN: derive a, b (hence the lepton mass scale) from B_2(167) — i.e. the")
print("    coefficients, not just the SHAPE. The shape (3 fixed points = photon/lepton/quark,")
print("    photon=Goldstone) is now forced by the model; the COEFFICIENTS remain to be derived.")
print("DONE.")

# =====================================================================
# 5. ATTACK ON THE COEFFICIENTS a,b  [computation — partly NEGATIVE, honest]
# =====================================================================
import math as _m
_phi=(1+5**0.5)/2; _pi=_m.pi
_ve = 2*_pi/143
print()
print("5. COEFFICIENTS a,b:")
print(f"   a/b = v_e^2 = (2pi/143)^2 = {_ve**2:.6e};  b/a = {1/_ve**2:.3f} = (143/2pi)^2")
print("   (143/2pi)^2 ~ 518 is NOT a clean framework integer -> a,b hide NO new structure:")
print("   a = the m_e anchor (the framework's ONE input; NOT derivable), b = a*(143/2pi)^2.")
print("   => the Landau hat adds ZERO free parameters beyond the deficit 143=NB6-1 and the anchor.")
print("   TOWER CHECK: muon/tau as deeper minima of the SAME hat would need deficit v_e*phi^n:")
for _nm,_n in [("muon",11.077),("tau",16.944)]:
    print(f"     {_nm}: v_e*phi^{_n} = {_ve*_phi**_n:.2f}  (> 2pi={2*_pi:.2f} -> IMPOSSIBLE)")
print("   => each lepton is its OWN closure cavity (primes 197/263/349, the Banach tower),")
print("      NOT a deeper well in one potential. The single hat is the ELECTRON's.")
print("   RESIDUAL: reduces to the EXISTING lepton-tower thread (why 2pi/143, why phi^n).")
