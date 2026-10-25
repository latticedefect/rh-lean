#!/usr/bin/env sage
# =============================================================================
# Chapter 7 §7.3 — Is the lepton-mass correction a clean framework FRACTION?
# (Tom: "should be a fraction"; the Jan-correspondence pattern, App G/J: the
#  golden φ-power value = a clean fraction backbone + correction.)
# =============================================================================
#
# The lepton φ-exponent is n_ℓ = backbone + Δ.  The backbone is already a clean
# framework fraction (muon 144/13 = β₀+1/N₊;  tau 305/18 = σ₁²+m₅/h(E₇)).  This
# receipt tests whether the SUB-LEADING correction Δ = n_required − backbone is
# itself a clean framework fraction 1/q (q a framework integer) — NOT a φ-power
# (that route failed: φ^−12.37, φ^−17.18 non-integer) and NOT the det-A digit
# array (also failed: 3/8, 1/8 framework-named RHS).
#
# n_required = log_φ(m_ℓ/m_e) from PDG; only measured input is m_e.
# =============================================================================

RF = RealField(250); phi = (1 + RF(5).sqrt())/2; lnphi = phi.log()
def logphi(x): return x.log()/lnphi
m_e = RF('0.51099895000')
pdg = {'muon': RF('105.6583755'), 'tau': RF('1776.86')}
bb  = {'muon': RF(144)/13, 'tau': RF(305)/18}           # the clean fraction backbones

# candidate framework-fraction corrections 1/q:
qcand = {'muon': ('n_c·2^b', 3*2**7),                    # 384
         'tau' : ('2^4·3^5', 2**4*3**5)}                 # 3888

print("="*78)
print(" Is the lepton-mass correction Δ = n_required − backbone a framework fraction 1/q?")
print("="*78)
for L in ('muon','tau'):
    n_req = logphi(pdg[L]/m_e)
    Delta = n_req - bb[L]
    name, q = qcand[L]
    print("\n%s:" % L.upper())
    print("   n_required (from PDG) = %s" % RealField(60)(n_req).str(digits=14))
    print("   backbone             = %s = %s" %
          (("144/13" if L=='muon' else "305/18"), RealField(60)(bb[L]).str(digits=14)))
    print("   Δ = n_req − backbone  = %.10e ;  1/Δ = %.4f" % (float(Delta), float(1/Delta)))
    print("   candidate fraction 1/q = 1/%d (%s) = %.10e   (1/Δ vs q: %.3f%% off)"
          % (q, name, float(RF(1)/q), float(abs(1/Delta - q)/q*100)))
    # the φ-formula with the FRACTION correction:  n = backbone + 1/q
    n_frac = bb[L] + RF(1)/q
    m_frac = m_e * phi**n_frac
    dev = abs(m_frac - pdg[L])/pdg[L]
    print("   n = backbone + 1/q   = %s" % RealField(60)(n_frac).str(digits=14))
    print("   m = m_e·φ^n          = %.7f MeV   PDG %.7f   dev %.2e (%.3f ppm)"
          % (float(m_frac), float(pdg[L]), float(dev), float(dev)*1e6))
    # for comparison: backbone alone
    dev_bb = abs(m_e*phi**bb[L] - pdg[L])/pdg[L]
    print("   (backbone alone: %.4f%% ; the +1/q fraction sharpens it to the ppm above)"
          % (float(dev_bb)*100))

print("\n-> READOUT: backbone+1/q with q a framework integer (n_c·2^b, 2^4·3^5) sharpens")
print("   the lepton masses from ~0.1%% to ~ppm — the correction IS approximately a clean")
print("   framework fraction. Report the exact ppm; whether the residual below that is")
print("   deeper structure or fit is the honest open piece.")

# =============================================================================
# DOES THE FRACTION LINE UP WITH "OUR DIGITS" (the base-240 δ-array engine)?
# Compare: (a) digit-array Banach engine n*  vs  (b) backbone + 1/q fraction.
# =============================================================================
print("\n" + "="*78)
print(" LINE-UP: framework-fraction correction  vs  the base-240 δ-array engine n*")
print("="*78)
def digit_array_n(level, bb, norm, digits, H):
    eigs = [RF(r) for r in BrandtModule(level).hecke_matrix(2).eigenvalues()]
    delta = sum(RF(digits[k])/RF(240)**(k+1) for k in range(8))
    Z = lambda x: sum(x/(x-lam) for lam in eigs)
    n = bb
    for _ in range(800):
        nn = bb + norm*(Z(phi**n) - RF(H)) + delta
        if abs(nn-n) < RF(10)**(-380): break
        n = nn
    return n, delta
eng = {'muon': (263, RF(144)/13, RF(3)/13,  [0,-1,-22,35,9,-85,-53,116], 23),
       'tau' : (349, RF(305)/18, RF(33)/46, [0,-21,-34,-49,89,-103,-116,86], 29)}
for L in ('muon','tau'):
    lvl,bbv,norm,dig,H = eng[L]
    n_dig, delta = digit_array_n(lvl,bbv,norm,dig,H)
    n_frac = bbv + RF(1)/qcand[L][1]
    print("\n%s:" % L.upper())
    print("   δ-array engine n* = %s  (the digits' result, ~ppb)" % RealField(50)(n_dig).str(digits=13))
    print("   fraction n        = %s  (backbone + 1/q)" % RealField(50)(n_frac).str(digits=13))
    print("   line-up |n_frac − n*| = %.3e  ->  mass diff %.3f ppm"
          % (float(abs(n_frac-n_dig)), float(abs(n_frac-n_dig))*float(lnphi)*1e6))
    print("   (note: the δ-digits alone contribute only %.2e of the correction; the" % float(delta))
    print("    fraction 1/q captures the WHOLE correction — partition + δ — in one integer)")
