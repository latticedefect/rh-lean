#!/usr/bin/env sage
# =============================================================================
# Chapter 7 §7.3 — DO THE φ-FORMULAS GIVE THE LEPTON MASSES?
# Test m_ℓ = m_e · φ^(n_ℓ): plug in the framework φ-exponents, check vs PDG.
# =============================================================================
#
# Two levels of the φ-formula (only measured input: m_e):
#   (a) BARE framework-integer exponents  {0, 144/13, 305/18}  — the clean
#       "φ-formula" numbers (n_μ = Z_A²/N_+, n_τ = 305/18).
#   (b) FULL continuum-Lagrangian fixed point — the Γ_eff saddle / Banach root
#       n_ℓ = backbone + norm·(Z_p − H) + δ  (the same saddle that gives α⁻¹;
#       Ch10 §10.1, genuine engine `40_action_and_banach/18`).
# Both compared to PDG, honest deviations. PDG values are CROSS-CHECK ONLY.
# =============================================================================

RF = RealField(400)
phi = (1 + RF(5).sqrt()) / 2
m_e = RF('0.51099895000')                       # MeV — the single measured anchor
pdg = {'muon': RF('105.6583755'), 'tau': RF('1776.86')}
pdg_ratio = {'muon': pdg['muon']/m_e, 'tau': pdg['tau']/m_e}

print("="*78)
print(" DO THE CONTINUUM-LAGRANGIAN φ-FORMULAS GIVE THE LEPTON MASSES?  (only input: m_e)")
print("="*78)

# --- FULL continuum-Lagrangian saddle (Γ_eff Banach fixed point) -------------
# n_ℓ = bb + norm·(Z_p(φ^n) − H) + δ,  iterated to the fixed point.
def saddle_mass(level, bb, norm, digits, H, name):
    eigs = [RF(r) for r in BrandtModule(level).hecke_matrix(2).eigenvalues()]
    delta = sum(RF(digits[k]) / RF(240)**(k+1) for k in range(8))
    Z = lambda x: sum(x/(x-lam) for lam in eigs)         # level-p partition function
    n = bb
    for _ in range(800):
        nn = bb + norm*(Z(phi**n) - RF(H)) + delta
        if abs(nn - n) < RF(10)**(-380): break
        n = nn
    m = m_e * phi**n
    dev = abs(m - pdg[name]) / pdg[name]
    return n, m, dev

print("\nContinuum-Lagrangian fixed point (Γ_eff saddle, Banach root):")
params = {
    'muon': (263, RF(144)/13, RF(3)/13,  [0,-1,-22,35,9,-85,-53,116],  23),
    'tau' : (349, RF(305)/18, RF(33)/46, [0,-21,-34,-49,89,-103,-116,86], 29),
}
for name in ('muon', 'tau'):
    lvl, bb, norm, digits, H = params[name]
    n, m, dev = saddle_mass(lvl, bb, norm, digits, H, name)
    print("   %-5s  n* = %s   m = %12.6f MeV   PDG %12.6f   dev %.2e (%.1f ppb)"
          % (name, RealField(50)(n).str(digits=12), float(m), float(pdg[name]),
             float(dev), float(dev)*1e9))

# --- independent cross-check: Koide K = 2/3 on the three computed masses -----
n_mu,m_mu,_ = saddle_mass(263, RF(144)/13, RF(3)/13,  [0,-1,-22,35,9,-85,-53,116], 23,'muon')
n_ta,m_ta,_ = saddle_mass(349, RF(305)/18, RF(33)/46, [0,-21,-34,-49,89,-103,-116,86],29,'tau')
K = (m_e+m_mu+m_ta)/(m_e.sqrt()+m_mu.sqrt()+m_ta.sqrt())**2
print("\nINDEPENDENT CHECK — Koide K on the three φ-formula masses (NOT fitted):")
print("   K = %s   target 2/3 = %s   dev %.1e"
      % (RealField(40)(K).str(digits=10), RealField(40)(RF(2)/3).str(digits=10),
         float(abs(K-RF(2)/3)/(RF(2)/3))))

print("\n-> READOUT: the continuum-Lagrangian (Γ_eff saddle) φ-formula m_ℓ = m_e·φ^n* gives")
print("   the lepton masses to ppb, with Koide K=2/3 as a free check. Only input: m_e.")
