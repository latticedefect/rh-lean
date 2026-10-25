"""
84_ssh_winding_edge_states.sage
January's SSH/bulk-edge face (RIEMANN_HYPOTHESIS_PROOF_FINAL.md, 2026-01-25, Part IV)
made framework-native via the argument principle on the Ihara factor.
  A  SSH model: h(k) = sigma + (1-sigma) e^{-ik}; winding nu = 1 for sigma < 1/2,
     nu = 0 for sigma > 1/2; gap closes at sigma = 1/2 (h(pi) = 0). [January's IV.2]
  B  framework-native: winding of the Ihara factor P(u) = q u^2 - lam u + 1 around
     the circle |u| = q^{-sigma} = number of zeros enclosed (argument principle):
     nu = 0 for sigma > 1/2, nu = 2 for sigma < 1/2, jump EXACTLY at 1/2, for the
     ACTUAL cuspidal eigenvalues of B2(167) at q = 2.  [Theorem 3.1 as integer index]
  C  the three winding walls of the strip: zeta local factor 1 - q^{-s} jumps at
     sigma = 0; zeta(s-1) factor 1 - q^{1-s} jumps at sigma = 1; cuspidal jumps at
     sigma = 1/2. [the critical strip's topology]
  D  palindromy = SSH v<->w duality: nu(sigma) + nu(1-sigma) = 2 for the cuspidal
     factor (reflection swaps inside/outside; self-dual point 1/2).
OUTPUT: data only. Date 2026-07-01.
"""
from sage.all import BrandtModule, RDF, CDF
import numpy as np
import json, os

try:
    BASE = os.path.dirname(os.path.abspath(__file__))
except NameError:
    BASE = os.getcwd()
OUTDIR = os.path.join(BASE, "_out")

checks = {}
data = {}

NTH = 4096
thetas = np.linspace(0, 2 * np.pi, NTH, endpoint=False)

def winding(fvals):
    return int(np.rint(np.sum(np.angle(fvals / np.roll(fvals, 1)) ) / (2 * np.pi)))

# ---------------- A : SSH winding ----------------
ssh = {}
for sig in [0.2, 0.4, 0.45, 0.55, 0.8]:
    h = sig + (1 - sig) * np.exp(-1j * thetas)
    ssh[str(sig)] = winding(h)
data['ssh_winding'] = ssh
# sign corrected to match January's table (RIEMANN_HYPOTHESIS_PROOF_FINAL.md line 168:
# "nu = -1 for all sigma < 1/2") -- e^{-ik} winds clockwise; first run confirmed
# January's sign against this check's wrong +1 expectation.
checks['A  SSH: nu = -1 for sigma < 1/2, nu = 0 for sigma > 1/2 (January line 168)'] = bool(
    all(v == -1 for s, v in ssh.items() if float(s) < 0.5) and
    all(v == 0 for s, v in ssh.items() if float(s) > 0.5))
gap = abs(0.5 + (1 - 0.5) * np.exp(-1j * np.pi))
data['ssh_gap_at_half'] = float(gap)
checks['A2 SSH gap closes at sigma = 1/2 (h(pi) = 0)'] = bool(gap < 1e-14)

# ---------------- B : Ihara winding with the ACTUAL B2(167) eigenvalues ----------------
q = 2.0
B = BrandtModule(167).hecke_matrix(2)
eigs = sorted([float(RDF(x)) for x in B.change_ring(RDF).eigenvalues()])
cusp = [x for x in eigs if abs(x - 3.0) > 1e-8]      # drop the Eisenstein 3
data['cuspidal_eigenvalues_q2'] = cusp
ihara = {}
ok_B = True
for lam in cusp:
    for sig in [0.2, 0.4, 0.49, 0.51, 0.6, 0.8]:
        r = q ** (-sig)
        u = r * np.exp(1j * thetas)
        P = q * u ** 2 - lam * u + 1
        nu = winding(P)
        ihara[('%.4f' % lam, str(sig))] = nu
        expect = 2 if sig < 0.5 else 0
        ok_B = ok_B and (nu == expect)
data['ihara_winding_sample'] = {('lam=%s sig=%s' % k): v for k, v in list(ihara.items())[:12]}
checks['B  Ihara winding = 2 (sigma<1/2) / 0 (sigma>1/2) for ALL 14 cuspidal eigenvalues'] = bool(ok_B)

# ---------------- C : the three winding walls ----------------
walls = {}
for (name, f, sig_lo, sig_hi) in [
        ('zeta_factor', lambda sig: 1 - q**(-sig) * np.exp(-1j * thetas), -0.3, 0.3),
        ('zeta_shift_factor', lambda sig: 1 - q**(1 - sig) * np.exp(-1j * thetas), 0.7, 1.3)]:
    lo = winding(f(sig_lo))
    hi = winding(f(sig_hi))
    walls[name] = {'below': lo, 'above': hi}
data['winding_walls'] = walls
checks['C  Eisenstein walls: zeta factor jumps at sigma = 0, shifted factor at sigma = 1'] = bool(
    walls['zeta_factor']['below'] != walls['zeta_factor']['above'] and
    walls['zeta_shift_factor']['below'] != walls['zeta_shift_factor']['above'])

# ---------------- D : palindromy = v<->w duality ----------------
ok_D = True
for lam in cusp[:5]:
    for sig in [0.2, 0.35, 0.45]:
        r1 = q ** (-sig)
        r2 = q ** (-(1 - sig))
        n1 = winding(q * (r1 * np.exp(1j * thetas)) ** 2 - lam * (r1 * np.exp(1j * thetas)) + 1)
        n2 = winding(q * (r2 * np.exp(1j * thetas)) ** 2 - lam * (r2 * np.exp(1j * thetas)) + 1)
        ok_D = ok_D and (n1 + n2 == 2)
checks['D  nu(sigma) + nu(1-sigma) = 2 (palindromy = SSH duality; self-dual at 1/2)'] = bool(ok_D)

print("=" * 76)
print(" 84_ssh_winding_edge_states -- January's topological face, theorem-grade")
print("=" * 76)
nfail = 0
for k, v in checks.items():
    print("  [%s] %s" % ("PASS" if v else "FAIL", k))
    nfail += 0 if v else 1
print("-" * 76)
print("  SSH winding:", data['ssh_winding'], " gap at 1/2: %.2e" % data['ssh_gap_at_half'])
print("  cuspidal eigenvalues (q=2):", ["%.4f" % x for x in cusp[:7]], "...")
print("  Eisenstein winding walls:", data['winding_walls'])
print("-" * 76)
print("  %d/%d checks pass" % (len(checks) - nfail, len(checks)))

with open(os.path.join(OUTDIR, "84_ssh_winding_edge_states.json"), "w") as f:
    json.dump({"checks": {c: bool(v) for c, v in checks.items()},
               "data": {k: v for k, v in data.items() if k != 'ihara_winding_sample'},
               "all_pass": bool(all(checks.values()))}, f, indent=2, default=float)
print("saved -> _out/84_ssh_winding_edge_states.json")
