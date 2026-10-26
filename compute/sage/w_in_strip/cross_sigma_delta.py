# cross_sigma_delta.py -- NEW AT PACKAGING (not the agent's): the run's Sigma = c14 + c41 and Delta = c14 - c41 (read from g+(2) and g-(2) by the one-point readings of wis_mech.py and wis_shell.py) against the closed forms of the shell_lattice receipt
#     c11 = 4 sqrt(p/108) cos(pi b/27), c14 = 8 sqrt(p/108) cos(2 pi b/27), c41 = -c14/2,  b^2 = -p (mod 27), b = (p-1)/2 (mod 2),  so  Sigma = c14/2 = 4 sqrt(p/108) cos(2 pi b/27),  Delta = 3 c14/2 = 12 sqrt(p/108) cos(2 pi b/27),
#     and against the exact lattice coefficients stored by shell_lattice (data/sl_<p>.json, c_jm / sqrt(p/108) evaluated in double). Then, as a labelled extra, the two-term model of wis_mech.py (2C K_{s-1}(2X) + 2 Sigma cosh((s-1) log 2) K_{s-1}(4X))
#     is solved again from the measured off-line E+ zero with C = c11 and Sigma from the lattice, to see whether the model's zero moves.
# Usage (repository root):  sage -python compute/sage/w_in_strip/cross_sigma_delta.py [receipts/2026-10-26_w_in_strip/data folder holding mech.json, shell_5003.json, shell_20021.json]
# Inputs: compute/receipts/2026-10-26_shell_lattice/data/sl_5003.json, sl_20021.json; the run's mech.json and shell_<p>.json (default folder compute/receipts/2026-10-26_w_in_strip/data). Reads only.
import sys, os, json, math
sys.dont_write_bytecode = True
import mpmath as mp
DATA = sys.argv[1] if len(sys.argv) > 1 else os.path.join("compute", "receipts", "2026-10-26_w_in_strip", "data")
SL = os.path.join("compute", "receipts", "2026-10-26_shell_lattice", "data")
mech = json.load(open(os.path.join(DATA, "mech.json")))
for p in (5003, 20021):
    r = math.sqrt(p / 108.0); X = 2 * math.pi * math.sqrt(p) / 108
    bs = [b for b in range(54) if (b * b + p) % 27 == 0 and b % 2 == ((p - 1) // 2) % 2]; b = bs[0]
    c11 = 4 * r * math.cos(math.pi * b / 27); c14 = 8 * r * math.cos(2 * math.pi * b / 27); c41 = -c14 / 2
    Sig = c14 + c41; Del = c14 - c41
    L = {(x["j"], x["m"]): x["re"] for x in json.load(open(os.path.join(SL, "sl_%d.json" % p)))["coef_over_sqrt_p108"]}
    L11, L14, L41 = L[(1, 1)] * r, L[(1, 4)] * r, L[(4, 1)] * r
    sh = json.load(open(os.path.join(DATA, "shell_%d.json" % p)))
    Sig_run = mech[str(p)]["Sigma"]; Del_run = sh["Delta"]; Del_line = sh["Delta_line"][0]; C_run = sh["C"]
    print("p = %d (p mod 27 = %d, p mod 4 = %d, b = %d, sqrt(p/108) = %.6f, X = %.4f)" % (p, p % 27, p % 4, b, r, X))
    print("  closed form:   c11 = %.6f  c14 = %.6f  c41 = %.6f  Sigma = c14 + c41 = %.6f  Delta = c14 - c41 = %.6f" % (c11, c14, c41, Sig, Del))
    print("  shell_lattice: c11 = %.6f  c14 = %.6f  c41 = %.6f  Sigma = %.6f  Delta = %.6f   (exact table, data/sl_%d.json)" % (L11, L14, L41, L14 + L41, L14 - L41, p))
    print("  this run:      C = g(1)e^{2X} = %.6f  Sigma (from g+(2)) = %.6f  Delta (from g-(2)) = %.6f  Delta (from E-(1+2i)) = %.6f" % (C_run, Sig_run, Del_run, Del_line))
    print("  run / closed form - 1:   C %.2e   Sigma %.2e   Delta %.2e   (Delta from E-(1+2i): %.2e)" % (C_run / c11 - 1, Sig_run / Sig - 1, Del_run / Del - 1, Del_line / Del - 1))
    mp.mp.dps = 30
    zm = complex(*mech[str(p)]["z_measured"])
    f = lambda s, C, Sg: 2 * C * mp.besselk(s - 1, 2 * X) + 2 * Sg * mp.cosh((s - 1) * mp.log(2)) * mp.besselk(s - 1, 4 * X)
    z_run = complex(mp.findroot(lambda s: f(s, C_run, Sig_run), mp.mpc(zm)))
    z_lat = complex(mp.findroot(lambda s: f(s, c11, Sig), mp.mpc(zm)))
    t1 = abs(2 * c11 * mp.besselk(zm - 1, 2 * X)); t2 = abs(2 * Sig * mp.cosh((zm - 1) * mp.log(2)) * mp.besselk(zm - 1, 4 * X))
    print("  two-term model zero near the measured off-line E+ zero %.5f%+.5fi:  with the run's (C, Sigma): %.5f%+.5fi ;  with the lattice (c11, Sigma): %.5f%+.5fi ;  |term2/term1| there (lattice) %.3f" % (zm.real, zm.imag, z_run.real, z_run.imag, z_lat.real, z_lat.imag, float(t2 / t1)))
