# sl_num2.py p : the edge theta predicted from the lattice table c_jm (nothing fitted) against the measured edge g = theta_S - 6 theta_eta
import sys, json, math
import numpy as np
sys.path.insert(0, "/private/tmp/claude-501/-Users-tomblackburn-Developer-rh-lean/2508b358-1889-4c9f-96ac-75d5c781ca21/scratchpad/exp_front_law")
import fl_common as fc
p = int(sys.argv[1])
J = json.load(open("sl_%d.json" % p))
rows = J["coef_over_sqrt_p108"]
JM = max(r["j"] for r in rows)
X = 2 * math.pi * math.sqrt(p) / 108; sq = math.sqrt(p / 108)
jj = np.array([r["j"] for r in rows], float); mm = np.array([r["m"] for r in rows], float)
cc = np.array([r["re"] for r in rows]) * sq; ci = np.array([r["im"] for r in rows])
def g_lat(u, mask=None):
    u = np.atleast_1d(u); m = np.ones(len(cc), bool) if mask is None else mask
    return np.array([np.sum(cc[m] * np.exp(-X * (jj[m] * x + mm[m] / x))) / x for x in u])
d = fc.load(p)
# usable range: truncation j, m <= JM gives error ~ e^{-X(JM u)}; and g_edge needs NMAX
us = np.exp(np.linspace(math.log(1 / 3), math.log(3), 61))
gm = fc.g_edge(d, us).real
gl = g_lat(us)
trunc = np.exp(-X * (JM + 1) * np.minimum(us, 1 / us)) / np.abs(gl) * np.abs(cc).max()
rel = np.abs(gl - gm) / np.abs(gm)
C = gm[30] * math.exp(2 * X)  # u = 1
c11 = cc[(jj == 1) & (mm == 1)][0]
# odd part at u = 2 (front_law fl_odd's reading of Delta = c14 - c41)
def godd(u): return 0.5 * (fc.g_edge(d, np.array([u]))[0].real - u ** -2 * fc.g_edge(d, np.array([1 / u]))[0].real)
def godd_lat(u, mask=None): return 0.5 * (g_lat(u, mask)[0] - u ** -2 * g_lat(1 / u, mask)[0])
c14 = cc[(jj == 1) & (mm == 4)][0]; c41 = cc[(jj == 4) & (mm == 1)][0]
two = ((jj == 1) & (mm == 4)) | ((jj == 4) & (mm == 1))
go_m = godd(2.0); go_l = godd_lat(2.0); go_two = godd_lat(2.0, two)
Delta_read = go_m / (0.5 * (math.exp(-X * (2 + 2)) - math.exp(-X * (8 + 0.5))) / 2)   # fl_odd's one-point reading (two shells only)
out = dict(p=p, X=X, JM=JM, max_rel_lattice_vs_measured=float(rel.max()), max_trunc_est=float(trunc.max()),
           C_measured=float(C), c11_lattice=float(c11), C_lattice_full=float(g_lat(1.0)[0] * math.exp(2 * X)),
           c14=float(c14), c41=float(c41), Delta_lattice=float(c14 - c41), godd2_measured=float(go_m), godd2_lattice=float(go_l),
           godd2_two_shell_only=float(go_two), Delta_onepoint_read_from_lattice_g=float(go_l / (0.5 * (math.exp(-4 * X) - math.exp(-8.5 * X)) / 2)),
           max_imag=float(np.abs(ci).max()))
print(json.dumps(out))
for k in (0, 10, 20, 30, 40, 50, 60):
    print("  u=%.4f  g measured %.12e  lattice %.12e  rel %.1e" % (us[k], gm[k], gl[k], rel[k]))
json.dump(out, open("num2_%d.json" % p, "w"), indent=1)
