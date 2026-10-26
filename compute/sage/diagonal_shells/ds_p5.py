# ds_p5.py : P5. c17 and c71 predicted from the lattice (sl_<p>.json, JM = 100, exact -> float) against a reading of the measured edge
# (exp_front_law/fl_common.g_edge on the cached rows, imported by path, unchanged) at the shell's own saddle u* (Bessel argument 2X sqrt(7)).
# Reading: R(u) = g(u) - [closed-form shells (1,1), (1,4), (4,1)];  r17 = R(u*) u* e^{X(u* + 7/u*)} at u* = sqrt 7;  r71 = R(u*) u* e^{X(7u* + 1/u*)} at u* = 1/sqrt 7.
# The identical reading is applied to the lattice series g_lat, so contamination by the other shells is shown, not hidden.
import sys, json, math
import numpy as np
sys.path.insert(0, "/private/tmp/claude-501/-Users-tomblackburn-Developer-rh-lean/2508b358-1889-4c9f-96ac-75d5c781ca21/scratchpad/exp_front_law")
import fl_common as fc
HERE = "/private/tmp/claude-501/-Users-tomblackburn-Developer-rh-lean/2508b358-1889-4c9f-96ac-75d5c781ca21/scratchpad/exp_diagonal_shells"
B = {5003: 17, 20021: 16}
out = {}
for p in (5003, 20021):
    J = json.load(open("%s/sl_%d.json" % (HERE, p))); rows = J["coef_over_sqrt_p108"]
    X = 2 * math.pi * math.sqrt(p) / 108; sq = math.sqrt(p / 108); b = B[p]
    jj = np.array([r["j"] for r in rows], float); mm = np.array([r["m"] for r in rows], float); cc = np.array([r["re"] for r in rows]) * sq
    def glat(u, mask=None):
        m = np.ones(len(cc), bool) if mask is None else mask
        return float(np.sum(cc[m] * np.exp(-X * (jj[m] * u + mm[m] / u))) / u)
    c11 = 4 * sq * math.cos(math.pi * b / 27); c14 = 8 * sq * math.cos(2 * math.pi * b / 27); c41 = -c14 / 2
    closed = lambda u: (c11 * math.exp(-X * (u + 1 / u)) + c14 * math.exp(-X * (u + 4 / u)) + c41 * math.exp(-X * (4 * u + 1 / u))) / u
    d = fc.load(p)
    res = {}
    for (j, m) in ((1, 7), (7, 1)):
        us = math.sqrt(m / j)
        gm = float(fc.g_edge(d, np.array([us]))[0].real); gl = glat(us)
        fac = us * math.exp(X * (j * us + m / us))
        r_meas = (gm - closed(us)) * fac; r_lat = (gl - closed(us)) * fac
        clat = float(cc[(jj == j) & (mm == m)][0])
        # the lattice's own decomposition of the reading: target shell + every other shell not removed
        others = ~(((jj == j) & (mm == m)) | ((jj == 1) & (mm == 1)) | ((jj == 1) & (mm == 4)) | ((jj == 4) & (mm == 1)))
        contam = glat(us, others) * fac
        # also a second point: the reading at u = u* e^{+-0.1}, to show the drift caused by contamination
        res["c%d%d" % (j, m)] = dict(u_star=us, c_lattice=clat, c_lattice_over_sqrt=clat / sq, reading_measured=r_meas, reading_lattice=r_lat,
                                    reading_meas_minus_lat_rel=abs(r_meas - r_lat) / abs(r_lat), contamination_from_other_shells=contam,
                                    reading_minus_c_lattice=r_meas - clat, g_measured=gm, g_lattice=gl, g_rel_diff=abs(gm - gl) / abs(gm))
    out[p] = dict(X=X, b=b, **res)
    print(p, json.dumps(res, indent=1))
json.dump({str(k): v for k, v in out.items()}, open("%s/p5.json" % HERE, "w"), indent=1)
