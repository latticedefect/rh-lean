"""
381 — numerical tests of the Lean statements in RHClose.CasimirHinge, RHClose.CasimirTransport,
RHClose.CasimirPlaces (2026-09-23). Each row: statement name, inputs, left side, right side, |difference|.
"""
import json, mpmath as mp

mp.mp.dps = 40
OUT = "_out/381_casimir_weld_tests.jsonl"
open(OUT, "w").close()

def emit(row):
    with open(OUT, "a") as f:
        f.write(json.dumps(row) + "\n")
        f.flush()
    print(row["test"], row.get("input"), "diff=%s" % row["diff"])

def s(x):
    return mp.nstr(x, 25)

def Phi(u):
    tot = mp.mpf(0)
    for n in range(1, 60):
        term = (2 * mp.pi**2 * n**4 * mp.e**(mp.mpf(9) * u / 2) - 3 * mp.pi * n**2 * mp.e**(mp.mpf(5) * u / 2)) * mp.e**(-mp.pi * n**2 * mp.e**(2 * u))
        tot += term
        if abs(term) < mp.mpf(10)**(-60):
            break
    return tot

def xi(sv):
    sv = mp.mpc(sv)
    if abs(sv) < mp.mpf(10)**(-30) or abs(sv - 1) < mp.mpf(10)**(-30):
        return mp.mpf(1) / 2
    return sv * (sv - 1) / 2 * mp.pi**(-sv / 2) * mp.gamma(sv / 2) * mp.zeta(sv)

k0 = mp.re(mp.digamma(mp.mpf(1) / 4)) - mp.log(mp.pi)

# T1  archKernel_eq_archCasimir: Re psi(1/4 + i tau/2) - log pi  vs  k(0) + sum (C - 1/4)/((n+1/4)(C + 2n(2n+1)))
for tau in [mp.mpf("0.5"), mp.mpf("3.7"), mp.mpf("14.134725"), mp.mpf("40")]:
    lhs = mp.re(mp.digamma(mp.mpf(1) / 4 + 1j * tau / 2)) - mp.log(mp.pi)
    C = mp.mpf(1) / 4 + tau**2
    rhs = k0 + mp.nsum(lambda n: (C - mp.mpf(1) / 4) / ((n + mp.mpf(1) / 4) * (C + 2 * n * (2 * n + 1))), [0, mp.inf])
    emit({"test": "archKernel_eq_archCasimir", "input": {"tau": s(tau)}, "lhs": s(lhs), "rhs": s(rhs), "diff": s(abs(lhs - rhs))})

# T2  H_zero_eq_quarter_Xi_line: int_0^inf Phi(u) cos(z u) du  vs  xi(1/2 + i z)/4
for z in [mp.mpf(0), mp.mpf("1.3"), mp.mpf(5)]:
    lhs = mp.quad(lambda u: Phi(u) * mp.cos(z * u), [0, 1, 2, 4])
    rhs = xi(mp.mpf(1) / 2 + 1j * z) / 4
    emit({"test": "H_zero_eq_quarter_Xi_line", "input": {"z": s(z)}, "lhs": s(lhs), "rhs": s(mp.re(rhs)), "rhs_im": s(mp.im(rhs)), "diff": s(abs(lhs - rhs))})

# T3  cosTransform_polyaDensity: 2 int_0^inf 4 cosh(u/2) Phi(u) cos(z u) du  vs  xi(s - 1/2) + xi(s + 1/2), s = 1/2 + i z
for z in [mp.mpf(0), mp.mpf("1.3"), mp.mpf(5), mp.mpf("14.134725")]:
    lhs = 2 * mp.quad(lambda u: 4 * mp.cosh(u / 2) * Phi(u) * mp.cos(z * u), [0, 1, 2, 4])
    sv = mp.mpf(1) / 2 + 1j * z
    rhs = xi(sv - mp.mpf(1) / 2) + xi(sv + mp.mpf(1) / 2)
    emit({"test": "cosTransform_polyaDensity", "input": {"z": s(z)}, "lhs": s(lhs), "rhs": s(mp.re(rhs)), "rhs_im": s(mp.im(rhs)), "diff": s(abs(lhs - rhs))})

# T4  poleMoment_eq_ground_overlap on a sample even window g(w) = (1 - (2w/L)^2)^6 on |w| <= L/2
for L in [mp.mpf("0.8"), mp.mpf("2.2"), mp.mpf(6)]:
    g = lambda w, L=L: (1 - (2 * w / L)**2)**6 if abs(w) <= L / 2 else mp.mpf(0)
    lhs = mp.quad(lambda w: g(w) * mp.e**(-w / 2), [-L / 2, 0, L / 2])
    rhs = mp.quad(lambda w: g(w) * mp.cosh(w / 2), [-L / 2, 0, L / 2])
    emit({"test": "poleMoment_eq_ground_overlap", "input": {"L": s(L)}, "lhs": s(lhs), "rhs": s(rhs), "diff": s(abs(lhs - rhs))})

# T5  integral_exp_sq_deriv_eq: int e^u g'^2 = 1/4 int e^u g^2 + int e^u (g' + g/2)^2 on [-R, R]
for L in [mp.mpf("0.8"), mp.mpf(3)]:
    g = lambda w, L=L: (1 - (2 * w / L)**2)**6
    gp = lambda w, L=L: 6 * (1 - (2 * w / L)**2)**5 * (-8 * w / L**2)
    a, b = -L / 2, L / 2
    lhs = mp.quad(lambda u: mp.e**u * gp(u)**2, [a, 0, b])
    rhs = mp.quad(lambda u: mp.e**u * g(u)**2, [a, 0, b]) / 4 + mp.quad(lambda u: mp.e**u * (gp(u) + g(u) / 2)**2, [a, 0, b])
    emit({"test": "integral_exp_sq_deriv_eq", "input": {"L": s(L)}, "lhs": s(lhs), "rhs": s(rhs), "diff": s(abs(lhs - rhs))})

# T6  casimir_eq_bbm_sq at sample complex z
for zz in [mp.mpc("0.3", "7.1"), mp.mpc("0.5", "14.134725"), mp.mpc("0.9", "-2.2")]:
    lhs = zz * (1 - zz)
    rhs = ((1j * (2 * zz - 1))**2 + 1) / 4
    emit({"test": "casimir_eq_bbm_sq", "input": {"z": s(zz)}, "lhs": s(lhs), "rhs": s(rhs), "diff": s(abs(lhs - rhs))})

# T7  ramanujan_iff_casimir_floor on the actual B_2(167) spectrum; photon_off_circle
B = BrandtModule(167).hecke_matrix(2)
cp = B.charpoly()
roots = [r for r, m in cp.roots(RealField(200)) for _ in range(m)]
q = 2
bound = 2 * sqrt(RealField(200)(q))
for lam in sorted(roots):
    lam_mp = mp.mpf(str(lam))
    inside = abs(lam) <= bound
    row = {"test": "ramanujan_iff_casimir_floor", "input": {"q": int(q), "lambda": s(lam_mp)}, "within_2sqrtq": bool(inside)}
    if inside:
        theta = mp.acos(lam_mp / (2 * mp.sqrt(q))) / mp.log(q)
        ihara = 2 * mp.sqrt(q) * mp.cos(theta * mp.log(q))
        cas = mp.mpf(1) / 4 + theta**2
        row.update({"theta": s(theta), "casimir": s(cas), "casimir_ge_quarter": bool(cas >= mp.mpf(1) / 4), "diff": s(abs(ihara - lam_mp))})
    else:
        ihara_photon = 2 * mp.sqrt(q) * mp.cosh(mp.log(q) / 2)
        row.update({"ihara_at_casimir_0": s(ihara_photon), "diff": s(abs(ihara_photon - lam_mp))})
    emit(row)
