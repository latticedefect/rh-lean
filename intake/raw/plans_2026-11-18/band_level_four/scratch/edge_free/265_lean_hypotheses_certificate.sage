"""
265_lean_hypotheses_certificate.sage (2026-09-02)

Discharges the hypotheses of `FiniteCertificate.headCertificate_of_finite`
(lean_rh_final/RiemannHypothesis/FiniteCertificate.lean) at a concrete
(x1, T, J): the finite block lambda from 259's arb Legendre pencil on
K_J = even polynomials of degree < 2J (same space, Legendre basis), and the
Lean-defined constants
  a = log(x1)/2, mu = k(T) - 2 S, Mbar = max(k(T) - k(0), 4 S),
  eps_c = sqrt(2a) 2 (T a)^{2J} / (2J)!,  eps_h = sqrt(2a) 2 (a/2)^{2J} / (2J)!,
  coshBound = sqrt(2a) cosh(a/2),
  C = 2 coshBound eps_h + T sqrt(2a) eps_c Mbar / pi,  delta = T eps_c^2 Mbar / pi,
as arb balls at `prec` bits. Checks hJ: (T a)^2 <= (2J+1)(2J+2)/2,
hJh: (a/2)^2 <= (2J+1)(2J+2)/2, hlam: lambda_cert > 0, hdelta: delta <= mu,
hS: C^2 <= lambda (mu - delta), each with ball upper/lower bounds.
Usage: sage -python 265_lean_hypotheses_certificate.sage x1num x1den T J prec N [mp_eig]
Receipt: appended to _out/265_lean_hypotheses_certificate.json
"""
import json, os, sys, time
import importlib.util, importlib.machinery
from sage.all import ComplexBallField, RealBallField, factorial

HERE = os.path.dirname(os.path.abspath(__file__))
os.makedirs("_out", exist_ok=True)  # PORT (2026-11-08): receipt under the working directory, as 259 does, not beside the script
OUT = os.path.join("_out", "265_lean_hypotheses_certificate.json")
out = json.load(open(OUT)) if os.path.exists(OUT) else {"runs": []}


def save():
    with open(OUT, "w") as f:
        json.dump(out, f, indent=1, default=str)


_loader = importlib.machinery.SourceFileLoader(
    "cert259", os.path.join(HERE, "259_ball_certificate_multi.sage"))
_spec = importlib.util.spec_from_loader("cert259", _loader)
c259 = importlib.util.module_from_spec(_spec)
_loader.exec_module(c259)


def lean_check(x1_num, x1_den, T_int, J, PREC, N, mp_eig=False):
    t0 = time.time()
    rep259 = c259.certify(x1_num, x1_den, T_int, J, PREC, N, mp_eig=mp_eig)
    RBF = RealBallField(PREC)
    CBF = ComplexBallField(PREC)
    PI = RBF.pi()
    LOGPI = PI.log()
    x1 = RBF(x1_num) / x1_den
    a = x1.log() / 2
    T = RBF(T_int)
    teeth = []
    S = RBF(0)
    for n in range(2, -(-x1_num // x1_den)):  # QUICK TEST edge_free: teeth n < x1 only (A_g(log x1) = 0 on level-x1 windows)
        p = c259.prime_power(n)
        if p is not None:
            teeth.append(n)
            S += RBF(p).log() / RBF(n).sqrt()
    kT = (CBF(RBF(1) / 4, T / 2).psi()).real() - LOGPI
    k0 = (RBF(1) / 4).psi() - LOGPI
    mu = kT - 2 * S
    Mbar = (kT - k0).max(4 * S)
    f2J = RBF(factorial(2 * J))
    sq2a = (2 * a).sqrt()
    eps_c = sq2a * (2 * (T * a) ** (2 * J) / f2J)
    eps_h = sq2a * (2 * (a / 2) ** (2 * J) / f2J)
    coshB = sq2a * (a / 2).cosh()
    C = 2 * coshB * eps_h + T * sq2a * eps_c * Mbar / PI
    delta = T * eps_c ** 2 * Mbar / PI
    lam_val = float(rep259.get("lam_cert_block", 0.0))
    lam = RBF(lam_val)
    bound = RBF((2 * J + 1) * (2 * J + 2)) / 2
    hJ = float(((T * a) ** 2).upper()) <= float(bound.lower())
    hJh = float(((a / 2) ** 2).upper()) <= float(bound.lower())
    hlam = lam_val > 0
    hdelta = float(delta.upper()) <= float(mu.lower())
    lhs = lam * (mu - delta)
    rhs = C * C
    hS = float(rhs.upper()) <= float(lhs.lower())
    rep = dict(
        x1=f"{x1_num}/{x1_den}", T=T_int, J=J, prec=PREC, N=N, mp_eig=mp_eig, teeth=teeth,
        block_status=rep259.get("status"), lam_cert_block=lam_val,
        lam_min_block_float=rep259.get("lam_min_block_float"),
        gershgorin_min_at_lam_cert=rep259.get("gershgorin_min_at_lam_cert"),
        a=str(a), Ta=str(T * a), mu=str(mu), k_T=str(kT), k_0=str(k0), S=str(S), Mbar=str(Mbar),
        eps_c=str(eps_c), eps_h=str(eps_h), coshBound=str(coshB), C=str(C), delta=str(delta),
        taylor_bound=str(bound), Ta_sq=str((T * a) ** 2), a_half_sq=str((a / 2) ** 2),
        schur_lhs=str(lhs), schur_rhs=str(rhs),
        hJ=hJ, hJh=hJh, hlam=hlam, hdelta=hdelta, hS=hS,
        all_hypotheses=bool(hJ and hJh and hlam and hdelta and hS),
        elapsed_s=time.time() - t0, rep259=rep259)
    return rep


if __name__ == "__main__":
    args = sys.argv[1:]
    num, den, T, J, PREC, N = (int(args[0]), int(args[1]), int(args[2]), int(args[3]),
                               int(args[4]), int(args[5]))
    mp_eig = (len(args) > 6 and args[6] == "1")
    r = lean_check(num, den, T, J, PREC, N, mp_eig=mp_eig)
    out["runs"].append(r)
    save()
    print(json.dumps({k: v for k, v in r.items() if k != "rep259"}, indent=1, default=str), flush=True)
