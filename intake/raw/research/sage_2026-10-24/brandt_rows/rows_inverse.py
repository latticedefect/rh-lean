# Stages 3b, 4, 5: Moebius-inverted row data, smoothed sums, sieve ratios, Deligne comparison.
# Usage: sage -python rows_inverse.py p        (reads rows_<p>.npz from rows_identities.sage)
# Rows: r = 0 (trivial, full pairing G_0, photon included), '0c' (trivial, cusp part), 1 (eta), 2 (eta-bar; G_2 = G_1
# exactly, so row 2 repeats row 1 and is counted again in every sum over rows).
# mu_r = Dirichlet inverse of G_r(n)/G_r(1), n <= NMAX (= 160 N + 200 or N^2 + 50, as in tighten.sage; the kernel needs
# n well past the window). Smoothed sum  s_r(x; T) = sum_n mu_r(n) n^{-iT} K(x/n),
# K(y) = y^{5/6} exp(-(log y)^2/4) / (2 sqrt pi)  (OpenAI's kernel; T = complex-time shift of the centre, as tighten.sage).
# x: 30 points log-spaced on [2, N].
import sys, json, math
import numpy as np
p = int(sys.argv[1])
Z = np.load("rows_%d.npz" % p)
N = int(Z["window"]); NMAX = int(Z["NMAX"])
G = Z["G"]; cusp = Z["cusp"]; cm = Z["cm"]; dn = Z["dn"]; aeta = Z["aeta"]
out = {}
def say(*a): print("[p=%d]" % p, *a, flush=True)

def dir_inverse(a, M):
    a = np.asarray(a, dtype=float); inv = np.zeros(M + 1); inv[1] = 1.0 / a[1]
    # inv[n] = -(1/a1) sum_{d | n, d > 1} a[d] inv[n/d]; accumulate by multiples
    acc = np.zeros(M + 1)
    for n in range(2, M + 1):
        inv[n] = -acc[n] / a[1] - a[n] * inv[1] / a[1]
        # push contributions of inv[n] to multiples m = n*d (d >= 2): acc[n*d] += a[d] * inv[n]
        d = np.arange(2, M // n + 1)
        if d.size: acc[n * d] += a[d] * inv[n]
    return inv
seqs = {"0": G[0][0].real, "0c": cusp[0], "1": G[1][1].real, "2": G[2][2].real}
mu = {k: dir_inverse(v / v[1], NMAX) for k, v in seqs.items()}
mu_L = dir_inverse(np.concatenate([aeta[:1], aeta[1:]]), NMAX)  # 1/L(eta) coefficients (limit object)
cmr = {"0": float(cm[0]), "0c": float(cm[0]), "1": float(cm[1]), "2": float(cm[2])}
# sanity: mu_1 = mu_L on the window
say("mu_eta(n) = (1/L(eta))_n for n <= N: max dev %.1e; first n with dev > 1e-9: %s" % (
    np.max(np.abs(mu["1"][1:N + 1] - mu_L[1:N + 1])),
    next((n for n in range(1, NMAX + 1) if abs(mu["1"][n] - mu_L[n]) > 1e-9), None)))
for k in ("0", "0c", "1"):
    rng = [(2 ** j, min(2 ** (j + 1), NMAX)) for j in range(0, int(math.log2(NMAX)) + 1) if 2 ** j <= NMAX]
    say("row %s: max |mu(n)| on dyadic blocks: %s" % (k, " ".join("[%d,%d):%.3g" % (a, b, np.max(np.abs(mu[k][a:b]))) for a, b in rng)))
say("1/L(eta): max |mu_L(n)| on dyadic blocks: %s" % " ".join("[%d,%d):%.3g" % (a, b, np.max(np.abs(mu_L[a:b]))) for a, b in
                                                            [(2 ** j, min(2 ** (j + 1), NMAX)) for j in range(0, int(math.log2(NMAX)) + 1)]))

n = np.arange(NMAX + 1, dtype=float); n[0] = 1.0; logn = np.log(n)
xg = np.exp(np.linspace(math.log(2.0), math.log(float(N)), 30))
def Kmat_for(xs, M):
    ly = np.log(xs)[:, None] - logn[None, :M + 1]
    Km = np.exp((5.0 / 6.0) * ly - ly * ly / 4.0) / (2.0 * math.sqrt(math.pi)); Km[:, 0] = 0.0
    return Km
Km = Kmat_for(xg, NMAX)
A = np.vstack([np.log(xg), np.ones_like(xg)]).T
Ts = (0.0, 3.0, 6.5, 10.0)
rows_all = ["0", "1", "2"]
tab3 = []
say("--- step 3b: smoothed inverse sums s_r(x;T), x in [2, %d] (30 points)" % N)
sums = {}
for T in Ts:
    ph = np.exp(-1j * T * logn)
    for k in ("0", "0c", "1", "2", "L"):
        m = mu_L if k == "L" else mu[k]
        s = Km @ (m * ph)
        s_half = Kmat_for(xg, NMAX // 2) @ (m[:NMAX // 2 + 1] * ph[:NMAX // 2 + 1])
        s_win = Kmat_for(xg, N) @ (m[:N + 1] * ph[:N + 1])
        sums[(k, T)] = s
        a = np.abs(s)
        e = float(np.linalg.lstsq(A, np.log(a), rcond=None)[0][0])
        R = {dlt: float(np.max(a / xg ** (0.5 - dlt))) for dlt in (0.0, 0.1, 0.2)}
        triv = np.abs(Km) @ np.abs(m)
        rec = dict(row=k, T=T, exponent=e, R0=R[0.0], R01=R[0.1], R02=R[0.2],
                   trunc_rel=float(np.max(np.abs(s - s_half) / a)), tail_beyond_N_rel=float(np.max(np.abs(s - s_win) / a)),
                   over_trivial_max=float(np.max(a / triv)), over_trivial_at_N=float(a[-1] / triv[-1]), absmax=float(a.max()), at_N=float(a[-1]))
        tab3.append(rec)
        say("row %-2s T=%4.1f: exponent %+.3f | R_0 %.4f R_0.1 %.4f R_0.2 %.4f | |s(N)| %.4g | |s|/sum|mu K| max %.3g | "
            "at x=N %.3g | trunc NMAX/2 rel %.1e | share from n>N (rel) %.2f" % (k, T, e, R[0.0], R[0.1], R[0.2], a[-1], rec["over_trivial_max"], rec["over_trivial_at_N"],
                                                                rec["trunc_rel"], rec["tail_beyond_N_rel"]))
# the row-family sum
say("--- sum over rows r = 0, 1, 2 of |s_r|^2 against (p+N) * sum_r sum_n |mu_r(n) K(x/n)|^2 [sieve-normalized, a_n = mu K]"
    " and against (p+N) * sum_r sum_{n<=N} |mu_r(n)|^2 [literal]")
tabS = []
for T in Ts:
    d1L = float(np.max(np.abs(sums[("1", T)] - sums[("L", T)]) / np.abs(sums[("L", T)])))
    say("T=%4.1f: level row eta vs 1/L(eta) (OpenAI-type signal, c = 0): max_x |s_eta - s_L|/|s_L| = %.2e" % (T, d1L))
for fam, rws in (("rows {0,1,2}", rows_all), ("rows {0c,1,2} (photon removed from the trivial row)", ["0c", "1", "2"])):
  say("family %s:" % fam)
  for T in Ts:
    Q = sum(np.abs(sums[(k, T)]) ** 2 for k in rws)
    den_a = (p + N) * sum((np.abs(Km) ** 2) @ (mu[k] ** 2) for k in rws)
    den_b = (p + N) * sum(float(np.sum(mu[k][1:N + 1] ** 2)) for k in rws)
    ra = Q / den_a; rb = Q / den_b
    eQ = float(np.linalg.lstsq(A, np.log(Q), rcond=None)[0][0])
    tabS.append(dict(family=fam, T=T, expQ=eQ, ratio_sieve_max=float(ra.max()), ratio_sieve_median=float(np.median(ra)),
                     ratio_literal_max=float(rb.max()), ratio_literal_at_N=float(rb[-1]), Q_at_N=float(Q[-1])))
    say("T=%4.1f: sum_r |s_r|^2 exponent in x %+.3f (i.e. |s| ~ x^%.3f) | ratio (sieve-norm) max %.3e median %.3e | ratio (literal) max %.3e, at x=N %.3e" % (
        T, eQ, eQ / 2, ra.max(), np.median(ra), rb.max(), rb[-1]))

# --- step 4: sieve ratios
say("--- step 4: sieve ratios; c_r(n) = <P_r^c, T(n) P_r^c>, cusp masses %s" % {k: round(v, 10) for k, v in cmr.items()})
rng = np.random.default_rng(20261024)
crow = {"0": cusp[0], "1": cusp[1], "2": cusp[2]}
def hecke_gram(c, K):
    # Gm[m, n] = sum_{d | (m, n)} d c(mn/d^2) = <T(m)P^c, T(n)P^c>, 1 <= m, n < K
    Gm = np.zeros((K - 1, K - 1))
    for m_ in range(1, K):
        for n_ in range(1, K):
            g = math.gcd(m_, n_); s_ = 0.0
            for d in range(1, g + 1):
                if g % d == 0: s_ += d * c[m_ * n_ // (d * d)]
            Gm[m_ - 1, n_ - 1] = s_
    return Gm
tab4 = []
for K in sorted(set([max(4, N // 4), max(4, N // 2), N])):
    assert (K - 1) ** 2 <= NMAX
    nn = np.arange(1, K, dtype=float)
    Gms = {k: hecke_gram(crow[k], K) for k in rows_all}
    ev_min = min(float(np.linalg.eigvalsh(Gms[k]).min()) for k in rows_all)
    Dh = np.diag(nn ** -0.5)
    Gtot = sum(Dh @ Gms[k] @ Dh for k in rows_all)
    lam = float(np.linalg.eigvalsh(Gtot).max()); cmsum = sum(cmr[k] for k in rows_all)
    lam_raw = float(np.linalg.eigvalsh(sum(Gms[k] for k in rows_all)).max())
    # step 4a operator: sum_r |<a, c_r/sqrt n>|^2 ; its top eigenvalue
    Cv = np.array([crow[k][1:K] / np.sqrt(nn) for k in rows_all])
    lam_a = float(np.linalg.eigvalsh(Cv.T @ Cv).max())
    Cr = np.array([crow[k][1:K] for k in rows_all]); lam_a_raw = float(np.linalg.eigvalsh(Cr.T @ Cr).max())
    say("K=%d: raw (no n^-1/2) sups: spectral %.4f, [4a] %.4f; Deligne-trivial sup for the n^-1/2 form, sum_{n<K} d(n)^2 = %d" % (
        K, lam_raw / cmsum, lam_a_raw / sum(cmr[k] ** 2 for k in rows_all), int(np.sum(dn[1:K] ** 2))))
    say("K=%d: Hecke Gram matrices PSD (min eigenvalue %.2e, relative to max %.2e); "
        "sup_a sum_r ||sum a_n n^-1/2 T(n)P_r^c||^2/(|a|^2 sum cm) = %.4f; sup_a sum_r |sum a_n n^-1/2 c_r(n)|^2/(|a|^2 sum cm^2) = %.4f" % (
            K, ev_min, ev_min / lam, lam / cmsum, lam_a / sum(cmr[k] ** 2 for k in rows_all)))
    vecs = {}
    for kr in ("0", "1"):
        for xf in (0.25, 0.5, 1.0):
            for T in Ts:
                x = xf * K
                vecs["mu%s,x=%.2fK,T=%g" % (kr, xf, T)] = mu[kr][1:K] * nn ** -0.5 * \
                    (np.exp((5 / 6) * np.log(x / nn) - np.log(x / nn) ** 2 / 4) / (2 * math.sqrt(math.pi))) * np.exp(-1j * T * np.log(nn))
    for j in range(64):
        v = rng.normal(size=K - 1) + 1j * rng.normal(size=K - 1); vecs["rand%d" % j] = v / np.linalg.norm(v)
        v = rng.normal(size=K - 1) + 1j * rng.normal(size=K - 1); v = v / np.linalg.norm(v); vecs["rnsq%d" % j] = v * nn ** -0.5
    res = {}
    for name, a in vecs.items():
        a2 = float(np.sum(np.abs(a) ** 2))
        lin = [abs(np.sum(a * crow[k][1:K])) for k in rows_all]
        num_a = sum(l ** 2 for l in lin)
        R4a = num_a / ((p + K) * a2 * sum(cmr[k] ** 2 for k in rows_all))
        num_b = sum(float(np.real(np.conj(a) @ Gms[k] @ a)) for k in rows_all)
        R4b = num_b / ((p + K) * a2 * cmsum)
        R4b_noP = num_b / (a2 * cmsum)
        DB = float(np.sum(np.abs(a) * dn[1:K] * np.sqrt(nn)))
        del_lin = sum(lin) / (DB * cmsum)                       # step 5, linear (4a) form
        del_sq = num_b / (DB ** 2 * cmsum)                      # step 5, spectral (4b) form
        res[name] = (R4a, R4b, R4b_noP, del_lin, del_sq)
    for cls in ("mu0", "mu1", "rand", "rnsq"):
        ks = [k for k in res if k.startswith(cls)]
        arr = np.array([res[k] for k in ks])
        rec = dict(K=K, cls=cls, count=len(ks))
        for i, nm in enumerate(("R4a", "R4b", "R4b_noP", "act_over_Deligne_lin", "act_over_Deligne_sq")):
            rec[nm] = [float(arr[:, i].min()), float(np.median(arr[:, i])), float(arr[:, i].max())]
        tab4.append(rec)
        say("  K=%d %-4s (%d vectors) min/median/max: R4a %.2e/%.2e/%.2e | R4b %.2e/%.2e/%.2e | R4b without (p+K) %.3f/%.3f/%.3f | "
            "actual/Deligne (4a, linear) %.3f/%.3f/%.3f | (4b, squared) %.2e/%.2e/%.2e" % ((K, cls, len(ks)) + tuple(
                v for nm in ("R4a", "R4b", "R4b_noP", "act_over_Deligne_lin", "act_over_Deligne_sq") for v in rec[nm])))
    tab4.append(dict(K=K, sup_spectral_over_cm=lam / cmsum, sup_4a_over_cm2=lam_a / sum(cmr[k] ** 2 for k in rows_all),
                     sup_spectral_raw_over_cm=lam_raw / cmsum, sup_4a_raw_over_cm2=lam_a_raw / sum(cmr[k] ** 2 for k in rows_all),
                     deligne_trivial_sup=float(np.sum(dn[1:K] ** 2)),
                     hecke_gram_min_eig=ev_min))
json.dump(dict(p=p, window=N, NMAX=NMAX, step3=tab3, step3_rows=tabS, step4=tab4), open("inverse_%d.json" % p, "w"), indent=1)
say("wrote inverse_%d.json" % p)
