"""
318_phi_prime_frobenius_modp_circle.sage -- 2026-09-11

phi^p.  For p prime, phi^p mod p is the FROBENIUS on the golden sector, and at the
levels where 5 is a non-residue (inert) that Frobenius IS the involution phi -> -1/phi.

Receipt 196 tested "are the mod-p roots on the circle |u| = 1/sqrt(q)" and found 0/16,
because a modulus is archimedean and F_p has none.  This receipt uses the correct
non-archimedean replacement.  Over C the pencil f(u) = det(I - uB + q u^2 I) is
self-inversive under  iota(u) = 1/(q ubar),  and |u| = 1/sqrt q  is exactly the fixed
set of iota.  Over F_{p^{2k}} the conjugation is Frobenius^{p^k}, so the critical
circle mod p is the fixed set of  u -> 1/(q u^{p^k}),  i.e.

    THE MOD-p CRITICAL CIRCLE:      u^{p^k + 1} = 1/q.

For k = 1 that is the norm-one torus of F_{p^2} scaled by 1/q; the norm-one torus itself
has order p+1, and at p = 167 that order is 168 = |PSL(3,2)| = psi(167).

Predictions registered BEFORE the run; falsifiers named.

(A) FROBENIUS = INVOLUTION.  PREDICT: phi^p = -1/phi in F_{p^2} at every inert level
    (167, 197, 263) and phi^p = phi at the split level 349; and phi^{p+1} = -1 EXACTLY
    at every inert level, since N(phi) = phi * phibar = -1 identically.
    FALSIFIER: phi^{p+1} != -1 at an inert p.

(B) THE TORUS.  PREDICT: the norm-one torus has order p+1; at 167 that is 168, and
    168 = |PSL(3,2)| = psi(167).  Measure ord(phi) and whether phi^2 generates the torus.

(C) phi^PRIME ON THE CIRCLE.  phi^m has norm (-1)^m, so phi^m is on the norm-one torus
    iff m is EVEN.  PREDICT: among prime exponents r, phi^r lands on the torus for
    r = 2 ALONE -- the unique even prime.  Checked for all primes r < 200.

(D) THE MOD-p GRAPH-RH SHADOW.  Over C, a cuspidal eigenvalue puts its two pencil roots
    on |u| = 1/sqrt q iff lambda^2 - 4q < 0 (Ramanujan).  Mod p the same quadratic
    1 - lambda u + q u^2 has its roots on the mod-p circle iff it is IRREDUCIBLE, i.e.
    iff lambda^2 - 4q is a NON-RESIDUE.  "Negative" becomes "non-residue".
    PREDICT registered as a QUESTION, not an expectation: over C the count is 28/30 at
    167.  Mod ell, Chebotarev would give about 1/2.  Measured across the tower.
"""

import json, os
import numpy as np

OUT = "_out"
os.makedirs(OUT, exist_ok=True)
STEM = "318_phi_prime_frobenius_modp_circle"
LOG = open(os.path.join(OUT, STEM + ".log"), "w")
JSONL = open(os.path.join(OUT, STEM + ".jsonl"), "w")

def say(s=""):
    print(s)
    LOG.write(str(s) + "\n")
    LOG.flush()

def _san(o):
    if isinstance(o, dict):
        return {str(k): _san(v) for k, v in o.items()}
    if isinstance(o, (list, tuple)):
        return [_san(v) for v in o]
    if isinstance(o, bool):
        return o
    if isinstance(o, (int, np.integer)):
        return int(o)
    if isinstance(o, (float, np.floating)):
        return float(o)
    try:
        return float(o)
    except Exception:
        return str(o)

def rowj(tag, **kw):
    d = {"tag": tag}
    d.update(kw)
    JSONL.write(json.dumps(_san(d)) + "\n")
    JSONL.flush()

LEVELS = [167, 197, 263, 349, 383]
Q = 2

# ----------------------------------------------------------------- (A)(B)(C)
say("=" * 78)
say("(A)(B)(C) phi^p AS FROBENIUS, THE NORM-ONE TORUS, AND phi^PRIME")
say("=" * 78)
say("%-6s %6s %8s %-22s %10s %8s %10s" %
    ("p", "(5/p)", "split?", "phi^p =", "ord(phi)", "p+1", "<phi^2>"))

for p in LEVELS:
    leg = legendre_symbol(5, p)
    F = GF(p ** 2, 'g')
    rts = [r for r, _ in (F['t'].gen() ** 2 - F['t'].gen() - 1).roots()]
    phi = max(rts, key=lambda r: 1)          # either root; both are units
    phibar = [r for r in rts if r != phi][0] if len(rts) > 1 else phi ** p
    inert = (leg == -1)
    fp = phi ** p
    inv = -phi ** (-1)
    if fp == inv:
        desc = "-1/phi  (involution)"
    elif fp == phi:
        desc = "phi     (identity)"
    else:
        desc = "OTHER"
    ordphi = phi.multiplicative_order()
    torus_order = p + 1
    sub = (phi ** 2).multiplicative_order()
    norm = phi ** (p + 1)
    say("%-6d %6d %8s %-22s %10d %8d %10d" %
        (p, leg, str(not inert), desc, ordphi, torus_order, sub))
    say("        N(phi) = phi^(p+1) = %s   equals -1: %s   ord(phi) | 2(p+1): %s"
        % (norm, bool(norm == F(-1)), bool((2 * (p + 1)) % ordphi == 0)))
    if p == 167:
        say("        p+1 = %d ;  |PSL(3,2)| = %d ;  psi(167) = %d ;  equal: %s"
            % (p + 1, 168, 168, bool(p + 1 == 168)))
    say("        <phi^2> = whole norm-one torus: %s   (index %s)"
        % (bool(sub == torus_order), torus_order // sub if sub else None))
    rowj("ABC_level", p=p, legendre_5=int(leg), inert=bool(inert),
         frobenius=desc, ord_phi=int(ordphi), torus_order=int(torus_order),
         ord_phi_squared=int(sub), norm_is_minus_one=bool(norm == F(-1)),
         phi2_generates_torus=bool(sub == torus_order))

    # (C) which prime exponents land on the torus
    on = []
    for r in prime_range(2, 200):
        if (phi ** r) ** (p + 1) == F(1):
            on.append(int(r))
    say("        prime exponents r < 200 with phi^r on the norm-one torus: %s" % on)
    rowj("C_phi_prime", p=p, primes_on_torus=on,
         only_two=bool(on == [2]))
    say("")

# ----------------------------------------------------------------- (D)
say("=" * 78)
say("(D) THE MOD-ell CRITICAL CIRCLE FOR THE BASS PENCIL")
say("=" * 78)
say("over C: a pencil pair sits on |u| = 1/sqrt(q) iff lambda^2 - 4q < 0")
say("mod ell: the same pair sits on u^{ell+1} = 1/q iff lambda^2 - 4q is a NON-RESIDUE")
say("")

Ru = PolynomialRing(ZZ, 'u')
u = Ru.gen()

def sym_spectrum(B):
    """eigenvalues of B via the reversible symmetrisation of receipt 315."""
    Bn = np.array(B, dtype=float)
    ev = np.linalg.eig(Bn.T)
    k = int(np.argmax(ev[0].real))
    w = np.abs(ev[1][:, k].real)
    w = w / w.sum()
    d2 = np.sqrt(w)
    S = (d2[:, None] * Bn) / d2[None, :]
    return np.sort(np.linalg.eigvalsh((S + S.T) / 2.0))[::-1]

def pencil_mod(B, ell, q):
    Fl = GF(ell)
    Rl = PolynomialRing(Fl, 'v')
    v = Rl.gen()
    n = B.nrows()
    M = (identity_matrix(Rl, n) - v * B.change_ring(Fl).change_ring(Rl)
         + Rl(q) * v ** 2 * identity_matrix(Rl, n))
    return M.det()

def circle_census(fpoly, ell, q):
    """For every irreducible factor g | f mod ell, of degree d: the involution
    iota(u) = 1/(q u) sends a root alpha to another root.  Record the k with
    iota(alpha) = alpha^{ell^k}; 'on the mod-ell circle' means k = d/2, the exact
    analogue of  u ubar = 1/q  on |u| = 1/sqrt(q).  Roots at u = 0 cannot occur
    (constant term 1)."""
    on = 0
    tot = 0
    perframe = {}
    for g, mult in fpoly.factor():
        d = g.degree()
        tot += d * mult
        if d == 1:
            Fd = GF(ell)
            al = -g[0] / g[1]
        else:
            Fd = GF(ell ** d, 'z', modulus=g)
            al = Fd.gen()
        if al == 0:
            continue
        be = 1 / (Fd(q) * al)
        kk = None
        cur = al
        for k in range(d):
            if cur == be:
                kk = k
                break
            cur = cur ** ell
        hit = (kk is not None and d % 2 == 0 and kk == d // 2)
        if hit:
            on += d * mult
        perframe[(d, kk)] = perframe.get((d, kk), 0) + mult
    return on, tot, perframe

for p in [167, 197, 263, 349]:
    B = BrandtModule(p).hecke_matrix(2).change_ring(ZZ)
    H = B.nrows()
    lam = sym_spectrum(B)
    arch_on = int(np.sum(lam ** 2 < 4 * Q))
    say("p = %d   H = %d   archimedean: %d of %d eigenvalues have lambda^2 < 4q "
        "-> %d of %d pencil roots on |u| = 1/sqrt(q)  (frac %.4f)"
        % (p, H, arch_on, H, 2 * arch_on, 2 * H, float(2 * arch_on) / float(2 * H)))
    say("   %-6s %8s %10s %8s   %s" % ("ell", "deg", "on circle", "frac", "(deg, k) census"))
    fracs = []
    for ell in [3, 5, 7, 11, 13, 17, 19, 23, 167, 197, 263, 349, 383]:
        fl = pencil_mod(B, ell, Q)
        if fl == 0:
            say("   %-6d  (pencil vanishes identically mod ell)" % ell)
            continue
        on, tot, census = circle_census(fl, ell, Q)
        fr = float(on) / float(tot) if tot else 0.0
        fracs.append(fr)
        mark = "  (= level)" if ell == p else ""
        say("   %-6d %8d %10d %8.4f   %s%s"
            % (ell, fl.degree(), on, fr,
               dict(sorted({("d%d,k%s" % (k[0], k[1])): v
                            for k, v in census.items()}.items())), mark))
        rowj("D_modell", p=p, ell=ell, pencil_degree=int(fl.degree()),
             n_on_circle=int(on), n_total=int(tot), frac=fr,
             census={("d%d_k%s" % (k[0], k[1])): int(v) for k, v in census.items()},
             arch_on=2 * arch_on, arch_total=2 * H,
             arch_frac=float(2 * arch_on) / float(2 * H))
    if fracs:
        say("   mean on-circle fraction over the %d primes ell : %.4f   "
            "(archimedean value %.4f)"
            % (len(fracs), float(np.mean(fracs)), float(2 * arch_on) / float(2 * H)))
        rowj("D_summary", p=p, mean_frac=float(np.mean(fracs)),
             arch_frac=float(2 * arch_on) / float(2 * H), n_ell=len(fracs))
    say("")

say("done")
JSONL.close()
LOG.close()
