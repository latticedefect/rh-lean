"""
339_dark_sector_born_rule_photon_load.sage -- 2026-09-11

The NS document (OPENAI_NAVIER_STOKES_THESIS_RELATION_2026-09-08.md, sec 15.4) and receipt
338 describe the same mechanism in two languages:

  sec 15.4  finite, 15 cells:  the golden "dark" mode psi has ZERO linear exit,
                                P_out B_2 psi = 0, while its componentwise square
                                rho = psi (.) psi exits into the bright channels.
  receipt 338  global:          a_n(f) carries no photon; a_n(f)^2 carries zeta(s-1) as an
                                exact factor, with pole 48 pi <f,f> / (N+1).

The bridge is one identity.  With the reversible Brandt metric G (detailed balance,
receipt 315), the PHOTON COMPONENT of the squared mode is

      < 1, psi (.) psi >_G  =  sum_i G_ii psi_i^2  =  || psi ||_G^2 .

So the photon load of the Born-rule square IS the golden mode's norm -- finitely.  Gross
("Heights and special values", Eichler) makes the canonically normalised Brandt norm the
Petersson norm; 338 makes the Petersson norm the Rankin-Selberg pole.  Each link a theorem.

Predictions registered BEFORE the run; falsifiers named.

(A) DARK = ODD = GOLDEN.  PREDICT at 167: W exchanges exactly two cell pairs (a,b),(c,d);
    the golden eigenvectors are supported exactly on {a,b,c,d} with the form
    (e_a - e_b) - lambda (e_c - e_d) up to scalar; charpoly of B_2 on that span is x^2+x-1.
    FALSIFIER: support outside the four swapped cells, or a different charpoly.
(B) TRAPPING AND EXIT (sec 15.4, in this receipt's own cell ordering).  PREDICT:
    P_out B_2 psi = 0 exactly (P_out kills the four cells); P_out B_2 (psi(.)psi) != 0;
    psi(.)psi is Fricke-EVEN (W rho = rho) -- the square of an odd mode is even.
(C) PHOTON LOAD = NORM.  PREDICT: <1, rho>_G = ||psi||_G^2 exactly (algebraic identity), and
    the ratio ||psi_{-phi}||^2 / ||psi_{1/phi}||^2 is recorded under BOTH metric conventions
    (G = diag(w) and G = diag(1/w)) with Galois-conjugate normalisation, against the
    Petersson ratio 1.544537387 from receipt 338 and against phi^2 = 2.618.
    Registered as data: the canonical Gross scaling is not computed here, so no equality is
    asserted; the ordering (-phi branch heavier) is the falsifiable part.
(D) Same at 23 (whole cuspidal space golden, odd space EMPTY -> the golden mode is Fricke-
    EVEN there; predict the trapping identity FAILS or is vacuous) and 67 (two golden pairs,
    one odd one even).
"""

import json, os
import numpy as np

OUT = "_out"
os.makedirs(OUT, exist_ok=True)
STEM = "339_dark_sector_born_rule_photon_load"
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
    if isinstance(o, bool) or o is None:
        return o
    if isinstance(o, (int, np.integer, Integer)):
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

K = NumberField(x ** 2 - x - 1, 'phi', embedding=RR(1.6180339887))
phi = K.gen()
sig = K.automorphisms()[1]          # the nontrivial automorphism, phi -> 1 - phi = -1/phi
Rx = PolynomialRing(QQ, 'x')
PETERSSON_RATIO_167 = 0.647899230767 / 0.419477855484

for P in [167, 23, 67]:
    say("=" * 92)
    say("LEVEL %d" % P)
    say("=" * 92)
    Bm = BrandtModule(P)
    B = Bm.hecke_matrix(2).change_ring(QQ)
    W = Bm.hecke_matrix(P).change_ring(QQ)
    H = B.nrows()
    I = identity_matrix(QQ, H)
    # Eichler weights from detailed balance (receipt 315): left Perron vector of B
    Bn = np.array(B, dtype=float)
    ev = np.linalg.eig(Bn.T)
    k = int(np.argmax(ev[0].real))
    w = np.abs(ev[1][:, k].real)
    w = w / w.min()                 # smallest weight -> 1 ; ratios are what matter
    wQ = [RR(float(x)).nearby_rational(max_denominator=24) for x in w]   # exact Eichler ratios
    assert all(abs(float(wQ[i]) - w[i]) < 1e-9 for i in range(H)), "weights not small rationals"
    swapped = [i for i in range(H) if W[i, i] == 0]
    pairs = sorted(set(tuple(sorted((i, int([j for j in range(H) if W[i, j] != 0][0])))) for i in swapped))
    say("W fixes %d cells, swaps pairs %s   exact weight ratios: %s   on swapped cells: %s"
        % (H - len(swapped), pairs, [str(q) for q in wQ], [str(wQ[i]) for i in swapped]))

    BK = B.change_ring(K)
    for lam, name in [(-phi, "-phi"), (phi ** (-1), "1/phi"), (-phi ** 2, "-phi^2"), (-phi ** (-2), "-phi^-2")]:
        ker = (BK - lam * identity_matrix(K, H)).right_kernel()
        if ker.dimension() == 0:
            continue
        v = ker.basis()[0]
        # normalise: first nonzero coordinate = 1 (a rational, hence Galois-compatible)
        i0 = min(i for i in range(H) if v[i] != 0)
        v = v / v[i0]
        supp = [i for i in range(H) if v[i] != 0]
        vQ = vector(K, v)
        # Fricke action on the eigenvector
        Wv = W.change_ring(K) * vQ
        fr = "odd" if Wv == -vQ else ("even" if Wv == vQ else "mixed")
        # (B) trapping and exit
        Pout = diagonal_matrix(K, [0 if i in supp else 1 for i in range(H)])
        trap = (Pout * BK * vQ).is_zero()
        rho = vector(K, [c ** 2 for c in vQ])
        exit_ = Pout * BK * rho
        rho_even = (W.change_ring(K) * rho == rho)
        # (C) photon load = G-norm, both conventions
        loads = {}
        for conv in ["w", "1/w"]:
            Gvec = [K(wQ[i]) if conv == "w" else K(1 / wQ[i]) for i in range(H)]
            photon_load = sum(Gvec[i] * rho[i] for i in range(H))
            nrm = sum(Gvec[i] * vQ[i] ** 2 for i in range(H))
            loads[conv] = (photon_load, nrm, bool(photon_load == nrm))
        say("")
        say("  eigenvalue %-7s  support %s  (%d cells)   Fricke: %s" % (name, supp, len(supp), fr))
        say("     vector = %s" % [str(c) for c in vQ if c != 0])
        say("     (B) P_out B psi = 0 (linear trapping): %s     P_out B (psi.psi) nonzero: %s     psi.psi Fricke-even: %s"
            % (trap, not exit_.is_zero(), rho_even))
        say("         exit vector P_out B rho (nonzero entries): %s"
            % {i: str(exit_[i]) for i in range(H) if exit_[i] != 0})
        for conv in ["w", "1/w"]:
            pl, nr, eq = loads[conv]
            say("     (C) G = diag(%s):  <1, psi.psi>_G = %s   ||psi||_G^2 = %s   equal: %s"
                % (conv, RR(pl).str(digits=12), RR(nr).str(digits=12), eq))
        rowj("mode", P=P, eigenvalue=name, support=supp, fricke=fr, trapping=bool(trap),
             exit_nonzero=bool(not exit_.is_zero()), rho_even=bool(rho_even),
             norm_w=float(RR(loads["w"][1])), norm_inv_w=float(RR(loads["1/w"][1])),
             photon_load_eq_norm=bool(loads["w"][2] and loads["1/w"][2]))

    # norm ratios across the Galois pair, both conventions
    for pair, label in [((-phi, phi ** (-1)), "-phi vs 1/phi"), ((-phi ** 2, -phi ** (-2)), "-phi^2 vs -phi^-2")]:
        k1 = (BK - pair[0] * identity_matrix(K, H)).right_kernel()
        if k1.dimension() == 0:
            continue
        v1 = k1.basis()[0]
        i0 = min(i for i in range(H) if v1[i] != 0)
        v1 = v1 / v1[i0]
        v2 = vector(K, [sig(c) for c in v1])       # Galois conjugate = eigenvector for pair[1]
        assert (BK * v2 == pair[1] * v2)
        say("")
        say("  Galois pair %s   (conjugate normalisation: coordinate %d = 1 in both)" % (label, i0))
        for conv in ["w", "1/w"]:
            Gvec = [K(wQ[i]) if conv == "w" else K(1 / wQ[i]) for i in range(H)]
            n1 = RR(sum(Gvec[i] * v1[i] ** 2 for i in range(H)))
            n2 = RR(sum(Gvec[i] * v2[i] ** 2 for i in range(H)))
            say("     G = diag(%-3s): ||psi_1||^2 = %s   ||psi_2||^2 = %s   ratio = %s"
                % (conv, n1.str(digits=10), n2.str(digits=10), (n1 / n2).str(digits=10)))
            rowj("ratio", P=P, pair=label, conv=conv, n1=float(n1), n2=float(n2), ratio=float(n1 / n2))
        if P == 167 and label == "-phi vs 1/phi":
            say("     reference:  Petersson <f,f>_1/<f,f>_2 (receipt 338) = %.9f ;  phi^2 = %.9f ;  (2+phi)/(3-phi) = %.9f"
                % (PETERSSON_RATIO_167, float(phi ** 2), float((2 + phi) / (3 - phi))))
    say("")

say("done")
JSONL.close()
LOG.close()
