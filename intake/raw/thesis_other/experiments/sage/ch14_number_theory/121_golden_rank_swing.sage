# -*- coding: utf-8 -*-
"""
121_golden_rank_swing.sage — THE GUT SWING (Claude, 2026-06-12; Tom: "what
would you run if you were to take a big swing.. total gut inference.. run it
and check").

THE INFERENCE (registered BEFORE the run): the two cuspidal sectors at 167
carry COMPLEMENTARY arithmetic bindings. Orbit-b (wild, deg 12) carries the
photon's Eisenstein congruence mod 83 (receipt 096 — the integral binding;
the golden sector carries it at NO tested ell). Orbit-a (golden, T^2+T-1,
Hecke field Q(sqrt5)) carries the MORDELL-WEIL RANK — the central L-zero,
the trapped rational point. The 2026-06-06 session left "L(f_a,1) = 0,
rank >= 1, unexplored" in AGENT_NOTES; this receipt runs it with the full
sign/vanishing anatomy + controls.

REGISTERED PREDICTIONS:
 P1: Atkin-Lehner w_167(orbit-a) = +1, w_167(orbit-b) = -1 (the ch11 /
     fresh_start-39 convention: "Fricke gives orbit-b = matter = W = -1").
     FE sign eps = -w at weight 2: orbit-a ODD, orbit-b EVEN.
 P2: L(f_a, 1) = 0 EXACTLY (rational winding-element arithmetic, no floats).
     HONEST FLAG: forced by sign if P1 holds — P2 confirms consistency, the
     unforced content is P3/P4.
 P3 (THE BET, not sign-forced): L(f_b, 1) != 0 — no central zero anywhere in
     orbit-b's 12 dimensions; the rank concentrates ENTIRELY in gold.
 P4 (numeric, best-effort): L'(f_a, 1) != 0 — analytic rank exactly 1 per
     embedding (Gross-Zagier territory: a Heegner-style point should exist).
KILLS:
 K1: AL signs reversed -> the ch11 convention memory is wrong-way; data wins.
 K2: orbit-a winding projection NONZERO -> the 06-06 AGENT_NOTES line was
     wrong; retract it there.
 K3: orbit-b also vanishes (any sub-factor) -> the gut is wrong: rank is not
     gold-concentrated.
CONTROLS: the same exact anatomy at 197 and 263 (levels with NO golden split
 per receipt 051) — the vanishing pattern there is recorded as data, no
 prediction registered.
TIER: the exact layer (AL eigenvalues, winding vanishing) is rational
 arithmetic = computation-grade; the framework reading (two sectors, two
 bindings) is identification-grade and only earned if P1-P3 land.
"""
import json

results = {}

def anatomy(N):
    print("\n===== level %d : sign/vanishing anatomy (exact) =====" % N)
    M = ModularSymbols(N, 2, sign=1)
    S = M.cuspidal_subspace().new_subspace()
    D = S.decomposition()
    e = None
    err = None
    for mk in (lambda: M([0, oo]), lambda: M.modular_symbol([0, 0, oo])):
        try:
            e = mk()
            break
        except Exception as ex:
            err = ex
    if e is None:
        print("  winding element construction FAILED: %s" % err)
        return None
    rows = []
    for A in D:
        dim = int(A.dimension())
        weig = None
        scalar = False
        try:
            w = A.atkin_lehner_operator(N).matrix()
            weig = w[0, 0]
            scalar = (w == weig * identity_matrix(w.nrows()))
        except Exception as ex:
            print("  [AL failed on dim-%d factor: %s]" % (dim, ex))
        van = None
        try:
            rpm = A.rational_period_mapping()
            img = rpm(e)
            van = bool(img.is_zero())
        except Exception as ex:
            print("  [period mapping failed on dim-%d factor: %s]" % (dim, ex))
        fe = None if weig is None else -Integer(weig)
        rows.append(dict(dim=dim, AL=(None if weig is None else int(weig)),
                         AL_scalar=bool(scalar), FE_sign=(None if fe is None else int(fe)),
                         L1_vanishes_exact=van))
        print("  dim %2d | w_N = %s (scalar: %s) | FE sign = %s | L(f,1)=0 exact: %s"
              % (dim, weig, scalar, fe, van))
    return rows

results['167'] = anatomy(167)
results['197'] = anatomy(197)
results['263'] = anatomy(263)

print("\n===== numeric layer at 167 (Dokchitser per embedding, best-effort) =====")
try:
    nfs = Newforms(167, 2, names='a')
    fa = None; fb = None
    for f in nfs:
        K = f.hecke_eigenvalue_field()
        print("  newform: Hecke field degree %d, defining %s" % (K.degree(), K.defining_polynomial()))
        if K.degree() == 2: fa = f
        if K.degree() == 12: fb = f
    if fa is not None:
        try:
            La = fa.lseries(embedding=0)
            v1 = La(1)
            print("  orbit-a emb0: L(1) = %s" % v1)
            try:
                ts = La.taylor_series(1, 3)
                print("  orbit-a emb0: Taylor at s=1: %s" % ts)
            except Exception as ex:
                print("  [taylor failed: %s]" % ex)
            results['numeric_a_L1'] = str(v1)
        except Exception as ex:
            print("  [orbit-a lseries failed: %s]" % ex)
    if fb is not None:
        try:
            Lb = fb.lseries(embedding=0)
            v1b = Lb(1)
            print("  orbit-b emb0: L(1) = %s" % v1b)
            results['numeric_b_L1'] = str(v1b)
        except Exception as ex:
            print("  [orbit-b lseries failed: %s]" % ex)
except Exception as ex:
    print("  numeric layer skipped entirely: %s" % ex)

with open('_out/121_golden_rank_swing.json', 'w') as fh:
    json.dump(results, fh, indent=1, default=str)
print("\n[JSON -> _out/121_golden_rank_swing.json]")
