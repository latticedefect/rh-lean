#!/usr/bin/env sage
# =============================================================================
# 118: THE TRANSITIONS + TERMINATION LEDGER (Tom's re-aim of the d=8 throat
# swing: "keep an open mind the transitions... if it drops to d4/3 how many
# spin axes should be working/folding" + "no it should terminate — light
# can't move there — horizon").
#
# THE DESIGN (registered before the run):
#  P-A (exact): the equal-spin Myers-Perry extremality law derived per
#      PARITY FAMILY from the double root of the canonical horizon function
#        even d = 2s+2:  G(r) = (r^2+a^2)^s - 2 m r
#        odd  d = 2s+1:  G(r) = (r^2+a^2)^s - 2 m r^2
#      Expected (pencil): (r+/a)^2 = 1/(2s-1) = 1/(d-3) [even];
#                         (r+/a)^2 = 1/(s-1)  = 2/(d-3) [odd, s>=2].
#      RAILS: d=4 even must reproduce extremal Kerr (G=(r-m)^2 at a=m);
#      d=5 odd must reproduce receipt 071's verified Delta=(r^2-1)^2 at
#      (m,a)=(2,1) — r+ = a, ratio 1 (NOT 1/sqrt2).
#      => CORRECTION TO 117 P-1: its d=5 row used the even-family law.
#      The 1/sqrt2 station lives at d=7 (odd, s=3). The d=8 golden 1/sqrt5
#      and the even-cascade rows (16,24,32 -> 1/13,1/21,1/29) are UNCHANGED.
#  P-B (TERMINATION — Tom's call, the primary branch): the prograde
#      equatorial light ring vs the horizon per rung. Registered branches:
#      (i) the ring degenerates onto the horizon (room -> 0: "light can't
#      move there") at the family-bottom rungs r+ = a (d=4 certainly — the
#      classical extremal-Kerr fact — d=5 to be MEASURED, not assumed);
#      (ii) the room is OPEN at d=8 (the working golden cell, the
#      ergosphere band where the 15 orbits live);
#      (iii) open mind: any other shape — report as measured.
#  P-C (the fold ledger): working spin planes s vs the drop 8->6->4->3:
#      3 -> 2 -> 1 -> none; the unpaired axis exists only at even d (the
#      framework's time/[111] projection direction); d=3 has NO vacuum
#      rotating hole (no venue — the cascade terminates at the 3+1 screen).
#      Note the 3-plane PAIR: d=7 (odd, no unpaired axis) ratio 1/sqrt2
#      (Born) vs d=8 (even, +unpaired axis) ratio 1/sqrt5 (golden): adding
#      the time-projection axis at fixed 3 planes maps Born -> golden.
#  NAMED NEXT (118b): the d=8 near-horizon throat MEASURE on the corrected
#      rung (the heavy build), with the termination context from here.
# Tier: Stage A exact (symbolic double roots, asserted); Stage B numeric
# (mpmath, rails: closed-form Kerr equatorial + 071's metric at theta=pi/2).
# =============================================================================
import functools, os, json
print = functools.partial(print, flush=True)
OUT = os.path.join(os.path.dirname(__file__), "_out")
os.makedirs(OUT, exist_ok=True)

print("=" * 74)
print("118: TRANSITIONS + TERMINATION LEDGER (equal-spin MP, both families)")
print("=" * 74)

results = {}

# ---------------- Stage A: the extremality laws, exact ----------------------
print("\n[A] double-root extremality per parity family (exact symbolic):")
var('r a m', domain='positive')

# even family d = 2s+2: G = (r^2+a^2)^s - 2 m r
# odd  family d = 2s+1: G = (r^2+a^2)^s - 2 m r^2
ledger = []
for fam, smin, smax in [("even", 1, 8), ("odd", 2, 8)]:
    for s in range(smin, smax + 1):
        if fam == "even":
            G = (r^2 + a^2)^s - 2*m*r
            d = 2*s + 2
        else:
            G = (r^2 + a^2)^s - 2*m*r^2
            d = 2*s + 1
        # double root: solve G'=0 for m, substitute, solve for r^2 exactly
        mstar = solve(diff(G, r) == 0, m)[0].rhs()
        Gsub = (G.subs(m == mstar)).factor()
        sols = solve(Gsub == 0, r)
        # keep the positive real root in r^2
        ratio_sq = None
        for so in sols:
            expr = (so.rhs()^2 / a^2).simplify_full()
            if expr.is_constant() and expr > 0:
                ratio_sq = QQ(expr)
        assert ratio_sq is not None, "no positive double root (%s, s=%d)" % (fam, s)
        # pencil predictions
        pred = QQ(1)/(2*s - 1) if fam == "even" else QQ(1)/(s - 1)
        assert ratio_sq == pred, "law mismatch at (%s, s=%d): %s vs %s" % (
            fam, s, ratio_sq, pred)
        D_eff = QQ(1)/ratio_sq
        rp = a*sqrt(ratio_sq)
        mstar_val = (mstar.subs(r == rp)).simplify_full()
        OmA = (a / (rp^2 + a^2)).simplify_full() * a   # Omega_H * a (dimensionless)
        ledger.append((d, fam, s, ratio_sq, D_eff, OmA))

ledger.sort()
print("   d   family  s(planes)  unpaired-axis  (r+/a)^2   1/ratio   Omega_H*a")
for (d, fam, s, rsq, Deff, OmA) in ledger:
    unp = "yes (time/[111])" if fam == "even" else "no"
    term = "  <-- r+ = a TERMINATION" if rsq == 1 else (
        "  <-- GOLDEN (cell)" if (fam == "even" and Deff == 5) else "")
    print("   %-3d %-6s  %-9d  %-14s %-9s  %-7s  %s%s"
          % (d, fam, s, unp, rsq, Deff, OmA, term))

print("\n   EXACT LAWS (asserted s = 1..8):")
print("     even d=2s+2: (r+/a)^2 = 1/(2s-1) = 1/(d-3)")
print("     odd  d=2s+1: (r+/a)^2 = 1/(s-1)  = 2/(d-3)")
print("   RAIL d=4 (even, s=1): ratio 1 — extremal Kerr r+ = a = m  OK")
# explicit Kerr rail: G_even(s=1) at a=m is (r-m)^2
Gk = (r^2 + a^2 - 2*m*r).subs(a == m)
assert (Gk - (r - m)^2).simplify_full() == 0
print("   RAIL d=5 (odd,  s=2): ratio 1 — 071's Delta=(r^2-1)^2 at (m,a)=(2,1)")
G5 = ((r^2 + a^2)^2 - 2*m*r^2).subs(m == 2).subs(a == 1)
assert (G5 - (r^2 - 1)^2).expand() == 0
print("   => CORRECTION to 117 P-1: d=5 is r+/a = 1 (family bottom), NOT")
print("      1/sqrt2; the 1/sqrt2 station is d=7 (odd, s=3 planes, Born).")
print("      The even cascade is UNCHANGED: d=8->1/5 GOLDEN (unique),")
print("      16->1/13, 24->1/21, 32->1/29;  D_cascade = {5,13,21,29} = 8k+5.")

# the 3-plane pair
print("\n   THE 3-PLANE PAIR (s=3 both): d=7 (no unpaired axis) 1/sqrt2 Born")
print("   vs d=8 (+unpaired/time axis) 1/sqrt5 GOLDEN — adding the time-")
print("   projection axis at fixed 3 working planes maps Born -> golden.")

# d=3: no venue
print("\n   d=3: no asymptotically-flat vacuum rotating hole exists (no")
print("   local DOF in 3D vacuum GR; BTZ needs Lambda<0): NO VENUE — the")
print("   cascade terminates at the 3+1 screen. [standard fact, cited]")

results["ledger"] = [(int(d), fam, int(s), str(rsq), str(Deff))
                     for (d, fam, s, rsq, Deff, _) in ledger]

# ---------------- Stage B: the light-ring room ladder ------------------------
print("\n[B] prograde equatorial light ring vs horizon (the ROOM):")
print("    metric 3-block in one rotation plane (theta = pi/2):")
print("      even: f(r) = 2m/((r^2+a^2)^(s-1) r);  odd: f(r) = 2m/(r^2+a^2)^(s-1)")
print("      g_tt = -1+f, g_tph = -a f, g_phph = (r^2+a^2) + a^2 f")
from mpmath import mp, mpf, sqrt as msqrt, findroot
mp.dps = 30

def blocks(d):
    """return (s, fam, r_plus, m, f(r)) at a = 1, extremal."""
    if d % 2 == 0:
        s = (d - 2)//2; fam = "even"
        rp = mpf(1)/msqrt(2*s - 1)
        mm = (rp**2 + 1)**s / (2*rp)
        f = lambda rr, s=s, mm=mm: 2*mm/((rr**2 + 1)**(s - 1) * rr)
    else:
        s = (d - 1)//2; fam = "odd"
        rp = mpf(1)/msqrt(s - 1) if s > 1 else None
        mm = (rp**2 + 1)**s / (2*rp**2)
        f = lambda rr, s=s, mm=mm: 2*mm/((rr**2 + 1)**(s - 1))
    return s, fam, rp, mm, f

def b_prograde(d, rr):
    """prograde impact parameter root of g_phph + 2 b g_tph + b^2 g_tt = 0."""
    s, fam, rp, mm, f = blocks(d)
    ff = f(rr)
    gtt = -1 + ff; gtp = -ff; gpp = (rr**2 + 1) + ff   # a = 1
    disc = gtp*gtp - gtt*gpp
    if disc < 0:
        return None
    b1 = (-gtp + msqrt(disc))/gtt
    b2 = (-gtp - msqrt(disc))/gtt
    cands = [b for b in (b1, b2) if b > 0]
    return min(cands) if cands else None

# rails first (the diagonal-even-probe lesson: validate the instrument)
print("\n    rails:")
# RAIL 1: d=4 = Kerr equatorial, extremal a=m=1: known b_pro(r) = ... check
# the closed form b(r) for Kerr photon orbits: at r=4 (a=m=1):
# Kerr: g_tt=-1+2/r, g_tph=-2/r, g_phph=r^2+1+2/r  (a=1, equator, BL)
rtest = mpf(4)
s, fam, rp, mm, f = blocks(4)
assert abs(f(rtest) - 2*mm/rtest) < 1e-25 and abs(mm - 1) < 1e-25
bk = b_prograde(4, rtest)
gtt = -1 + 2/rtest; gtp = -2/rtest; gpp = rtest**2 + 1 + 2/rtest
bb = (-gtp - msqrt(gtp*gtp - gtt*gpp))/gtt
bb2 = (-gtp + msqrt(gtp*gtp - gtt*gpp))/gtt
bman = min([x for x in (bb, bb2) if x > 0])
assert abs(bk - bman) < 1e-20
print("      d=4 block == extremal Kerr equatorial (m=1, a=1)  OK")
# RAIL 2: d=5 block vs 071's metric at theta=pi/2: g_tt = -1 + 2m/Sigma
s, fam, rp, mm, f = blocks(5)
assert abs(rp - 1) < 1e-25 and abs(mm - 2) < 1e-25
assert abs(f(rtest) - 2*mm/(rtest**2 + 1)) < 1e-25
print("      d=5 block == 071's verified MP5 at theta=pi/2 (m=2, a=1)  OK")

print("\n    the room ladder (a = 1, extremal; ring = argmin of b_pro):")
print("    d   r+         r_ph        room=(r_ph-r+)/r+   b_ph       verdict")
room_rows = []
for d in [4, 5, 6, 7, 8, 16]:
    s, fam, rp, mm, f = blocks(d)
    # scan b_pro on (r+, r+*8], find the minimum; refine by golden section
    import math
    lo, hi = rp*(1 + mpf('1e-9')), rp*8
    N = 4000
    best_r, best_b = None, None
    for i in range(N + 1):
        rr = lo + (hi - lo)*mpf(i)/N
        b = b_prograde(d, rr)
        if b is not None and (best_b is None or b < best_b):
            best_b, best_r = b, rr
    # refine around best_r unless it sits at the grid edge
    edge = (best_r - lo) < (hi - lo)/N * mpf('1.5')
    if not edge:
        h = (hi - lo)/N
        for _ in range(60):
            h = h/2
            for rr in (best_r - h, best_r + h):
                if rr > lo:
                    b = b_prograde(d, rr)
                    if b is not None and b < best_b:
                        best_b, best_r = b, rr
    room = (best_r - rp)/rp
    verdict = ("TERMINATED — ring ON horizon (light can't move there)"
               if room < mpf('1e-6') else "open (room for light)")
    print("    %-3d %-10s %-11s %-19s %-10s %s"
          % (d, mp.nstr(rp, 6), mp.nstr(best_r, 6), mp.nstr(room, 6),
             mp.nstr(best_b, 6), verdict))
    room_rows.append((d, fam, int(s), float(rp), float(best_r),
                      float(room), float(best_b), bool(edge)))

results["room_ladder"] = room_rows

# ---------------- Stage B2: the mechanism + the discriminating rooms ---------
print("\n[B2] mechanism + the rooms that DO discriminate the rungs:")
# (a) b_min = 1/Omega_H exactly (the horizon's corotating null generator):
#     even: Omega_H*a = (2s-1)/(2s); odd: (s-1)/s  => b_ph = 1 + 1/D_fam.
print("    (a) b_min vs 1/Omega_H (exact: b_ph = 1 + 1/D_family):")
for (d, fam, s, rp, rph, room, bph, edge) in room_rows:
    Dfam = (2*s - 1) if fam == "even" else (s - 1)
    bpred = 1 + 1/mpf(Dfam)
    ok = abs(bph - float(bpred)) < 1e-6
    print("        d=%-3d b_ph = %-9s vs 1+1/D = %-9s  %s"
          % (d, mp.nstr(mpf(bph), 7), mp.nstr(bpred, 7),
             "OK" if ok else "MISMATCH"))
    assert ok
print("        => at extremality the prograde critical orbit IS the horizon")
print("           generator at EVERY rung — the throat swallows the light")
print("           ring (BL r_ph = r+; proper distance infinite: the ring")
print("           lives INSIDE the throat). Extremality property, not a")
print("           bottom-rung discriminator. [registered branch (iii)]")
# (b) interior stationary points of b_pro: monotone-to-horizon check
print("    (b) interior stationary points of b_pro(r) (sign changes of db/dr):")
for d in [4, 5, 6, 7, 8, 16]:
    s, fam, rp, mm, f = blocks(d)
    lo, hi = rp*(1 + mpf('1e-7')), rp*10
    N = 6000
    prev = None; flips = 0
    for i in range(N):
        r1 = lo + (hi - lo)*mpf(i)/N
        r2 = lo + (hi - lo)*mpf(i + 1)/N
        b1, b2 = b_prograde(d, r1), b_prograde(d, r2)
        if b1 is None or b2 is None:
            continue
        sl = 1 if b2 > b1 else -1
        if prev is not None and sl != prev:
            flips += 1
        prev = sl
    print("        d=%-3d sign changes: %d  (%s)"
          % (d, flips, "monotone to horizon" if flips == 0 else "interior ring"))
# (c) THE SPIN BAND (the discriminating room): a - r+ — the zone inside the
#     spin scale but outside the horizon, where the braid orbits work.
print("    (c) THE SPIN BAND (a - r+)/a — the working room (exact):")
print("        d    family  planes  band = 1 - 1/sqrt(D)   verdict")
band_rows = []
for (d, fam, s, rsq, Deff, OmA) in ledger:
    if d in (4, 5, 6, 7, 8, 16, 24, 32) or (fam == "even" and Deff in (13, 21, 29)):
        band = 1 - sqrt(QQ(rsq))
        bandf = float(band)
        verdict = ("CLOSED — TERMINATION (light can't move there: horizon"
                   " meets spin scale)" if bandf == 0.0 else
                   ("OPEN — golden band 1 - 1/sqrt(5)" if Deff == 5 else "open"))
        print("        %-4d %-7s %-7d %-21s %s"
              % (d, fam, s, mp.nstr(mpf(bandf), 6), verdict))
        band_rows.append((d, fam, int(s), str(1 - sqrt(QQ(rsq))), bandf))
results["spin_band"] = band_rows
# (d) the ergosphere band (equatorial, f(r_E) = 1) — does it also close?
print("    (d) the ergosphere band r_E/r+ (equatorial g_tt = 0):")
for d in [4, 5, 6, 7, 8, 16]:
    s, fam, rp, mm, f = blocks(d)
    g = lambda rr: f(rr) - 1
    lo, hi = rp*(1 + mpf('1e-9')), rp*50
    assert g(lo) > 0
    while g(hi) > 0:
        hi *= 2
    for _ in range(200):
        mid = (lo + hi)/2
        if g(mid) > 0:
            lo = mid
        else:
            hi = mid
    rE = (lo + hi)/2
    print("        d=%-3d r_E/r+ = %s  (band persists)" % (d, mp.nstr(rE/rp, 7)))
# (e) the fold ledger through the drop (Tom's question)
print("    (e) THE FOLD LEDGER through the drop 8 -> 6 -> 4 -> 3:")
print("        d=8: 3 planes working + time axis; band OPEN (golden 0.553)")
print("        d=6: 2 planes working + time axis; band open (0.423); 1 plane FOLDED")
print("        d=4: 1 plane working + time axis; band CLOSED (0); 2 planes FOLDED")
print("             r+ = a: horizon meets the spin scale — TERMINATION;")
print("             the prograde ring merges with the horizon generator;")
print("             light cannot orbit-and-work, only fall through/along.")
print("        d=3: 0 planes; NO vacuum rotating hole — no venue at all.")
print("        (odd shadow family: d=7 Born 1/sqrt2 with the SAME 3 planes,")
print("         no time axis; its bottom d=5 terminates identically.)")

# ---------------- Stage C: THE UPWARD LADDER (Tom: "how does that scale up?")
print("\n[C] THE UPWARD LADDER (exact; even family carries the cascade):")
print("    band = 1 - 1/sqrt(d-3); trapped share = r+/a = 1/sqrt(d-3);")
print("    Omega_H*a = (d-3)/(d-2); b_ph = 1 + 1/(d-3).")
print("    d     s(planes)  band       trapped=r+/a  Omega_H*a   b_ph      note")
up_rows = []
for d in [8, 16, 24, 32, 64, 128, 1024]:
    s = (d - 2)//2
    D = d - 3
    band = float(1 - 1/sqrt(D)); tr = float(1/sqrt(D))
    note = {8: "the cell (golden)", 16: "heterotic", 24: "Leech (labels' summit)",
            32: "vapor; s=15 FIRST COMPOSITE — matter labels end"}.get(d, "")
    print("    %-5d %-10d %-10.6f %-13.6f %-3d/%-7d 1+1/%-5d %s"
          % (d, s, band, tr, D, D + 1, D, note))
    up_rows.append((d, int(s), int(D), band, tr))
results["upward_ladder"] = up_rows
print("    => NO second termination going up: the band OPENS monotonically")
print("       toward 1 (all working room, no trap) as d -> infinity — the")
print("       ladder is ONE-WAY: slams shut at the 3+1 screen (d=4/5),")
print("       opens to the continuum at the top (the photon-home/vapor")
print("       limit; the locality axiom's third coordinate d->oo).")
print("       Deficit laws: trapped ~ d^(-1/2) (sqrt law);")
print("       Omega-deficit = 1/(d-2) and b_ph excess = 1/(d-3) (linear).")

# the two CLOCK IDENTITIES (even = with time axis, odd = without), exact:
var('sv')
assume(sv > 2)
om_def_even = 1/(2*sv)            # 1 - Omega_H*a, even family at s planes
om_def_odd = 1/sv                 # same, odd family
r_eo = (om_def_even/om_def_odd).simplify_full()
assert r_eo == QQ(1)/2
tr_ratio = sqrt((sv - 1)/(2*sv - 1))   # trapped-share ratio even/odd at same s
lim_tr = limit(tr_ratio, sv=oo)
assert (lim_tr - 1/sqrt(2)).simplify_full() == 0
print("\n    THE CLOCK IDENTITIES (even = +time axis vs odd = none, SAME s):")
print("      (i)  Omega-deficit ratio even/odd = 1/2 EXACTLY at every s")
print("           (the clock HALVES the rotation deficit — the flip factor)")
print("      (ii) trapped-share ratio even/odd = sqrt((s-1)/(2s-1)) -> 1/sqrt2")
print("           (the Born amplitude) monotonically from below:")
for s in [3, 7, 11, 15, 50]:
    print("           s=%-3d ratio = %.6f" % (s, float(sqrt((s - 1)/(2*s - 1)))))
print("      flag only (053b): trapped^2 = 1/(2s-1) vs Omega-deficit = 1/(2s)")
print("      agree at O(1/s^2) — amplitude^2 ~ probability shape in the")
print("      ladder asymptotics; recorded, not claimed.")

with open(os.path.join(OUT, "118_transitions_termination.json"), "w") as fh:
    json.dump(results, fh, indent=1, default=str)
print("\n[saved] _out/118_transitions_termination.json")
print("=" * 74)
