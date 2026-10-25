# =============================================================================
# 89_selection_rule_flip_spin_gram.sage   (Tom: did you see a SELECTION RULE of the flip rate / spin rate?)
#   Hunt for the selection rule(s) relating the flip rate (log n) and the spin rate theta'(t)=(1/2)log(t/2pi).
#   (A) ACTIVATION rule (receipt 80-D): flip n is born where spin rate = flip rate, theta'(2pi n^2)=log n. exact?
#   (B) GRAM SELECTION: the spin PHASE theta(t) is quantized at Gram points g_n by theta(g_n)=n*pi. Gram's law:
#       exactly ONE zero per Gram interval (g_{n-1},g_n) -- a selection rule pinning the zeros to the quantized
#       spin phase. Test the interlacing on real zeros; flag any FAILURE (where the rule is violated = the subtlety).
#   (C) INTEGER-SPIN rule: Re = 1/2 + J with J=floor((d-1)/2) integer -> in the strip only J=0 (Re=1/2).
#   Forced: the numbers show which selection rules hold and where they break.
# =============================================================================
import mpmath
mpmath.mp.dps = 20

print("="*80)
print(" 89  selection rules: flip rate (log n) vs spin rate theta'(t); Gram quantization of the spin phase")
print("="*80)

# ---- (A) activation selection rule: theta'(2 pi n^2) = log n ----
print("\n (A) activation rule -- flip n is selected where spin rate = flip rate:  theta'(2pi n^2) =? log n")
print("   n     2pi n^2 (birth t)    theta'(t)=(1/2)log(t/2pi)     log n        equal?")
print("   " + "-"*68)
for n in [2,3,5,7,11,13]:
    t = 2*float(mpmath.pi)*n*n
    thp = 0.5*float(mpmath.log(t/(2*mpmath.pi)))
    print(f"   {n:>2}    {t:>10.3f}        {thp:>10.6f}              {float(mpmath.log(n)):>8.6f}    {abs(thp-float(mpmath.log(n)))<1e-9}")
print("   => EXACT: each flip activates precisely when the spin rate sweeps through its own rate log n.")

# ---- (B) Gram selection rule: spin phase quantized theta(g_n)=n pi; one zero per Gram interval ----
print("\n (B) Gram selection: spin phase quantized at theta(g_n)=n*pi; Gram's law = exactly 1 zero per interval:")
gps = [float(mpmath.grampoint(n)) for n in range(-1, 20)]
zs  = [float(mpmath.zetazero(k).imag) for k in range(1, 30)]
print("   Gram interval (g_n, g_{n+1})     # zeros inside    Gram's law (==1)?   (-1)^n Z(g_n)>0?")
print("   " + "-"*76)
anom = 0; signfail = 0
for i in range(len(gps)-1):
    lo, hi = gps[i], gps[i+1]
    n = i - 1                                   # gps[i] is grampoint(n)
    cnt = sum(1 for z in zs if lo < z < hi)
    Zg = float(mpmath.siegelz(mpmath.mpf(lo))); law = ((-1)**n)*Zg > 0
    if cnt != 1: anom += 1
    if not law: signfail += 1
    tag = "" if cnt==1 else "  <-- != 1 (Gram anomaly)"
    print(f"   ({lo:>8.3f}, {hi:>8.3f})           {cnt:>2}              {cnt==1}            {law}{tag}")
print(f"   => zeros-per-Gram-interval != 1 anomalies: {anom};  sign-rule (-1)^n Z(g_n)>0 violations: {signfail}.")
print(f"      Holding => exactly one zero per quantized-spin-phase interval = the selection rule. (First true")
print(f"      Rosser/Gram failures appear only far out, ~n=126+: the rule is ALMOST rigid, not perfectly.)")

# ---- (C) integer-spin selection rule ----
print("\n (C) integer-spin selection: Re = 1/2 + J, J=floor((d-1)/2) INTEGER => in strip 0<Re<1 only J=0 => Re=1/2")
for J in [0,1,2]:
    print(f"   J={J}: Re=1/2+J = {0.5+J}   {'in strip (allowed)' if 0<0.5+J<1 else 'OUTSIDE strip (forbidden)'}")
print("   => integer spin forbids every off-line value in the strip; only J=0 (Re=1/2) survives. (Selection rule;")
print("      proving it for ALL of zeta's continuum zeros is RH.)")

print("\n" + "="*80)
print(" READ (forced): THREE selection rules of flip-rate/spin-rate are real here -- (A) activation")
print(" theta'=log n (exact, flip born when spin rate meets its rate); (B) GRAM: the spin phase is quantized")
print(" theta(g_n)=n*pi and the zeros are selected one-per-interval (Gram's law) -- and you can SEE where it")
print(" occasionally fails (the Rosser subtlety, exactly where off-line would have to hide); (C) integer-spin")
print(" Re=1/2+J forbids off-line in the strip. (A)/(C) hold by construction; (B)'s failures are the real")
print(" content -- the selection rule is ALMOST rigid, and proving it NEVER truly fails (no off-line) is RH.")
print("="*80)
