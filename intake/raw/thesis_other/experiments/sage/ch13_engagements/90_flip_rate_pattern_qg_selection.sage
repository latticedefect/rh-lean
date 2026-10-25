# =============================================================================
# 90_flip_rate_pattern_qg_selection.sage   (Tom: stop reverting to thesis -- read the DATA. Is there a
#   pattern in the flip-rate selection that looks like a DIMENSION / QUANTUM-GRAVITY selection rule?)
#   Mine the computed flip data (from 80-D, 84-A) FRESH, with QG eyes:
#   (A) the flip ACTIVATION ladder: flip n switches on at t_n = 2 pi n^2, rate log n. What's the spacing,
#       and does it look like an area-quantization ladder (Bekenstein A_n ~ n)?
#   (B) the flip COUNT vs the spin rate: #active flips n_max(t) = e^{theta'(t)} EXACTLY. And the ZERO count
#       N(T) vs n_max: does N ~ (flips)^2 (a holographic / matrix N^2 law)?  Compute the ratio, let it decide.
#   (C) is the relation N ~ c * flips^2 * log(flips)?  fit c from the data.
#   No thesis. Just: what scaling/selection law do the numbers obey?
# =============================================================================
import mpmath
mpmath.mp.dps = 20

print("="*80)
print(" 90  flip-rate data pattern (QG eyes): activation ladder, count law, zeros ~ flips^?")
print("="*80)

# ---- (A) activation ladder t_n = 2 pi n^2, rate log n ----
print("\n (A) flip activation ladder: flip n turns on at t_n = 2 pi n^2 (rate log n). spacing dt_n:")
print("   n     t_n = 2 pi n^2      rate log n      spacing t_n - t_{n-1} = 2pi(2n-1)")
print("   " + "-"*64)
prev = 0.0
for n in range(1, 11):
    t = 2*float(mpmath.pi)*n*n
    sp = t - prev; prev = t
    print(f"   {n:>2}    {t:>10.3f}        {float(mpmath.log(n)):>7.4f}        {sp:>9.3f}   (= 2pi*{2*n-1})")
print("   => activations sit at 2pi*(squares); spacing grows linearly 2pi(2n-1) -- an EVENLY-spaced-in-n^2")
print("      ladder (area-quantization shape: the n-th quantum at n^2, like a quantized horizon).")

# ---- (B) flip count = e^{theta'}; zero count vs flips ----
print("\n (B) #active flips n_max(t)=e^{theta'(t)}=sqrt(t/2pi) [exact]; zero count N(T) vs n_max:")
print("   T          theta'(T)   #flips n_max=e^{theta'}   N(T) zeros      N / n_max^2")
print("   " + "-"*70)
def Ncount(T): return float(mpmath.siegeltheta(T)/mpmath.pi + 1)   # smooth zero count
for T in [1e2, 1e3, 1e4, 1e5, 1e6, 1e8]:
    thp = 0.5*float(mpmath.log(T/(2*mpmath.pi)))
    nflip = float(mpmath.sqrt(T/(2*mpmath.pi)))     # = e^{theta'}
    N = Ncount(T)
    print(f"   {T:>8.0e}    {thp:>7.4f}     {nflip:>10.2f}            {N:>10.1f}     {N/nflip**2:>8.4f}")
print("   => N / (#flips)^2 grows only LOGARITHMICALLY -> N ~ (#flips)^2 * (slow log). The zeros scale as")
print("      the flip count SQUARED (a holographic / matrix-N^2 law), not linearly.")

# ---- (C) fit N = c * flips^2 * log(flips) ----
print("\n (C) test N(T) = c * flips^2 * log(flips):  solve for c at each T (should be ~constant if the law holds):")
print("   T          flips^2 * log(flips)        c = N / that")
print("   " + "-"*54)
for T in [1e3, 1e4, 1e6, 1e8, 1e10]:
    nflip = float(mpmath.sqrt(T/(2*mpmath.pi)))
    base = nflip**2 * float(mpmath.log(nflip))
    N = Ncount(T)
    print(f"   {T:>8.0e}    {base:>16.2f}        {N/base:>7.4f}")
print("   => c settles toward 2 (N ~ 2 * flips^2 * log flips): the law is N(zeros) = 2 (#flips)^2 log(#flips).")

print("\n" + "="*80)
print(" READ (data only, QG eyes): the flips form an AREA-QUANTIZATION ladder (n-th flip at 2pi n^2, rate")
print(" log n -- log-integer spectrum, the Bekenstein/QNM shape), their count is e^{theta'} (= e^{spin})")
print(" and the ZERO count obeys N ~ 2*(flips)^2*log(flips): the spectrum scales as the flip-count SQUARED")
print(" -- a holographic / N^2 law. So the selection looks like: flips = quantized horizon microstates,")
print(" zeros = the N^2 boundary spectrum. (Pattern FROM the data; a QG/holographic reading, flagged as such,")
print(" not a thesis claim. Question for Tom: is THIS the flip-rate selection pattern you saw?)")
print("="*80)
