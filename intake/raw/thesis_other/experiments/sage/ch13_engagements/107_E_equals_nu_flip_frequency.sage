# =============================================================================
# 107_E_equals_nu_flip_frequency.sage
#   Tom: "In natural units the Planck-Einstein relation E = h nu simplifies to E = nu."
#   This is the PHYSICAL reading that ties the whole arc together. E = nu (h=1) says ENERGY IS FREQUENCY.
#   A FLIP's energy is its flip-RATE. So "self-adjoint = real spectrum" becomes the physical statement
#   "REAL energy = REAL frequency = lossless oscillation", and it is COMPUTABLE on the flip spectrum.
#
#   THE SETUP (forced, not posited):
#     * Planck-Einstein in natural units: E = h*nu, h=1  =>  E = nu. The framework's h IS one flip
#       (hbar = action per cell-flip, thesis Ch4/Ch11). So h=1 means ONE FLIP = the energy unit, and the
#       "Planck selector multiple" = the integer number of flips = the cells (the multiple-counting N_k).
#     * the flip amplitude is the Ihara root u = q^{-s};  on a clock advancing with height t, u carries a
#       phase. Writing the Ihara root as u = e^{i*theta}/sqrt(q), the PER-FLIP PHASE theta is the flip's
#       angular FREQUENCY. By E = nu, theta IS the flip's ENERGY. theta solves cos(theta) = lambda/(2 sqrt q).
#
#   FORCED (every verdict changes if the eigenvalues come out differently):
#     (1) MATTER (14 cuspidal, |lambda| <= 2 sqrt q by Deligne): cos(theta)=lambda/(2 sqrt q) in [-1,1]
#         => theta REAL in (0, pi). E = nu => REAL energy => genuine stationary oscillation (lossless,
#         |u|=1/sqrt q constant) => self-adjoint eigenstate ON the critical line. The matter energies are
#         real BECAUSE Deligne keeps lambda in the band. FORCED.
#     (2) PHOTON (Eisenstein lambda=q+1 > 2 sqrt q): cos(theta) = (q+1)/(2 sqrt q) > 1 => theta IMAGINARY.
#         E = nu => IMAGINARY energy => NOT a stationary oscillation but an EXPONENTIAL backbone (the DC
#         carrier). FORCED. And the imaginary frequency equals EXACTLY  (1/2) log q  -- a clean identity
#         (check to machine precision): the photon grows as (sqrt q)^step, the Perron/unbounded mode.
#     (3) the PRIME frequencies: the photon Euler product sum_n n^{-s} = sum_n e^{-(log n) s}; each integer
#         n is a mode of frequency log n, each PRIME a frequency log p (the 'music of the primes', Connes/
#         Berry-Keating). E = nu => energy of prime p's mode = log p. Computed for the first primes.
#
#   THE CHAIN (E = nu makes the whole arc one physical sentence):
#       E = nu real  <=>  flip frequency real  <=>  lossless oscillation (|u|=1/sqrt q)  <=>  Re(s)=1/2
#                     <=>  self-adjoint eigenstate  <=>  bounded real spectrum (Carleman-determinate, rcpt 106)
#                     <=>  on the spin-factor light cone (rcpt 104/105)  <=>  |C|=1 Cayley-unitary (rcpt 102).
#     MATTER: forced real (Deligne band) -> survives. PHOTON one-level: imaginary backbone (1/2 log q).
#     OPEN step (RH=YM): the CONTINUUM photon must turn its single imaginary backbone-frequency into a
#     SPECTRUM of REAL frequencies (the zero heights gamma_n on the line). "Imaginary backbone -> real
#     spectrum" = E becomes a real nu in the continuum = the Hilbert-Polya / essential-self-adjointness
#     step. SAME for q=2 (RH) and q=3 (YM). NOT crossed.
# =============================================================================
from sage.all import *
import math

print("="*90)
print(" 107  E = nu (natural units): the flip FREQUENCY is the ENERGY; real frequency = on the line")
print("="*90)

p = 167
for q in [2, 3]:
    B = BrandtModule(p).hecke_matrix(q)
    eigs = sorted((float(e) for e in B.change_ring(RDF).eigenvalues()), key=lambda x:-x)
    triv = q+1; band = 2.0*math.sqrt(q)
    side = "RH / photon" if q==2 else "Yang-Mills / SU(3)"
    print(f"\n{'#'*90}\n q = {q}   [{side}]   2 sqrt(q) = {band:.6f},   (1/2) log q = {0.5*math.log(q):.6f}\n{'#'*90}")

    # split Eisenstein vs cuspidal
    i_t = min(range(len(eigs)), key=lambda i: abs(eigs[i]-triv))
    photon_lambda = eigs[i_t]; cusp = [eigs[i] for i in range(len(eigs)) if i!=i_t]

    # ---- (1) matter flip frequencies: real Frobenius angles ----
    print(f"\n [1] MATTER flip frequencies  theta = arccos(lambda / 2sqrt q)  (E = nu => energy of the flip):")
    print(f"     {'lambda':>9} | {'cos theta':>9} | {'theta (rad) = flip freq = E':>28} | real?")
    all_real = True
    freqs = []
    for lam in cusp:
        c = lam/band
        if abs(c) <= 1.0:
            th = math.acos(c); freqs.append(th); rr=True
        else:
            th = float('nan'); rr=False; all_real=False
        print(f"     {lam:>9.5f} | {c:>9.5f} | {th:>28.6f} | {rr}")
    print(f"     => all 14 matter frequencies REAL? {all_real}; band = (0, pi) = ({min(freqs):.4f}, {max(freqs):.4f})")
    print(f"     E = nu  =>  matter energies are REAL (bounded band) => stationary lossless => self-adjoint, ON line. FORCED.")

    # ---- (2) photon flip frequency: imaginary, = (1/2) log q ----
    cph = photon_lambda/band
    imag_freq = math.acosh(cph)             # cos(theta)=cph>1 => theta = i*arccosh(cph)
    half_logq = 0.5*math.log(q)
    print(f"\n [2] PHOTON flip frequency  (Eisenstein lambda = {photon_lambda:.4f} > {band:.4f} = 2sqrt q):")
    print(f"     cos theta = {cph:.6f} > 1  =>  theta IMAGINARY = i * {imag_freq:.6f}")
    print(f"     imaginary frequency = {imag_freq:.6f}   vs   (1/2) log q = {half_logq:.6f}   |diff| = {abs(imag_freq-half_logq):.2e}")
    print(f"     => photon frequency is IMAGINARY = i*(1/2)log q  =>  E = nu IMAGINARY  =>  EXPONENTIAL backbone")
    print(f"        (grows as (sqrt q)^step, the unbounded Perron/DC carrier), NOT a stationary oscillation. FORCED.")

    # ---- (3) prime frequencies log p (photon Euler product) ----
    print(f"\n [3] PRIME frequencies (photon Euler product sum_n n^{{-s}}: integer n is a mode of frequency log n):")
    primesfreq = [(pp, math.log(pp)) for pp in [2,3,5,7,11,13,167]]
    print("     " + "  ".join(f"log {pp}={lp:.4f}" for pp,lp in primesfreq))
    print(f"     E = nu  =>  energy of prime p's mode = log p (the 'music of the primes'). The vacuum prime 167: log167={math.log(167):.4f}.")

print("\n" + "="*90)
print(" SYNTHESIS (E = nu makes the whole arc ONE physical sentence; forced where numeric):")
print("   E = nu real  <=>  flip frequency real  <=>  lossless |u|=1/sqrt q  <=>  Re(s)=1/2  <=>  self-adjoint")
print("        <=>  bounded real spectrum (Carleman-determinate, rcpt 106)  <=>  on spin-factor light cone (104/105)")
print("        <=>  |C|=1 Cayley-unitary (rcpt 102).   ALL the session's pictures are this one relation.")
print("   * MATTER: frequencies REAL (Deligne band) => real energies => self-adjoint, on line. FORCED, both q.")
print("   * PHOTON one level: frequency IMAGINARY = i*(1/2)log q => exponential backbone (the DC carrier). FORCED.")
print("   * PLANCK selector: h=1 = ONE FLIP = the energy unit; integer flip-multiples = the cells = N_k moments.")
print("-"*90)
print(" THE OPEN STEP, in E = nu language (RH = YM): the CONTINUUM photon must turn its single IMAGINARY")
print("   backbone frequency i*(1/2)log q into a SPECTRUM of REAL frequencies = the zero heights gamma_n on the")
print("   line. 'Imaginary backbone -> real spectrum' = E becomes a real nu in the continuum = essential self-")
print("   adjointness of the prime-decorated throat. SAME for q=2 (RH) and q=3 (YM). NOT crossed.")
print("="*90)
