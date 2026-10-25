# The levels collectively (2026-10-22) — numerics behind Bridge/PhotonCollective.lean

Constructed levels θ_S = 36 θ_b(t/√j) θ_b(t√j); ψ = θ_b − b0 − b0/t; C_j(s) = ∫_0^∞ ψ(t/√j)ψ(t√j) t^{s−1} dt.

check.py  — (★) M_j(s) = 36 C_j(s) + 6[Λ(s)(j^{s/2}+j^{−s/2}) + Λ(s−1)(j^{1−s/2}+j^{s/2−1})]:
            |diff| ≤ 7e-25 at j = 1, 2, 5; s = 1+3i, 0.7+1.3i.  (Lean: level_M_eq)
check2.py — C_j(1+2ix) is real and C_{1/j} = C_j; it changes sign in j (x = 2: C_4 < 0, C_256 < 0);
            C_j ~ −(1/3) j^{−1/2} Re(j^{−ix} Λ(1+2ix)) as j → ∞ (poles of Λ at 0, 1).
check3.py — (★★) ∫_0^∞ C_j(1+2ix) j^{y−1} dj = Λ(½−y+ix)Λ(½+y+ix) = |Λ(½+y+ix)|², to 10 digits at
            (x,y) = (2,0.2), (2,0), (3.53,0), (7.07,0), (7.07,0.3), (5,0.37).  (Lean: collective_moment)

Reading: the j-moments of the levels' connected centre values are |Λ_b|² off the line; a zero of L(η₀) at ½+y+ix
is exactly a vanishing moment (completed_eq_zero_iff_moment). Since C_j changes sign, positivity of the levels
does not force the moments ≠ 0; the non-vanishing is the open input, equivalent to the strip RH for L(η₀).

## Zeros of the constructed levels R_j in [0.05,1.5]×[0.5,16] (sweep.py → sweep.out, 2026-10-22)

R_j(s) = L(s)(1+j^{−s}) + Λ(s−1)/(jG) + 6C_j/(G j^{s/2}) (from level_M_eq). Cell-winding count + findroot.
L(η₀) zeros in range: ½+8.0397i, ½+11.2492i, ½+14.1347i (ζ), ½+15.7046i.
- j=1,2,4: exact zero at 1.5+14.1347i = ζ(s−1) factor: these levels are pure Eisenstein
  (j=1: F_1 = 2ζ(s)ζ(s−1)(1−3^{1−s}), checked to 12 digits; levels 3, 6, 12 have no cusp forms).
- j=1: 0.980+11.655i, 1.5+14.135i; no zeros near the line.  j=2: only 1.5+14.135i.
- j=3: first L-zero lights up off the line, 0.697+8.006i.  j=4: 0.519+7.999i; 0.818+11.099i lighting up.
- j=6: 0.4975+8.0386i, 0.4638+11.2221i, 0.4453+13.7676i, 1.062+15.532i.  j=8: none with Re>0.55.
- |Re−½| of the four zeros:  j=12: 1.9e-6, 8.3e-5, 1.5e-3, 5.9e-3;  j=16: 6.8e-8, 2.0e-7, 5.4e-5, 1.7e-5;
  j=32: 5.8e-13, 1.9e-11, 4.8e-10, 4.8e-9;  j=64: 0, 0, 8.9e-16, 3.4e-15 (double rounding).
Reading: tightening the window lights L(η₀)'s zeros up from the right and locks them onto Re s = ½ (Hurwitz, with
R_j → L proved in Lean); every off-line level zero dies by j = 8. This is RH for L(η₀) up to height 16, already known.
