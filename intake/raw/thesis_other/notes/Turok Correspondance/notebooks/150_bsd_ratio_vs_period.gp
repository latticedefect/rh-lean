\\ Turok notebook 150 (2026-09-07) — copy of thesis receipt 05_brandt_hamiltonian/sage/32a_bsd_ratio_vs_period.gp; output in _out/ under this notebook's name.
\\ 150_bsd_ratio_vs_period.gp (2026-09-07); run with `sage -gp -q < 150_bsd_ratio_vs_period.gp`
\\ The Link 3b ratio R = L'(f^s1,1)L'(f^s2,1)/Reg, Reg = 5 h_1 h_2 (Ch7 7.3.1b), recomputed at 38 digits
\\ directly from PARI's Petersson norms and twisted central values (the L' cancels):
\\   h_i(D) = sqrt|D| L'_i L(f^si x chi_D,1) / (8 pi^2 [G(1):G_0(167)] <f^si,f^si>)
\\   R(D)   = (8 pi^2)^2 [G(1):G_0(167)]^2 pet_11 pet_22 / (5 |D| L_{D,1} L_{D,2})
\\ compared with the real period Omega of the golden surface from 32_period_at_200_bits.sage.
\\ Extends 11_qm_brandt_arithmetic/sage/104a_gross_zagier_ingredients_167.gp.
\\ Hypotheses registered before the run:
\\   H1 R(D) is the same for every unit-rung Heegner D (N(c)^2 = 1)   predict HOLDS
\\   H2 R = Omega_int = Omega_eigen/sqrt5 to 25+ digits               predict HOLDS
\\ output: _out/150_bsd_ratio_vs_period.txt
default(realprecision, 40);
default(parisize, 4*10^9);
read("_out/32_omega.gp");
{
mf = mfinit([167, 2, 1], 0);
E = mfeigenbasis(mf);
K = mffields(mf);
idx = 0; for(i = 1, #E, if(poldegree(K[i]) == 2, idx = i));
F = E[idx];
fs = mfsymbol(mf, F);
pet = mfpetersson(fs);
p11 = pet[1,1]; p22 = pet[2,2];
print("Petersson matrix diagonal: ", p11, "  ", p22);
print("index [G(1):G_0(167)] = ", 168);
L = lfunmf(mf, F);
L1 = lfun(L[1], 1, 1); L2 = lfun(L[2], 1, 1);
print("a_2 embedding 1 = ", lfunan(L[1],2)[2], "   a_2 embedding 2 = ", lfunan(L[2],2)[2]);
print("L'(f^s1,1) = ", L1);
print("L'(f^s2,1) = ", L2);
print("L'L'       = ", L1*L2);
C = (8*Pi^2)^2 * 168^2 * p11 * p22 / 5;
print("");
print("  D      L(f^s1 x chi_D,1)                      L(f^s2 x chi_D,1)                      R(D) = L'L'/Reg");
foreach([-15, -20, -23, -35, -39, -40, -43], D,
  T1 = lfuntwist(L[1], D); T2 = lfuntwist(L[2], D);
  v1 = lfun(T1, 1); v2 = lfun(T2, 1);
  R = C / (abs(D) * v1 * v2);
  h1 = sqrt(abs(D)) * L1 * v1 / (8*Pi^2 * 168 * p11);
  h2 = sqrt(abs(D)) * L2 * v2 / (8*Pi^2 * 168 * p22);
  print(D, "  ", v1, "  ", v2);
  print("        h_1 = ", h1, "   h_2 = ", h2, "   Reg = 5 h1 h2 = ", 5*h1*h2);
  print("        R(D) = ", R, "   R - omega_int = ", R - omega_int);
);
print("");
print("omega_eigen (32, 200 bits) = ", omega_eigen);
print("omega_int = omega_eigen/sqrt5 = ", omega_int);
print("omega_eigen/omega_int = ", omega_eigen/omega_int, "   sqrt5 = ", sqrt(5));
D = -20;
T1 = lfuntwist(L[1], D); T2 = lfuntwist(L[2], D);
R0 = C / (abs(D) * lfun(T1,1) * lfun(T2,1));
print("R(-20) - omega_int  = ", R0 - omega_int);
print("R(-20) / omega_int  = ", R0 / omega_int);
print("BSD with c_167 = 1, tors = 1: |Sha| * m^2 / index^2 = R/omega = ", R0/omega_int);
print("  (m = the height normalisation factor of thread check F; m = 1 is receipt 104 as it stands)");
}
