\\ Quick test (not a receipt): level 167 in exponents. Every eigenvalue of T_2 is 2^rho + 2^(1-rho); the photon is
\\ rho = 1; the rung-k quantity in exponents is the power sum 2^(k rho) + 2^(k(1-rho)) (the Dickson polynomial
\\ D_k(lambda, 2)), and the sum over the 15 curves is 2(2^k + 1) - #X_0(167)(F_{2^k}).
\\ Run: /opt/homebrew/bin/gp -q intake/raw/plans_2026-11-21/closed_polynomial/scratch/level167.gp < /dev/null
default(realprecision, 28);
{
q = 167; mf = mfinit([q, 2], 1); M = mfheckemat(mf, 2); P = charpoly(M);
print("level ", q, ": supersingular curves ", 1 + mfdim([q,2],1), "; cusp Hecke polynomial of T_2: ", factor(P));
r = polroots(P); lam = vector(#r, i, real(r[i]));
print("largest |eigenvalue| off the photon / 2 sqrt 2: ", vecmax(abs(lam)) / (2*sqrt(2)));
\\ exponents: lambda = 2 sqrt 2 cos(theta), rho = 1/2 + i theta / log 2
th = vector(#lam, i, acos(lam[i] / (2*sqrt(2))));
print("angles theta/pi of the 14 cusp eigenvalues (exponent rho = 1/2 + i theta/log 2): ", vecsort(vector(#th, i, round(1000*th[i]/Pi)/1000.)));
for (k = 1, 8,
  cusp = sum(i = 1, #lam, 2 * 2^(k/2) * cos(k * th[i]));        \\ sum of alpha^k + beta^k over cusp eigenvalues
  phot = 2^k + 1;
  N = 2^k + 1 - round(cusp);
  hecke = round(sum(i = 1, #lam, 2^(k/2) * sin((k+1) * th[i]) / sin(th[i]))) + 2^(k+1) - 1;   \\ tr B_{2^k}
  print("k=", k, ":  photon ", phot, "   cusp power sum ", round(cusp), "   total over the 15 curves ", phot + round(cusp), "   #X_0(167)(F_{2^", k, "}) = ", N, "   (Hecke tr B_{2^", k, "} = ", hecke, ")"));
\\ golden pair
g1 = (sqrt(5) - 1) / 2; g2 = -(1 + sqrt(5)) / 2;
print("golden pair: lambda = ", g1, " and ", g2, ";  theta/pi = ", acos(g1/(2*sqrt(2)))/Pi, " and ", acos(g2/(2*sqrt(2)))/Pi);
print("rung 2 on the golden pair (lambda^2 - 2): ", g1^2 - 2, " and ", g2^2 - 2, "   (the two are exchanged)");
}
