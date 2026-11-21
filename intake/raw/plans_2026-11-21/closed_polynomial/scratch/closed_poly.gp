\\ Quick test (not a receipt), 2026-11-21. Tom: "we should be able to pull it out ... I don't think we know how to get
\\ the closed polynomial out". Claim tested: the trace of the Brandt matrix B_n at a prime level q is the number of
\\ roots, with multiplicity, of ONE integer polynomial Phi_n(X,X) (the diagonal of the modular polynomial) that are
\\ supersingular mod q; for n = 4 plus the dimension (the multiplication-by-2 part of T_4).
\\ Independent side: PARI's trace form of S_2(Gamma_0(q)): tr B_n = sigma(n) + (trace of a_n on cusp forms).
\\ Run: /opt/homebrew/bin/gp -q intake/raw/plans_2026-11-21/closed_polynomial/scratch/closed_poly.gp
default(parisize, 800000000);
Phi2 = polmodular(2);                                  \\ Phi_2(x,y)
P1 = subst(Phi2, y, x);                                \\ Phi_2(X,X)
print("Phi_2(X,X) = ", P1);
print("factor: ", factor(P1));
A = subst(Phi2, y, z); B = subst(Phi2, x, z);
R = polresultant(A, B, z);                             \\ Res_z(Phi_2(x,z), Phi_2(z,y)) = Phi_4(x,y) (x-y)^3
Q = R / (x - y)^3;
if (denominator(Q) != 1, print("division by (x-y)^3 not exact"));
P2 = subst(Q, y, x);                                   \\ Phi_4(X,X), up to sign
print("deg Phi_4(X,X) = ", poldegree(P2));
print("factor: ", factor(P2));
\\ rung 3: Res_z(Phi_4(x,z), Phi_2(z,y)) = Phi_8(x,y) Phi_2(x,y)^2 (a cyclic 4-isogeny then a 2-isogeny: 18 = 12 + 2*3)
A3 = subst(Q, y, z);
R3 = polresultant(A3, B, z);
Q3 = R3 / Phi2^2;
if (denominator(Q3) != 1, print("division by Phi_2^2 not exact"));
P3 = subst(Q3, y, x);                                  \\ Phi_8(X,X), up to sign
print("deg Phi_8(X,X) = ", poldegree(P3));
print("factor: ", factor(P3));
ssroots(P, q) =
{
  my(F = factormod(P, q), c = 0, g, e, d, r);
  for (i = 1, matsize(F)[1],
    g = F[i,1]; e = F[i,2]; d = poldegree(g);
    if (d == 1, r = -polcoef(g, 0) / polcoef(g, 1); if (ellissupersingular(r), c += e));
    if (d == 2, r = ffgen(g); if (ellissupersingular(r), c += 2 * e)));
  c
}
QMAX = 5000;
bad1 = 0; bad2 = 0; bad3 = 0; n = 0; first1 = []; first2 = []; first3 = [];
{
forprime (q = 5, QMAX,
  n++;
  tf = mftraceform([q, 2]);
  h = 1 + mfdim([q, 2], 1);
  t2 = 3 + mfcoef(tf, 2); t4 = 7 + mfcoef(tf, 4); t8 = 15 + mfcoef(tf, 8);
  c1 = ssroots(P1, q); c2 = ssroots(P2, q); c3 = ssroots(P3, q);
  if (c1 != t2, bad1++; if (#first1 < 12, first1 = concat(first1, [[q, c1, t2]])));
  if (c2 + h != t4, bad2++; if (#first2 < 12, first2 = concat(first2, [[q, c2 + h, t4]])));
  if (c3 + t2 != t8, bad3++; if (#first3 < 12, first3 = concat(first3, [[q, c3 + t2, t8]])));
  if (q <= 31, print("q=", q, "  dim=", h, "  rung1: ss roots ", c1, " trace ", t2, "   rung2: ss roots + dim ", c2 + h, " trace ", t4, "   rung3: ss roots + tr B_2 ", c3 + t2, " trace ", t8)));
}
print("levels tested: ", n, " (primes 5..", QMAX, ")");
print("rung 1 (Phi_2(X,X)) mismatches [q, count, trace]: ", bad1, "  ", first1);
print("rung 2 (Phi_4(X,X)) mismatches: ", bad2, "  ", first2);
print("rung 3 (Phi_8(X,X)) mismatches: ", bad3, "  ", first3);
\\ The coin formula read off the factorisation of Phi_8(X,X) (a root of the class polynomial of discriminant D is
\\ supersingular mod q exactly when q does not split in Q(sqrt D)); checked against PARI's traces.
coin3(q) = (1 - kronecker(-4, q)) + (1 - kronecker(-8, q)) + 2 * (1 - kronecker(-7, q)) + 3 * (1 - kronecker(-23, q)) + 3 * (1 - kronecker(-31, q));
coin1(q) = (1 - kronecker(-4, q)) / 2 + (1 - kronecker(-8, q)) / 2 + (1 - kronecker(-7, q));
badc = 0; firstc = []; nc = 0;
{
forprime (q = 5, QMAX,
  nc++;
  tf = mftraceform([q, 2]);
  t2 = 3 + mfcoef(tf, 2); t8 = 15 + mfcoef(tf, 8);
  if (t8 - t2 != coin3(q) || t2 != coin1(q), badc++; if (#firstc < 12, firstc = concat(firstc, [[q, t8 - t2, coin3(q), t2, coin1(q)]]))));
}
print("rung 3 coin formula tr B_8 - tr B_2 = (1-chi_{-4}) + (1-chi_{-8}) + 2(1-chi_{-7}) + 3(1-chi_{-23}) + 3(1-chi_{-31}), and rung 1: levels ", nc, ", mismatches ", badc, "  ", firstc);
