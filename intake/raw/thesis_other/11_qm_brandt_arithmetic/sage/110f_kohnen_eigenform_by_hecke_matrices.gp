\\ 110f (2026-09-05): the golden Kohnen eigenform from PARI's OWN Hecke operators on the Kohnen plus space of S_{3/2}(668),
\\ bypassing mfkohneneigenbasis: matrices of T(9), T(25), T(49) on the 14-dim Kohnen basis, then the eigenvector with
\\ T(9) = -y (y^2 = y + 1), checked against T(25) = -1 and T(49) = y - 3.  Output: c(n) = A(n) + y B(n), n = 0..1000.
default(parisize, 4*10^9);
mfh = mfinit([668, 3/2], 1); Kb = mfkohnenbasis(mfh); d = matsize(Kb)[2];
G = vector(d, i, mflinear(mfh, Kb[,i]));
KtK = Kb~ * Kb;
hmat(m) = { my(M = matrix(d, d), w, x); for(i = 1, d, w = mftobasis(mfh, mfhecke(mfh, G[i], m)); x = matsolve(KtK, Kb~ * w); for(r = 1, d, M[r, i] = x[r])); M; }
M9 = hmat(9); M25 = hmat(25); M49 = hmat(49);
print("charpoly T(9)  on Kohnen+ : ", factor(charpoly(M9)));
print("charpoly T(25) on Kohnen+ : ", factor(charpoly(M25)));
print("commute [T9,T25] = 0: ", M9*M25 == M25*M9);
y = Mod(t, t^2 - t - 1);
V = matker(M9 - (-y)*matid(d));
print("golden eigenspace of T(9) (eigenvalue -y): dim ", matsize(V)[2]);
v = V[,1];
print("T(25) v = -v: ", M25*v == -v, "   T(49) v = (y-3) v: ", M49*v == (y-3)*v);
coef = Kb * v;
n = #coef; A = vector(n); B = vector(n);
for(r = 1, n, L = lift(coef[r]); if(type(L) == "t_POL", A[r] = polcoef(L, 0); B[r] = polcoef(L, 1), A[r] = L; B[r] = 0));
gA = mflinear(mfh, A~); gB = mflinear(mfh, B~);
print("COEFFS_A ", mfcoefs(gA, 1000));
print("COEFFS_B ", mfcoefs(gB, 1000));
