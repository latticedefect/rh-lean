\\ Quick test, 2026-11-21: data for ClosedPolynomial.lean (models of the rational roots, expansions, Phi_4, cofactors).
\\ Run from the repository root: /opt/homebrew/bin/gp -q intake/raw/plans_2026-11-21/closed_polynomial/scratch/lean_data.gp < /dev/null
default(parisize, 800000000);
Phi2 = polmodular(2);
\\ models y^2 = x^3 + a x + b with the given j
{
mods = [[1728, [1,0,0,-1,0]], [8000, [0,4,0,2,0]], [-3375, [0,0,0,-35,-98]], [287496,[0,0,0,-11,-14]], [54000,[0,0,0,-15,22]], [16581375,[0,0,0,-595,-5586]]];
for (i = 1, #mods, E = ellinit(mods[i][2]); print("model ", mods[i][2], " j = ", E.j, " disc = ", factor(E.disc)));
}
hasse(f, q) = polcoef(Mod(1,q) * f^((q-1)/2), q-1);
{
fs = [[x^3-x, -4], [x^3+4*x^2+2*x, -8], [x^3-35*x-98, -7], [x^3-11*x-14, -4], [x^3-15*x+22, -3], [x^3-595*x-5586, -7]];
for (i = 1, #fs, bad = 0;
  forprime (q = 11, 2000, if (q == 7, next); s = (hasse(fs[i][1], q) == 0); t = (kronecker(fs[i][2], q) == -1); if (s != t, bad++; print("  mismatch ", fs[i], " q=", q)));
  print(fs[i], " Hasse criterion mismatches 11..2000: ", bad));
}
P1 = subst(Phi2, y, x);
A = subst(Phi2, y, z); B = subst(Phi2, x, z);
R = polresultant(A, B, z);
Q = R / (x - y)^3;
P2 = subst(Q, y, x);
H15 = x^2 + 191025*x - 121287375;
f4 = (x - 287496)*(x - 54000)^2*(x + 3375)^2*H15^2;
print("P2 / f4 = ", P2 / f4);
print("phi4diag expanded: ", f4);
H32 = x^2 - 52250000*x + 12167000000; H23 = x^3 + 3491750*x^2 - 5151296875*x + 12771880859375; H31 = x^3 + 39491307*x^2 - 58682638134*x + 1566028350940383;
f8 = (x - 16581375)^2*(x - 287496)^2*(x + 3375)^2*H32*H23^2*H31^2;
A3 = subst(Q, y, z); R3 = polresultant(A3, B, z); Q3 = R3 / Phi2^2; P3 = subst(Q3, y, x);
print("P3 / f8 = ", P3 / f8);
print("phi8diag expanded: ", f8);
print("Phi4 bivariate: ", Q);
print("Phi4 terms: ", #Vec(Q), "  max coeff digits: ", vecmax(apply(t -> if(t==0,0,#digits(abs(t))), concat(apply(c -> Vec(c), Vec(Q))))));
\\ Bezout: U*A + V*B = R in z
W = polresultantext(A, B, z);
print("res check: ", W[3] == R);
print("U: ", W[1]);
print("V: ", W[2]);
print("U length chars: ", #Str(W[1]), "  V: ", #Str(W[2]));
