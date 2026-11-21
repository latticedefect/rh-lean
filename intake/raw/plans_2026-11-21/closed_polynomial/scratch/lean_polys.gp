\\ Quick test, 2026-11-21: the polynomials of ClosedPolynomial.lean §5 in Lean syntax (one per line).
\\ Run from the repository root: /opt/homebrew/bin/gp -q intake/raw/plans_2026-11-21/closed_polynomial/scratch/lean_polys.gp < /dev/null
default(parisize, 800000000);
Phi2 = polmodular(2);
A = subst(Phi2, y, z); B = subst(Phi2, x, z);
R = polresultant(A, B, z);
Q = R / (x - y)^3;
W = polresultantext(A, B, z);
print("CHECK phi2 = ", Phi2 == x^3 + y^3 - x^2*y^2 + 1488*(x^2*y + x*y^2) - 162000*(x^2 + y^2) + 40773375*x*y + 8748000000*(x + y) - 157464000000000);
print("CHECK bezout = ", W[1]*A + W[2]*B == Q*(x-y)^3);
print("PHI4 ", Q);
print("U ", W[1]);
print("V ", W[2]);
H15 = x^2 + 191025*x - 121287375;
print("PHI4DIAG ", (x - 287496)*(x - 54000)^2*(x + 3375)^2*H15^2);
H32 = x^2 - 52250000*x + 12167000000; H23 = x^3 + 3491750*x^2 - 5151296875*x + 12771880859375; H31 = x^3 + 39491307*x^2 - 58682638134*x + 1566028350940383;
print("PHI8DIAG ", (x - 16581375)^2*(x - 287496)^2*(x + 3375)^2*H32*H23^2*H31^2);
