\\ 110a_kohnen_lift_of_the_golden_form.gp (2026-09-05, v2): the Kohnen plus-space eigenform g of weight 3/2 at level
\\ 4*167 attached to the golden newform. PARI's mflinear mishandles t_POLMOD coefficients (control at level 44 exact with
\\ integers), so the eigenform column A + y*B is split into two rational forms and recombined in Sage (receipt 110).
\\ run: sage -gp -q < 110a_kohnen_lift_of_the_golden_form.gp > _out/110_gp_raw.txt
default(parisize, 4*10^9);
{
mfh = mfinit([668, 3/2], 1); bij = mfkohnenbijection(mfh); KB = mfkohneneigenbasis(mfh, bij); Kv = KB[3];
col = 0; for(i = 1, matsize(Kv)[2], cc = Kv[,i]; for(r = 1, #cc, if(type(cc[r]) == "t_POLMOD" && poldegree(cc[r].mod) == 2, col = cc; break)); if(col != 0, break));
n = #col; A = vector(n); B = vector(n);
for(r = 1, n, L = lift(col[r]); if(type(L) == "t_POL", A[r] = polcoef(L, 0); B[r] = polcoef(L, 1), A[r] = L; B[r] = 0));
gA = mflinear(mfh, A~); gB = mflinear(mfh, B~);
print("COEFFS_A ", mfcoefs(gA, 1000));
print("COEFFS_B ", mfcoefs(gB, 1000));
}
