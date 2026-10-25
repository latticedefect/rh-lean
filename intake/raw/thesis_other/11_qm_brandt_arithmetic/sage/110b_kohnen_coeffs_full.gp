\\ 110b_kohnen_coeffs_full.gp (2026-09-05): full coefficient vector c(0..1000) of the golden Kohnen eigenform, lifted.
default(parisize, 4*10^9);
{
mfh = mfinit([668, 3/2], 1); bij = mfkohnenbijection(mfh); KB = mfkohneneigenbasis(mfh, bij); Kv = KB[3];
for(i = 1, matsize(Kv)[2], col = Kv[,i]; P = 0; for(r = 1, #col, if(type(col[r]) == "t_POLMOD", P = col[r].mod; break));
  if(P != 0 && poldegree(P) == 2, g = mflinear(mfh, col); co = mfcoefs(g, 1000); print("COEFFS ", lift(co))));
}
