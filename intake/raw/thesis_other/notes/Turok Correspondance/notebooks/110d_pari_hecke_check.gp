default(parisize, 4*10^9);
{
mfh = mfinit([668, 3/2], 1); bij = mfkohnenbijection(mfh); KB = mfkohneneigenbasis(mfh, bij); Kv = KB[3];
col = 0; for(i = 1, matsize(Kv)[2], cc = Kv[,i]; for(r = 1, #cc, if(type(cc[r]) == "t_POLMOD" && poldegree(cc[r].mod) == 2, col = cc; break)); if(col != 0, break));
g = mflinear(mfh, col);
foreach([9, 25, 49], m,
  Tg = mfhecke(mfh, g, m);
  cg = mfcoefs(g, 60); cT = mfcoefs(Tg, 60);
  lam = 0; for(n = 1, 61, if(cg[n] != 0, lam = cT[n]/cg[n]; break));
  ok = 1; for(n = 1, 61, if(cT[n] != lam*cg[n], ok = 0));
  print("PARI mfhecke T(", m, "): eigen? ", ok, "  eigenvalue ", lift(lam));
);
S = mfshimura(mfh, g);
print("Shimura lift: space ", mfparams(S[1]), "  a_1..a_8 = ", lift(mfcoefs(S[2], 8)));
cg = mfcoefs(g, 30); print("g: c(0..30) = ", lift(cg));
}
