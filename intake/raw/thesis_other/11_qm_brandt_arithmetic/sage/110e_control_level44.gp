default(parisize, 2*10^9);
{
mfh = mfinit([44, 3/2], 1); print("S_{3/2}(44) dim ", mfdim(mfh), " Kohnen+ dim ", matsize(mfkohnenbasis(mfh))[2]);
bij = mfkohnenbijection(mfh); KB = mfkohneneigenbasis(mfh, bij); Kv = KB[3];
print("BEIGEN size ", matsize(Kv), "  entry types col 1: ", vector(min(5, matsize(Kv)[1]), r, type(Kv[r,1])));
g = mflinear(mfh, Kv[,1]); cg = mfcoefs(g, 40); print("11a Kohnen form c(0..40): ", lift(cg));
Tg = mfhecke(mfh, g, 9); cT = mfcoefs(Tg, 40); lam = 0; for(n = 1, 41, if(cg[n] != 0, lam = cT[n]/cg[n]; break)); ok = 1; for(n = 1, 41, if(cT[n] != lam*cg[n], ok = 0));
print("mfhecke T(9) eigen? ", ok, " eigenvalue ", lam, "  (11a has a_3 = -1)");
S = mfshimura(mfh, g); print("Shimura lift a_1..a_7: ", mfcoefs(S[2], 7), "  (11a: 1,-2,-1,2,1,2,-2)");
\\ direct eigenbasis on the half-integral space?
iferr(EB = mfeigenbasis(mfh); print("mfeigenbasis on S_{3/2}: ", #EB, " forms"), err, print("mfeigenbasis on half-integral space: ", err));
iferr(SP = mfsplit(mfh); print("mfsplit on S_{3/2}: fields ", SP[2]), err, print("mfsplit: ", err));
}
