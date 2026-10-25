default(parisize, 4*10^9);
{
mfh = mfinit([668, 3/2], 1); bij = mfkohnenbijection(mfh); mf2 = bij[1]; M = bij[2]; Kb = bij[3];
E = mfeigenbasis(mf2); Kf = mffields(mf2); idx = 0; for(i = 1, #E, if(poldegree(Kf[i]) == 2, idx = i)); F = E[idx];
print("mf2 params ", mfparams(mf2), " dim ", mfdim(mf2), "; M size ", matsize(M), "; Kohnen basis size ", matsize(Kb));
v = mftobasis(mf2, F); print("F on mf2 basis: length ", #v);
w = M * v; print("M*v length ", #w);
g2 = mflinear(mfh, Kb * w);
co = mfcoefs(g2, 200);
print("g2 c(15), c(20), c(23), c(43), c(163): ", lift(co[16]), " | ", lift(co[21]), " | ", lift(co[24]), " | ", lift(co[44]), " | ", lift(co[164]));
print("ratios c(15)/c(20), c(43)/c(20), c(52)/c(20), c(120)/c(20): ", lift(co[16]/co[21]), " | ", lift(co[44]/co[21]), " | ", lift(co[53]/co[21]), " | ", lift(co[121]/co[21]));
}
