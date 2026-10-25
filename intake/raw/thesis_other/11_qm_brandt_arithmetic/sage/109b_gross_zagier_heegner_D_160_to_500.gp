\\ 109b_gross_zagier_heegner_D_160_to_500.gp (2026-09-05): receipt 104a extended to every fundamental Heegner discriminant
\\ STOPPED 2026-09-05 11:15 (Tom: "that is dumb") after 11 of 49 D at place 1: superseded by the Kohnen form of receipt 110, which gives the multiplier at every Heegner D from its coefficients. Partial raw kept in _out/109b_gp_raw.txt; no receipt assembled.
\\ -500 < D < -160 for level 167 (167 split in Q(sqrt D), D < -4): per real place L'(f,1), L(f x chi_D, 1), Petersson norm.
\\ run: sage -gp -q < 109b_gross_zagier_heegner_D_160_to_500.gp > _out/109b_gp_raw.txt
default(realprecision, 38);
default(parisize, 4*10^9);
{
mf = mfinit([167, 2, 1], 0); E = mfeigenbasis(mf); K = mffields(mf);
idx = 0; for(i = 1, #E, if(poldegree(K[i]) == 2, idx = i)); F = E[idx];
fs = mfsymbol(mf, F); pet = mfpetersson(fs); print("pet = ", pet);
L = lfunmf(mf, F);
Ds = []; forstep(D = -160, -500, -1, if(isfundamental(D) && kronecker(D, 167) == 1, Ds = concat(Ds, [D])));
print("Heegner D (fundamental, 167 split): ", Ds);
for(j = 1, #L, Lj = L[j]; print("--- embedding ", j, "  a_2 = ", lfunan(Lj, 2)[2]); print("  L'(1) = ", lfun(Lj, 1, 1));
  foreach(Ds, D, T = lfuntwist(Lj, D); print("  D = ", D, "  h = ", qfbclassno(D), "  L(f x chi_D, 1) = ", lfun(T, 1), "  feq ", lfuncheckfeq(T))));
}
