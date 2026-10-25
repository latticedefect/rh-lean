\\ 104a_gross_zagier_ingredients_167.gp (2026-09-05): PARI/GP; run with `sage -gp -q < 104a_gross_zagier_ingredients_167.gp`; output _out/104_gp_raw.txt
default(realprecision, 38);
default(parisize, 2*10^9);
{
mf = mfinit([167, 2, 1], 0);
E = mfeigenbasis(mf);
K = mffields(mf);
print("eigenbasis size ", #E, "  fields ", K);
idx = 0; for(i = 1, #E, if(poldegree(K[i]) == 2, idx = i));
F = E[idx];
print("golden orbit index ", idx, "  field ", K[idx], "  a_1..a_8 = ", mfcoefs(F, 8));
fs = mfsymbol(mf, F);
pet = mfpetersson(fs);
print("Petersson <F,F> (per embedding?): ", pet);
L = lfunmf(mf, F);
print("number of L-functions: ", #L);
for(j = 1, #L,
  Lj = L[j];
  print("--- embedding ", j, "  a_2 = ", lfunan(Lj, 2)[2]);
  print("  L(1)   = ", lfun(Lj, 1));
  print("  L'(1)  = ", lfun(Lj, 1, 1));
  print("  feq    = ", lfuncheckfeq(Lj));
  foreach([-15, -20, -23, -35], D,
    T = lfuntwist(Lj, D);
    print("  D = ", D, "  L(f x chi_D, 1) = ", lfun(T, 1), "  cond ", lfunparams(T)[1], "  feq ", lfuncheckfeq(T));
  );
);
}
