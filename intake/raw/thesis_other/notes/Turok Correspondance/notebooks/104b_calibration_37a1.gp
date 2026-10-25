\\ 104b_calibration_37a1.gp (2026-09-05): PARI/GP calibration of the Gross-Zagier normalisation on 37a1; output _out/104_gp_calib.txt
default(realprecision, 38);
default(parisize, 10^9);
{
mf = mfinit([37, 2, 1], 0);
E = mfeigenbasis(mf); K = mffields(mf);
print("37: eigenbasis ", #E, " fields ", K);
for(i = 1, #E,
  F = E[i]; fs = mfsymbol(mf, F); pet = mfpetersson(fs); L = lfunmf(mf, F);
  print("form ", i, "  a_2..a_5 = ", mfcoefs(F, 5), "  pet = ", pet, "  L(1) = ", lfun(L, 1), "  L'(1) = ", lfun(L, 1, 1));
  foreach([-7, -11, -40, -47], D, T = lfuntwist(L, D); print("   D = ", D, "  L(f x chi_D,1) = ", lfun(T, 1), "  feq ", lfuncheckfeq(T)));
);
}
