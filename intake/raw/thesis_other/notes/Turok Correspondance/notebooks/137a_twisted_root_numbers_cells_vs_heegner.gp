\\ 137a_twisted_root_numbers_cells_vs_heegner.gp (2026-09-06): root number and central value of the twisted
\\ L-function L(f_6 x chi_D, s) of the golden newform at level 167, both real places, for every fundamental
\\ discriminant -3 >= D >= -43: inert D (vacuum cells, (D/167) = -1) against Heegner D ((D/167) = +1).
\\ run: sage -gp -q < 137a_twisted_root_numbers_cells_vs_heegner.gp > _out/137a_twisted_root_numbers.txt
default(realprecision, 25);
default(parisize, 2*10^9);
{
mf = mfinit([167, 2, 1], 0); E = mfeigenbasis(mf); K = mffields(mf);
idx = 0; for(i = 1, #E, if(poldegree(K[i]) == 2, idx = i)); F = E[idx];
L = lfunmf(mf, F);
Ds = []; forstep(D = -3, -43, -1, if(isfundamental(D), Ds = concat(Ds, [D])));
print("fundamental D: ", Ds);
for(j = 1, #L, Lj = L[j]; print("--- embedding ", j, "  a_2 = ", lfunan(Lj, 2)[2]);
  r0 = lfunrootres(Lj); print("  rootno(f) = ", r0[3], "  L(1) = ", lfun(Lj, 1), "  L'(1) = ", lfun(Lj, 1, 1));
  foreach(Ds, D, T = lfuntwist(Lj, D); r = lfunrootres(T);
    print("  D = ", D, "  (D/167) = ", kronecker(D, 167), "  h = ", qfbclassno(D), "  rootno = ", r[3],
          "  L(f x chi_D, 1) = ", lfun(T, 1), "  feq ", lfuncheckfeq(T))));
}
