\\ 10a_wild_central_values_pari.gp -- 2026-09-07, main session.
\\ Independent check of receipt 09b: central values L(f,1) of the twelve wild embeddings and L'(f,1) of the
\\ two golden embeddings in S_2(Gamma_0(167)), by PARI's mfinit/mfsplit/lfunmf (no Brandt matrices).
default(realprecision, 25);
mf = mfinit([167,2,1], 1);
sp = mfsplit(mf);
F = mfeigenbasis(mf);
print("orbits: ", #F, "  degrees: ", vector(#F, i, poldegree(mfparams(F[i])[4] * 0 + 1)));
{
for (i = 1, #F,
  L = lfunmf(mf, F[i]);
  if (type(L) != "t_VEC", L = [L]);
  print("orbit ", i, " with ", #L, " embeddings:");
  for (j = 1, #L,
    a2 = mfcoefs(F[i], 2)[3];
    e = lfunrootres(L[j])[3];
    v1 = lfun(L[j], 1);
    d1 = lfun(L[j], 1, 1);
    print("  emb ", j, "  eps=", round(real(e)), "  L(1)=", real(v1), "  L'(1)=", real(d1));
  );
);
}
