\\ heegner_107_two_place_ratio_2026_09_20.gp
\\ Fixed-level Gross--Zagier ratio test at P=107 against the signed
\\ Kohnen eigenform.  The Kohnen coefficients are generated independently
\\ from T(9) on the plus space, not inserted from a saved table.  This
\\ computes twisted L-value ratios, not geometric Neron--Tate heights or a
\\ cofinal RH limit.
default(realprecision, 38);
default(parisize, 1500000000);
hmat(m) = {my(M=matrix(d,d),w,x);for(i=1,d,w=mftobasis(mfh,mfhecke(mfh,G[i],m));x=matsolve(KtK,Kb~*w);for(r=1,d,M[r,i]=x[r]));M;};
{
  P = 107;
  mf = mfinit([P, 2, 1], 0);
  E = mfeigenbasis(mf);
  K = mffields(mf);
  if(K[1] != y^2-y-1, error("first orbit is not the golden orbit"));
  if(mfcoefs(E[1], 2)[3] != Mod(y-1, K[1]),
    error("quadratic field alone did not select the strict T(2) golden orbit"));
  L = lfunmf(mf, E[1]);
  pet = mfpetersson(mfsymbol(mf, E[1]));
  Ds = [-7, -15, -20, -43, -51, -67];
  mfh = mfinit([4*P, 3/2], 1);
  Kb = mfkohnenbasis(mfh);
  d = matsize(Kb)[2];
  G = vector(d, i, mflinear(mfh, Kb[,i]));
  KtK = Kb~*Kb;
  ygold = Mod(t, t^2-t-1);
  M9 = hmat(9);
  V = matker(M9 + (ygold+1)*matid(d));
  if(matsize(V)[2] != 1, error("golden T(9) eigenspace is not one-dimensional"));
  v = V[,1];
  if(hmat(25)*v != (-ygold-1)*v || hmat(49)*v != (2*ygold-3)*v,
    error("Kohnen T(25)/T(49) eigenvalues do not match the weight-two orbit"));
  C = mfcoefs(mflinear(mfh, Kb*v), 2*P);
  cbase = C[16];
  if(cbase == 0, error("D=-15 Kohnen normalization coefficient vanishes"));
  print("P=", P, " golden_field=", K[1]);
  print("Kohnen_plus_dim=", d, " golden_eigenspace_dim=", matsize(V)[2]);
  for(i = 1, #Ds, print("D=", Ds[i], " normalized_c=", C[1-Ds[i]]/cbase));
  maxerr = 0.;
  for(j = 1, #L,
    Lj = L[j];
    a2 = lfunan(Lj, 2)[2];
    yj = a2 + 1;
    root = lfunrootres(Lj)[3];
    if(root != -1, error("the selected golden L-function is not odd"));
    Lprime = lfun(Lj, 1, 1);
    base = lfun(lfuntwist(Lj, -15), 1);
    baseheight = sqrt(15)*Lprime*base/(8*Pi^2*(P+1)*pet[j,j]);
    print("embedding=", j, " a2=", a2, " y=", yj,
      " root=", root, " base_height(-15)=", baseheight);
    for(i = 1, #Ds,
      D = Ds[i];
      if(!isfundamental(D) || kronecker(D, P) != 1,
        error("D is not an eligible split fundamental discriminant"));
      lv = lfun(lfuntwist(Lj, D), 1);
      height = sqrt(-D)*Lprime*lv/(8*Pi^2*(P+1)*pet[j,j]);
      ratio = height/baseheight;
      cval = subst(lift(C[1-D]/cbase), t, yj);
      predicted = cval^2;
      relerr = abs(ratio-predicted)/predicted;
      maxerr = max(maxerr, relerr);
      print("D=", D, " GZ_height=", height, " ratio=", ratio,
        " signed_square=", predicted, " relerr=", relerr);
    );
  );
  print("maximum_relative_error=", maxerr);
  if(maxerr > 1e-25, error("height ratios failed the signed-square test"));
}
