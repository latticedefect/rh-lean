\\ Compute the Petersson Gram of receipt 110's signed level-167 Kohnen form.
\\ The form g=A+y B, y^2-y-1=0, has c(20)=1.
\\ First run: mfsymbol at parisize 4 GB overflowed for both components.
\\ This retry starts at 6 GB and permits PARI to grow to 12 GB.
\\ Retry status: interrupted in the FIRST mfsymbol call after prolonged
\\ full-CPU work at about 4.6 GB resident memory. No Petersson Gram value
\\ was produced. Increasing the stack did not fix the runtime bottleneck.
default(parisizemax, 12000000000);
default(parisize, 6000000000);
default(realprecision, 38);
mfh=mfinit([668, 3/2], 1);
Kb=mfkohnenbasis(mfh);
d=matsize(Kb)[2];
G=vector(d, i, mflinear(mfh, Kb[,i]));
KtK=Kb~*Kb;
hmat(m)={my(M=matrix(d,d),w,z); for(i=1,d,w=mftobasis(mfh,mfhecke(mfh,G[i],m)); z=matsolve(KtK,Kb~*w); for(r=1,d,M[r,i]=z[r])); M;};
M9=hmat(9);
y=Mod(t,t^2-t-1);
V=matker(M9+y*matid(d));
print("KOHNEN_DIM=", d, " EIGEN_DIM=", matsize(V)[2]);
v=V[,1];
coef=Kb*v;
nn=#coef;
A=vector(nn);
B=vector(nn);
for(r=1,nn,L=lift(coef[r]); if(type(L)=="t_POL", A[r]=polcoef(L,0); B[r]=polcoef(L,1), A[r]=L; B[r]=0));
gA=mflinear(mfh,A~);
gB=mflinear(mfh,B~);
print("C20_A=", mfcoefs(gA,20)[21], " C20_B=", mfcoefs(gB,20)[21]);
print("BUILD_SYMBOLS");
sA=mfsymbol(mfh,gA);
sB=mfsymbol(mfh,gB);
print("SYMBOLS_READY");
PAA=mfpetersson(sA);
PAB=mfpetersson(sA,sB);
PBB=mfpetersson(sB);
print("PAA_NORMALIZED=",PAA);
print("PAB_NORMALIZED=",PAB);
print("PBB_NORMALIZED=",PBB);
