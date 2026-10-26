import numpy as np, sys
R="/Users/tomblackburn/Developer/new-physics/openai-math/research/sage_2026-10-24/brandt_rows/rows_%d.npz"
FIX={5003:0,20021:2,50021:2}
for p in (5003,20021,50021):
    Z=np.load(R%p); N=int(Z["window"]); S=Z["G"][1][1].real; D=Z["D_f%d_r1"%FIX[p]].real; a=Z["aeta"]
    print(p,"N",N,"p/108",p/108,"NMAX",int(Z["NMAX"]))
    nz=np.nonzero(D)[0]; print(" first D nonzero", nz[:12], D[nz[:12]])
    print(" 6N=",6*p/108)
    for m in (1,2,3):
        lo,hi=int(m*N*0.8),int(m*N*1.25)
        print("  D mass in [%d,%d]: sum %.1f  sum|.| %.1f ; target 6*eps*N*a(m)=%.1f"%(lo,hi,D[lo:hi].sum(),abs(D[lo:hi]).sum(),6*p/108*a[m]))
    df=S-6*a; nzd=np.nonzero(np.abs(df)>1e-9)[0]; print(" first S!=6a", nzd[:8], df[nzd[:8]])
