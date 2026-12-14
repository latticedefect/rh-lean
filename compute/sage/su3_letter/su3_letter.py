# SU(3) Haar with one adjoint letter at fugacity r: partition function and normalised moments.
# Periodic trapezoid on the maximal torus (spectrally accurate). sage -python su3_letter.py
import numpy as np
N = 360
t = 2*np.pi*np.arange(N)/N
A, B = np.meshgrid(t, t, indexing='ij')
th = [A, B, -A-B]
z = [np.exp(1j*x) for x in th]
vdm = np.abs((z[0]-z[1])*(z[0]-z[2])*(z[1]-z[2]))**2
haar = vdm/ (6.0)            # Weyl: mean over torus of |Delta|^2/|W| = 1
def schur(lam):
    lam = list(lam)+[0]*(3-len(lam))
    num = np.array([[z[i]**(lam[j]+2-j) for j in range(3)] for i in range(3)])
    den = np.array([[z[i]**(2-j) for j in range(3)] for i in range(3)])
    def det3(M):
        return (M[0][0]*(M[1][1]*M[2][2]-M[1][2]*M[2][1]) - M[0][1]*(M[1][0]*M[2][2]-M[1][2]*M[2][0]) + M[0][2]*(M[1][0]*M[2][1]-M[1][1]*M[2][0]))
    return det3(num)*np.conj(det3(den))/6.0   # chi_lambda * haar, no division
def mean(f): return np.nanmean(f)
print("Haar mass:", mean(haar).real)
reps = {(1,0):(1,0,0),(1,1):(2,1,0),(3,0):(3,0,0),(2,1):(3,1,0),(2,2):(4,2,0),(4,1):(5,1,0),(3,3):(6,3,0)}
for r in [0.5, 1/3, 1/7]:
    det = (1-r)**2
    for i in range(3):
        for j in range(3):
            if i!=j: det = det*(1-r*z[i]/z[j])
    w = haar/det
    Z = mean(w).real
    print(f"r={r:.4f}  Z={Z:.10f}  1/((1-r^2)(1-r^3))={1/((1-r**2)*(1-r**3)):.10f}")
    for (a,b),lam in reps.items():
        m = mean(schur(lam)/det).real/Z
        print(f"   <chi_({a},{b})> = {m:.10f}", end='')
        guess = {(1,0):0,(1,1):r+r**2,(3,0):r**3,(2,1):0,(2,2):r**2+r**3+r**4,(3,3):r**3+r**4+r**5+r**6}.get((a,b))
        print(f"   guess {guess}" if guess is not None else "")
