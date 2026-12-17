from sage.all import *
import numpy as np
# radial reduction of the (q+1)-regular tree with defect V at the root:
# psi_0 component and shells r>=1; symmetric radial operator on shells
def top_eig(q, V, depth=400):
    n = depth+1
    A = np.zeros((n,n))
    # radial symmetric: root<->shell1 weight sqrt(q+1), shell r<->r+1 weight sqrt(q)
    A[0,1]=A[1,0]=np.sqrt(q+1)
    for r in range(1,depth):
        A[r,r+1]=A[r+1,r]=np.sqrt(q)
    A[0,0]=V
    return np.linalg.eigvalsh(A)[-1]
for q in [2,3,5]:
    eta = 0.5*np.log(q)
    Vc = 2*np.sinh(eta)
    print("q=%d  2sqrt(q)=%.4f  Vc=2sinh(eta)=(q-1)/sqrt(q)=%.4f  1/sqrt(q)=%.4f"%(q,2*np.sqrt(q),Vc,1/np.sqrt(q)))
    for V in [0.9*Vc, 1.1*Vc, 2*np.sinh(2*eta), 3.0]:
        E = top_eig(q,V)
        xi = np.arccosh(max(E/(2*np.sqrt(q)),1.0))
        print("   V=%.4f  top E=%.5f  2sinh(eta+xi)=%.5f   (E above band edge? %s)"%(V,E,2*np.sinh(eta+xi), E>2*np.sqrt(q)+1e-3))
    print("   V=2sinh(2eta)=%.4f puts the bound state at q+1=%d"%(2*np.sinh(2*eta), q+1))
