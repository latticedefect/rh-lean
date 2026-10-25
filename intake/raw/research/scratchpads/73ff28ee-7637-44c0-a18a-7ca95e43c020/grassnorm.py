import numpy as np, sys
from sympy import primerange
y = np.linspace(-7, 7, 28001); dy = y[1]-y[0]
w = np.exp(-y**2)
logV = np.zeros_like(y, dtype=complex)
done = 0
for P in [10, 100, 1000, 10**4, 10**5, 10**6]:
    ps = np.array(list(primerange(done+1, P+1)), dtype=float)
    for chunk in np.array_split(ps, max(1, len(ps)//2000)):
        lp = np.log(chunk)
        logV += np.log1p(-np.exp(-np.outer(y, lp)*1j) / np.sqrt(chunk)).sum(axis=1)
    done = P
    V2 = np.exp(2*logV.real)
    norm2 = (V2*w).sum()*dy / (w.sum()*dy)
    mert = np.prod([1+1/p for p in primerange(2, P+1)])
    print(f"P={P:>8}  window mean |V_P|^2 = {norm2:12.5f}   prod(1+1/p) = {mert:9.4f}   ratio = {norm2/mert:8.4f}", flush=True)
