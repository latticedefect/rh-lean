"""Usage: sage -python run_ladder.py <n> <vertex A|B|C> <Rmax> <out.json> [kmin] [mb_fac] [step] [kextra] [rmin]
Computes all eigenvalues r <= Rmax of Delta(2,3,n)\\H, Neumann and Dirichlet sectors, from the expansion about the given vertex."""
import sys, json, time
sys.path.insert(0, __import__('os').path.dirname(__import__('os').path.abspath(__file__)))
from tri_solver import *
n = int(sys.argv[1]); V = sys.argv[2]; Rmax = float(sys.argv[3]); out = sys.argv[4]
kmin = int(sys.argv[5]) if len(sys.argv) > 5 else 7
mbf = float(sys.argv[6]) if len(sys.argv) > 6 else 2.5
step = float(sys.argv[7]) if len(sys.argv) > 7 else 0.004
kextra = float(sys.argv[8]) if len(sys.argv) > 8 else 12.0
rmin = float(sys.argv[9]) if len(sys.argv) > 9 else 0.0
t0 = time.time()
S = Solver(n, V, kmin=kmin, mb_fac=mbf, kextra=kextra)
res = scan(S, Rmax, step=step, verbose=False, rmin=rmin)
data = dict(n=n, vertex=V, Rmax=Rmax, kmin=kmin, mb_fac=mbf, step=step, kextra=kextra, rmin=rmin, secs=round(time.time() - t0, 1),
            geometry=dict(dcheck=S.T.dcheck, dPQ=S.T.dPQ, rhomax=S.T.rhomax, m=S.T.m), cand=res)
json.dump(data, open(out, 'w'))
good = {s: sorted(round(b, 9) for a, b, c, d in res[s] if c < 1e-6 and a == 'r') for s in res}
lam = {s: [round(b, 9) for a, b, c, d in res[s] if c < 1e-6 and a == 'lam'] for s in res}
dbt = {s: sorted((round(b, 6), '%.0e' % c) for a, b, c, d in res[s] if 1e-6 <= c < 1e-2) for s in res}
print(f"n={n} V={V} Rmax={Rmax} secs={time.time()-t0:.0f}  N:{len(good['N'])}+{len(lam['N'])}  D:{len(good['D'])}+{len(lam['D'])}  doubtful:{dbt}")
