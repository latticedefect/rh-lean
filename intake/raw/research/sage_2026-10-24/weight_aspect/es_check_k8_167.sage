# es_check_k8_167.sage -- fallback for the (p, k) = (167, 8) cell of es_identity.sage: CuspForms(Gamma0(167), 8).hecke_matrix(n)
# (q-expansion basis) is slow (k = 6 took 226 s); here the trace on S_8(Gamma0(167)) is taken from the sign +1 cuspidal
# modular symbols (same Hecke module, same traces) and compared with the Eichler-Selberg formula of es_lib.sage, n <= 20.
import os, sys, json, time
HERE = os.path.dirname(os.path.abspath(sys.argv[0]))
load(os.path.join(HERE, 'es_lib.sage'))
t0 = time.time()
M = ModularSymbols(Gamma0(167), 8, sign=1).cuspidal_subspace()
tr_ms = [ZZ(M.hecke_matrix(n).trace()) for n in range(1, 21)]
tr_es = [trace_ES(167, 8, n)[0] for n in range(1, 21)]
mism = [n for n in range(1, 21) if tr_ms[n - 1] != tr_es[n - 1]]
print('p=167 k=8 dim=%d  ES == modular symbols (sign +1, cuspidal) for n=1..20: %s  mismatch %s  traces %s  [%.1fs]' % (
    M.dimension(), not mism, mism, tr_ms, time.time() - t0))
json.dump({'p': 167, 'k': 8, 'dim': int(M.dimension()), 'traces_modsym': [int(v) for v in tr_ms], 'traces_ES': [str(v) for v in tr_es],
           'mismatch': [int(v) for v in mism]}, open(os.path.join(HERE, 'es_check_k8_167.json'), 'w'), indent=1, default=str)
