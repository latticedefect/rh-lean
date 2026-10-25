"""Through-level Hecke carrier spectral spread, exact matrices and 128-bit intervals."""
from sage.all import *
from pathlib import Path
import json, hashlib

src = Path(__file__).resolve()
if src.name.endswith('.sage.py'):
    src = src.with_suffix('')
R = RealIntervalField(128)
checks = []
def check(name, claim):
    assert bool(claim), name
    checks.append(name)
def pp_terms(P):
    for q in prime_range(2, P+1):
        n, e = ZZ(q), 1
        while n <= P:
            yield n, q, e
            n *= q
            e += 1
def scalar_bounds(P):
    c, r = R(0), R(0)
    for n, q, e in pp_terms(P):
        beta = R(q).log()/R(n).sqrt()
        c += beta * (1 if n == P else sigma(n))
        r += beta if n == P else R(q).log()*(e+1)
    return c, r

rows=[]
for P in [23, 67, 107, 167, 383]:
    M=BrandtModule(P)
    M.hecke_matrix(P, algorithm='brandt')
    B=matrix(QQ,M.hecke_matrix(2, algorithm='brandt'))
    I=identity_matrix(QQ,B.nrows())
    G=diagonal_matrix(QQ,[1/QQ(w) for w in M.monodromy_weights()])
    V=(B*B+B-I).right_kernel().basis_matrix().transpose()
    N=V.transpose()*G*V
    check(str(P)+'_golden_dimension',V.ncols()==2)
    A=zero_matrix(R,2)
    for n,q,e in pp_terms(P):
        T=matrix(QQ,M.hecke_matrix(n, algorithm='brandt'))
        C=N.inverse()*V.transpose()*G*T*V
        check(str(P)+'_'+str(n)+'_invariant',T*V==V*C)
        check(str(P)+'_'+str(n)+'_selfadjoint',N*C==C.transpose()*N)
        degree=1 if n==P else sigma(n)
        check(str(P)+'_'+str(n)+'_photon',all(sum(row)==degree for row in T.rows()))
        eig=matrix(AA,C).eigenvalues()
        bound=AA(1) if n==P else (e+1)*AA(n).sqrt()
        check(str(P)+'_'+str(n)+'_ramanujan',all(abs(t)<=bound for t in eig))
        A+=R(q).log()/R(n).sqrt()*(degree*identity_matrix(R,2)-C.change_ring(R))
    disc=A.trace()**2-4*A.det()
    check(str(P)+'_positive_discriminant',disc.lower()>0)
    lo=(A.trace()-disc.sqrt())/2
    hi=(A.trace()+disc.sqrt())/2
    c,r=scalar_bounds(P)
    check(str(P)+'_positive_carrier',lo.lower()>0)
    check(str(P)+'_spectral_enclosure',(lo-(c-r)).lower()>0 and ((c+r)-hi).lower()>0)
    row={'level':int(P),'dimension':int(V.ncols()),'degree_mass':str(c),
         'ramanujan_radius':str(r),'relative_radius_bound':str(r/c),
         'eigen_min':str(lo),'eigen_max':str(hi),'condition_number':str(hi/lo),
         'bottom_normalized_eigen_min':'1/8 (exact by definition)',
         'bottom_normalized_eigen_max':str(hi/(8*lo))}
    rows.append(row)
    print(json.dumps(row),flush=True)

scalar_rows=[]
for P in [1009,10007,100003]:
    c,r=scalar_bounds(P)
    scalar_rows.append({'level':P,'relative_radius_bound':str(r/c),
                        'condition_number_bound':str((c+r)/(c-r))})
    check(str(P)+'_radius_below_mass',(c-r).lower()>0)

payload={'all_pass':True,'checks_passed':len(checks),'checks':checks,
         'interval_precision_bits':128,'coefficients':'Actual log(q)/sqrt(q^e), all prime powers through P; ramified degree one.',
         'golden_blocks':rows,'uniform_cuspidal_bounds':scalar_rows,
         'source_sha256':hashlib.sha256(src.read_bytes()).hexdigest(),
         'scope':'Finite interval certificates and exact rational/algebraic checks. No continuum quadrature, all-level Lean proof, or RH proof.'}
out=src.parent/'_out'/'golden_carrier_spread_2026_09_12.json'
out.write_text(json.dumps(payload,indent=2,default=int)+'\n')
print('checks_passed',len(checks),flush=True)
