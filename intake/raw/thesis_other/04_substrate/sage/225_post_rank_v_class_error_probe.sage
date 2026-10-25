"""Post-rank-crossover moving V-class-error operator at prime levels.

Tests P=1009 and 1601 from the all-prime outer-tower option.  They have
fewer prime-power teeth in (P/2,P) than Brandt class modes, so the finite
rank obstruction seen below 677 no longer forces an error eigenvalue -1.
The PARI newform trace Gram is checked against actual T2,T3,T5,T7 Brandt
products at both levels.  Numerical eigenvalues are diagnostics only.
"""

from sage.all import (BrandtModule, QQ, NumberField, PolynomialRing, factor,
                      gp, matrix, vector)
from pathlib import Path
import hashlib
import json
import math
import numpy as np


source=Path(__file__).resolve()
if source.name.endswith(".sage.py"):
    source=source.with_suffix("")
out_dir=source.parent/"_out"
checks=[]


def check(name,condition):
    passed=bool(condition)
    checks.append({"name":name,"passed":passed})
    if not passed:
        raise AssertionError(name)


def parse(s):
    return R(s.replace("^","**"))


def phi(u):
    z=math.exp(2*u)
    return sum((2*math.pi**2*k**4*math.exp(4.5*u)-
                3*math.pi*k*k*math.exp(2.5*u))*math.exp(-math.pi*k*k*z)
               for k in range(1,17))


R=PolynomialRing(QQ,"y")
controls=(2,3,5,7)
rows=[]

for P in (1009,1601):
    labels=[]
    for n in range(P//2+1,P):
        fac=list(factor(n))
        if len(fac)==1:
            q,a=fac[0]
            labels.append((n,int(q),int(a)))
    entries=labels+[(q,q,1) for q in controls]
    N=len(labels)
    G=matrix(QQ,len(entries),len(entries),0)
    gp.eval("mf=mfinit([%d,2],0); E=mfeigenbasis(mf);"%P)
    orbit_count=int(gp.eval("#E"))
    degree_sum=0
    for orbit in range(1,orbit_count+1):
        fpoly=parse(gp.eval("mfparams(E[%d])[4]"%orbit))
        degree=int(fpoly.degree())
        degree_sum+=degree
        K=NumberField(fpoly,"a")
        a=K.gen()
        gp.eval("co=mfcoefs(E[%d],%d);"%(orbit,P-1))
        coeff_rows=[]
        for n,q,e in entries:
            poly=parse(gp.eval("lift(co[%d])"%(n+1)).strip())
            if e>=2:
                poly-=parse(gp.eval("lift(co[%d])"%(q**(e-2)+1)).strip())
            poly%=fpoly
            coeff_rows.append([QQ(poly[k]) for k in range(degree)])
        V=matrix(QQ,coeff_rows)
        traces=[QQ((a**k).trace()) for k in range(2*degree-1)]
        H=matrix(QQ,degree,degree,lambda i,j:traces[i+j])
        G+=V*H*V.transpose()
    photon=vector(QQ,[q**(e-1)+q**e for n,q,e in entries])
    G+=photon.column()*photon.row()
    brandt=BrandtModule(P)
    check("newforms_fill_cusp_%d"%P,degree_sum==brandt.dimension()-1)
    B={q:matrix(QQ,brandt.hecke_matrix(q)) for q in controls}
    for i,q in enumerate(controls):
        for j,r in enumerate(controls):
            check("actual_Brandt_control_%d_%d_%d"%(P,q,r),
                  G[N+i,N+j]==(B[q]*B[r]).trace())
    raw=G.submatrix(0,0,N,N)
    m=np.array([q**(e-1)+q**e for n,q,e in labels],dtype=float)
    b=np.sqrt(m/m.sum())
    projection=np.eye(N)-np.outer(b,b)
    scaled=(12.0/(P-1)*np.array(raw,dtype=float)-np.diag(m))/np.sqrt(np.outer(m,m))
    error=projection@scaled@projection
    eig=np.linalg.eigvalsh((error+error.T)/2)
    width=math.log(2)
    u=np.array([math.log(P/n) for n,q,a in labels])
    w=np.array([(math.log(q)/n)*4*math.cosh(x/2)*phi(x)
                for (n,q,a),x in zip(labels,u)])
    W=float(w.sum())
    aa=np.sqrt(w/W)
    diff=aa-b
    house=np.eye(N) if np.linalg.norm(diff)<1e-12 else np.eye(N)-2*np.outer(diff,diff)/diff.dot(diff)
    bump=np.array([math.exp(-1/(1-(x/width)**2)) if abs(x)<width else 0.0
                   for x in u])
    profile_errors={}
    centered_vectors={}
    coefficient_vectors={}
    for name,h in {"smooth_even_bump":bump,
                   "u_squared_times_bump":u*u*bump}.items():
        centered=h-np.dot(w,h)/W
        z=np.sqrt(W*w)*centered
        c=(house@z)/np.sqrt(m)
        centered_vectors[name]=z
        coefficient_vectors[name]=c
        covariance=float(np.dot(z,z))
        qform=float(12.0/(P-1)*np.dot(c,np.array(raw,dtype=float)@c))
        check("profile_mass_and_photon_%d_%s"%(P,name),
              abs(np.dot(m,c*c)-covariance)<1e-10 and abs(np.dot(m,c))<1e-9)
        profile_errors[name]=(qform-covariance)/covariance
    test_names=("smooth_even_bump","u_squared_times_bump")
    covariance_gram=np.array([[np.dot(centered_vectors[ni],centered_vectors[nj])
                               for nj in test_names] for ni in test_names])
    trace_gram=np.array([[12.0/(P-1)*np.dot(coefficient_vectors[ni],
                                           np.array(raw,dtype=float)@coefficient_vectors[nj])
                          for nj in test_names] for ni in test_names])
    check("two_window_covariance_positive_%d"%P,
          np.linalg.eigvalsh(covariance_gram).min()>1e-16)
    inverse_L=np.linalg.inv(np.linalg.cholesky(covariance_gram))
    relative=inverse_L@(trace_gram-covariance_gram)@inverse_L.T
    two_window_norm=float(np.max(np.abs(np.linalg.eigvalsh((relative+relative.T)/2))))
    rows.append({"P":P,"prime_power_teeth":N,"brandt_height":int(brandt.dimension()),
                 "newform_orbits":orbit_count,"cusp_degree_sum":degree_sum,
                 "cusp_error_operator_norm":float(np.max(np.abs(eig))),
                 "cusp_error_min_eigenvalue":float(np.min(eig)),
                 "cusp_error_max_eigenvalue":float(np.max(eig)),
                 "profile_relative_errors":profile_errors,
                 "two_smooth_window_span_relative_error_norm":two_window_norm})
    print("LEVEL",P,"teeth",N,"height",brandt.dimension(),
          "error norm",round(rows[-1]["cusp_error_operator_norm"],6),
          "bump errors",{k:round(v,5) for k,v in profile_errors.items()},
          "two-window bound",round(two_window_norm,5),flush=True)

result={"rows":rows,"checks":checks,"check_count":len(checks),
        "all_pass":all(v["passed"] for v in checks),
        "source_sha256":hashlib.sha256(source.read_bytes()).hexdigest(),
        "scope":"Two finite ordinary-prime levels beyond the eleven strict-golden census. Exact rational PARI trace Grams validated at low Brandt controls; floating all-profile spectral norms. No cofinal limit theorem."}
output=out_dir/"225_post_rank_v_class_error_probe.json"
output.write_text(json.dumps(result,indent=2,sort_keys=True)+"\n")
print("PASS",len(rows),"levels",len(checks),"checks",output)
