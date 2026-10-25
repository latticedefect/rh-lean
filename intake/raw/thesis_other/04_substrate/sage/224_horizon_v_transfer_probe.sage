"""Finite lower-horizon to Brandt V-mass transfer diagnostic.

The map is fixed by horizon masses and V Plancherel norms, independent of
the tested profile.  A Householder reflection sends the horizon constant
direction to the V-photon direction, making the mass Gram exactly equal to
the lower-horizon covariance and cancelling the photon.  The remaining
class trace error is measured, not assumed small.  This is a finite
diagnostic, not a cofinal limit or RH argument.

All cusp trace products are reconstructed exactly from every PARI newform
orbit.  The fixed T2,T3,T5,T7 sub-Gram is independently checked against the
actual Brandt matrices saved by receipt 223 at every level.
"""

from sage.all import (QQ, NumberField, PolynomialRing, RealField, gp,
                      identity_matrix, matrix, vector)
from pathlib import Path
import hashlib
import json
import math
import time
import numpy as np


start=time.monotonic()
source=Path(__file__).resolve()
if source.name.endswith(".sage.py"):
    source=source.with_suffix("")
out_dir=source.parent/"_out"
sweep_path=out_dir/"216_golden_PQ_shell_sweep.json"
gram_path=out_dir/"223_fixed_teeth_brandt_mass_gram.json"
sweep=json.loads(sweep_path.read_text())
gram_receipt=json.loads(gram_path.read_text())
checks=[]


def check(name,condition):
    passed=bool(condition)
    checks.append({"name":name,"passed":passed})
    if not passed:
        raise AssertionError(name)


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


check("source_receipts_pass",sweep["all_pass"] and gram_receipt["all_pass"])
check("sweep_source_hash_matches",
      digest(source.parent/"216_golden_PQ_shell_sweep.sage")==sweep["source_sha256"])
check("gram_source_hash_matches",
      digest(source.parent/"223_fixed_teeth_brandt_mass_gram.sage")==gram_receipt["source_sha256"])

Ry=PolynomialRing(QQ,"y")
y=Ry.gen()


def parse(expr):
    return Ry(expr.replace("^","**"))


def phi(u):
    z=math.exp(2*u)
    return sum((2*math.pi**2*k**4*math.exp(4.5*u)-
                3*math.pi*k*k*math.exp(2.5*u))*math.exp(-math.pi*k*k*z)
               for k in range(1,17))


def prime_power_label(n):
    from sage.all import factor
    fac=list(factor(n))
    if len(fac)!=1:
        return None
    q,a=fac[0]
    return int(q),int(a)


def v_polynomial(gp_co,n,q,a):
    v=parse(gp.eval("lift(%s[%d])"%(gp_co,n+1)).strip())
    if a>=2:
        v-=parse(gp.eval("lift(%s[%d])"%(gp_co,q**(a-2)+1)).strip())
    return v


def trace_gram(P,labels,controls):
    indices=[n for n,q,a in labels]
    all_entries=labels+[(q,q,1) for q in controls]
    N=len(all_entries)
    G=matrix(QQ,N,N,0)
    gp.eval("mf=mfinit([%d,2],0); E=mfeigenbasis(mf);"%P)
    orbit_count=int(gp.eval("#E"))
    degree_sum=0
    max_index=max(n for n,q,a in all_entries)
    for orbit in range(1,orbit_count+1):
        fpoly=parse(gp.eval("mfparams(E[%d])[4]"%orbit))
        degree=int(fpoly.degree())
        degree_sum+=degree
        field=NumberField(fpoly,"a")
        a=field.gen()
        gp.eval("co=mfcoefs(E[%d],%d);"%(orbit,max_index))
        rows=[]
        for n,q,e in all_entries:
            v=v_polynomial("co",n,q,e) % fpoly
            rows.append([QQ(v[j]) for j in range(degree)])
        V=matrix(QQ,rows)
        traces=[QQ((a**k).trace()) for k in range(2*degree-1)]
        H=matrix(QQ,degree,degree,lambda i,j:traces[i+j])
        G+=V*H*V.transpose()
    H_expected=next(r["H"] for r in gram_receipt["rows"] if r["P"]==P)
    check("cuspidal_newforms_fill_Brandt_%d"%P,degree_sum==H_expected-1)
    m=vector(QQ,[q**(a-1)+q**a for n,q,a in all_entries])
    G+=m.column()*m.row()
    reference=next(r for r in gram_receipt["rows"] if r["P"]==P)
    got=G.submatrix(len(labels),len(labels),len(controls),len(controls))
    expected=matrix(QQ,reference["trace_product_gram"])
    check("all_orbits_match_actual_Brandt_control_%d"%P,got==expected)
    return G.submatrix(0,0,len(labels),len(labels)),degree_sum


R=math.log(2)
controls=(2,3,5,7)
levels=sweep["levels"]
rows=[]

for P in levels:
    labels=[]
    lower=math.floor(P*math.exp(-R))+1
    for n in range(max(2,lower),P):
        qa=prime_power_label(n)
        if qa is not None:
            labels.append((n,qa[0],qa[1]))
    G,degree_sum=trace_gram(P,labels,controls)
    N=len(labels)
    check("at_least_two_horizon_teeth_%d"%P,N>=2)
    check("shell_profile_rank_exceeds_cuspidal_rank_%d"%P,
          N-1>degree_sum)
    u=np.array([math.log(P/n) for n,q,a in labels])
    w=np.array([(math.log(q)/n)*4*math.cosh(x/2)*phi(x)
                for (n,q,a),x in zip(labels,u)])
    check("positive_horizon_masses_%d"%P,np.all(w>0))
    m=np.array([q**(a-1)+q**a for n,q,a in labels],dtype=float)
    W=float(w.sum())
    a=np.sqrt(w/W)
    b=np.sqrt(m/m.sum())
    t=a-b
    house=np.eye(N) if np.linalg.norm(t)<1e-12 else np.eye(N)-2*np.outer(t,t)/t.dot(t)
    check("Householder_maps_constant_to_photon_%d"%P,
          np.linalg.norm(house@a-b)<1e-11)
    gf=np.array(G,dtype=float)
    normalized_gram=(12.0/(P-1))*gf
    mass_gram=np.diag(m)
    scaled_error=(normalized_gram-mass_gram)/np.sqrt(np.outer(m,m))
    cusp_projector=np.eye(N)-np.outer(b,b)
    restricted_error=cusp_projector@scaled_error@cusp_projector
    eigenvalues=np.linalg.eigvalsh((restricted_error+restricted_error.T)/2)
    worst_error=float(np.max(np.abs(eigenvalues)))
    neg_one_count=int(np.sum(np.abs(eigenvalues+1)<1e-7))
    check("rank_forces_minus_one_class_error_%d"%P,
          neg_one_count>=N-1-degree_sum)
    bump=np.array([math.exp(-1/(1-(x/R)**2)) if abs(x)<R else 0.0 for x in u])
    profiles={"u_squared":u*u,
              "smooth_even_bump":bump,
              "u_squared_times_bump":u*u*bump}
    profile_rows={}
    centered_vectors={}
    coefficient_vectors={}
    for name,h in profiles.items():
        center=float(np.dot(w,h)/W)
        z=np.sqrt(W*w)*(h-center)
        coeff=(house@z)/np.sqrt(m)
        centered_vectors[name]=z
        coefficient_vectors[name]=coeff
        target=float(np.dot(z,z))
        mass=float(np.dot(m,coeff*coeff))
        photon=float(np.dot(m,coeff))
        check("mass_equals_horizon_covariance_%d_%s"%(P,name),
              abs(target-mass)<1e-11)
        check("assembled_V_photon_zero_%d_%s"%(P,name),abs(photon)<1e-10)
        trace_value=float(QQ(12)/(P-1)*np.dot(coeff,gf@coeff))
        profile_rows[name]={"horizon_covariance":target,
                            "V_mass_quadratic":mass,
                            "normalized_full_Brandt_trace_square":trace_value,
                            "normalized_class_remainder":trace_value-target,
                            "class_remainder_over_covariance":
                                (trace_value-target)/target if target>0 else None,
                            "photon_moment_abs":abs(photon)}
        check("profile_error_bounded_by_full_cusp_operator_%d_%s"%(P,name),
              abs(profile_rows[name]["class_remainder_over_covariance"])
              <=worst_error+1e-9)
    test_names=("smooth_even_bump","u_squared_times_bump")
    C=np.array([[float(np.dot(centered_vectors[ni],centered_vectors[nj]))
                 for nj in test_names] for ni in test_names])
    Q=np.array([[float(QQ(12)/(P-1)*np.dot(coefficient_vectors[ni],
                         gf@coefficient_vectors[nj]))
                 for nj in test_names] for ni in test_names])
    check("two_smooth_window_covariance_positive_%d"%P,
          np.linalg.eigvalsh(C).min()>1e-16)
    L=np.linalg.cholesky(C)
    inverse_L=np.linalg.inv(L)
    relative_error=inverse_L@(Q-C)@inverse_L.T
    two_window_norm=float(np.max(np.abs(np.linalg.eigvalsh(
        (relative_error+relative_error.T)/2))))
    rows.append({"P":P,"horizon_prime_power_teeth":N,
                 "cuspidal_dimension":degree_sum,
                 "horizon_mass":W,"profiles":profile_rows,
                 "cusp_rank_deficit":N-1-degree_sum,
                 "observed_minus_one_error_eigenvalues":neg_one_count,
                 "full_cusp_class_error_operator_norm":worst_error,
                 "full_cusp_class_error_min_eigenvalue":float(np.min(eigenvalues)),
                 "full_cusp_class_error_max_eigenvalue":float(np.max(eigenvalues)),
                 "two_smooth_window_span_relative_error_norm":two_window_norm})
    print("LEVEL",P,"teeth",N,"relative class remainders",
          {name:round(row["class_remainder_over_covariance"],5)
           for name,row in profile_rows.items()},"all-profile bound",
          round(worst_error,5),"two-window bound",round(two_window_norm,5),flush=True)

result={"levels":levels,"horizon_half_width":R,
        "horizon_density":"4 cosh(u/2) Phi(u), Phi truncated after n=16 (numerical diagnostic)",
        "test_profiles":["u_squared diagnostic (not compact)",
                         "smooth_even_bump supported in (-R,R)",
                         "u_squared_times_bump supported in (-R,R)"],
        "rows":rows,"checks":checks,"check_count":len(checks),
        "all_pass":all(v["passed"] for v in checks),
        "source_sha256":digest(source),
        "input_sha256":{sweep_path.name:digest(sweep_path),gram_path.name:digest(gram_path)},
        "seconds":time.monotonic()-start,
        "scope":"Rational PARI newform trace Gram with actual Brandt fixed-tooth controls; floating horizon diagnostics. Mass/centering identities are exact algebraically, but class-error limit and full carrier identification are unproved. No RH conclusion."}
output=out_dir/"224_horizon_v_transfer_probe.json"
output.write_text(json.dumps(result,indent=2,sort_keys=True)+"\n")
print("PASS",len(rows),"levels",len(checks),"checks",output)
