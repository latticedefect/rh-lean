"""E8 norm shells q=1,2,3,5,7 and their icosian/Hecke trace carriers.

The E8 quadratic form is the FKN icosian lattice metric.  Its q-th shell
has squared E8 norm 2q.  Only the subset of icosians with reduced quaternion
norm exactly q supplies the candidate local factor 1-a_q u+q u^2.
The order-five E8 mirror and finite P,Q Hecke coefficients come from receipts
215 and 216.  These are finite shell/orbit tests, not a Brandt packet map.
"""

from sage.all import *
from pathlib import Path
from collections import Counter
import hashlib
import json
import numpy as np
import time


started=time.monotonic()
source=Path(__file__).resolve()
if source.name.endswith(".sage.py"):
    source=source.with_suffix("")
project=source.parents[2]
checks=[]


def check(name,condition):
    passed=bool(condition)
    checks.append({"name":name,"passed":passed})
    if not passed or not name.startswith(("right_unit_orbit_","trace_class_",
                                        "direct_trace_witness_")):
        print(("PASS " if passed else "FAIL ")+name,flush=True)
    assert passed,name


F=QuadraticField(5,"r5",embedding=AA(5).sqrt())
r5=F.gen()
phi=(1+r5)/2
sig=1-phi
H=QuaternionAlgebra(F,-1,-1)
i,j,k=H.gens()
h=F(1)/2
basis=[
    h*(-sig-phi*i-k),
    h*(-sig*i-phi*j+k),
    h*(i-sig*j-phi*k),
    h*(-phi*i+j+phi**2*k),
    h*(phi*i+j-phi**2*k),
    h*(i-phi**2*j+phi*k),
    h*(1-phi**2*i-phi*k),
    h*(-i-sig*j+phi*k),
]

icosian=json.loads((project/"experiments/sage/_out/icosian_cm_chemical_bridge.json").read_text())
carrier=json.loads((project/"04_substrate/sage/_out/215_e8_mirror_on_icosian_hartnoll.json").read_text())
wave=json.loads((project/"04_substrate/sage/_out/216_golden_PQ_shell_sweep.json").read_text())
C=matrix(ZZ,icosian["gram"])
R5=matrix(ZZ,carrier["fivefold_E8_matrix_row_basis"])
check("FKN_gram_and_fivefold_carrier",C.det()==1 and R5**5==identity_matrix(ZZ,8)
      and R5*C*R5.transpose()==C and carrier["all_pass"] and wave["all_pass"])

def flat(v):
    return vector(QQ,[c for z in v.coefficient_tuple() for c in F(z).list()])

M=matrix(QQ,[flat(v) for v in basis])
Mi=M.inverse()

def coords(v):
    return flat(v)*Mi

def from_coords(v):
    return sum((ZZ(v[m])*basis[m] for m in range(8)),H(0))

# Fast exact classification: write each quaternion coordinate in the basis
# 1,sqrt(5) with one common denominator and evaluate its reduced norm.
den=ZZ(1)
for b in basis:
    for z in b.coefficient_tuple():
        for c in F(z).list():
            den=lcm(den,c.denominator())
den=int(den)
A=np.array([[int(den*F(z).list()[0]) for z in b.coefficient_tuple()] for b in basis],dtype=np.int64)
B=np.array([[int(den*F(z).list()[1]) for z in b.coefficient_tuple()] for b in basis],dtype=np.int64)
R5np=np.array(R5.rows(),dtype=np.int64)

def trace_key(a):
    c0,c1=F(a).list()
    x0,x1=den*c0,den*c1
    if x0 not in ZZ or x1 not in ZZ:
        return None
    return (int(x0),int(x1))

def class_cycles(permutation):
    remaining=set(range(len(permutation)))
    counts=Counter()
    while remaining:
        start=min(remaining)
        cur=start
        length=0
        while cur in remaining:
            remaining.remove(cur)
            length+=1
            cur=permutation[cur]
        check("class_permutation_closes_%s" % len(checks),cur==start)
        counts[length]+=1
    return counts

Qform=QuadraticForm(ZZ,C)
shells=Qform.representation_vector_list(8)
selected_q=[1,2,3,5,7]
unit_vectors=[]
results=[]
for q in selected_q:
    print("E8 NORM SHELL q=%s" % q,flush=True)
    V=np.array([list(v) for v in shells[q]],dtype=np.int64)
    check("theta_series_shell_count_q%s" % q,len(V)==240*sigma(q,3))
    X=V@A
    Y=V@B
    norm_r=np.sum(X*X+5*Y*Y,axis=1)
    norm_i=2*np.sum(X*Y,axis=1)
    mask=(norm_i==0)&(norm_r==q*den*den)
    Vrat=V[mask]
    rat_keys={tuple(int(z) for z in row) for row in Vrat}
    check("rational_quaternion_norm_subset_q%s" % q,len(Vrat)>0 and len(rat_keys)==len(Vrat))
    if q==1:
        unit_vectors=[from_coords(v) for v in Vrat]
        check("first_shell_is_120_quaternion_units",len(unit_vectors)==120 and
              all(v.reduced_norm()==1 for v in unit_vectors))
    images=Vrat@R5np
    check("fivefold_preserves_rational_norm_subset_q%s" % q,
          {tuple(int(z) for z in row) for row in images}==rat_keys)
    fixed_mask=np.all(images==Vrat,axis=1)
    fixed_vectors=int(np.sum(fixed_mask))
    check("element_cycles_are_one_or_five_q%s" % q,(len(Vrat)-fixed_vectors)%5==0)
    Xrat,Yrat=X[mask],Y[mask]
    tcount=Counter((int(2*Xrat[ind,0]),int(2*Yrat[ind,0]))
                   for ind in range(len(Vrat)))
    trep={}
    for ind in range(len(Vrat)):
        key=(int(2*Xrat[ind,0]),int(2*Yrat[ind,0]))
        candidate=tuple(int(z) for z in Vrat[ind])
        score=lambda v:(sum(abs(z) for z in v),max(abs(z) for z in v),v)
        if key not in trep or score(candidate)<score(trep[key]):
            trep[key]=candidate
    tfixed=Counter((int(2*Xrat[ind,0]),int(2*Yrat[ind,0]))
                   for ind in range(len(Vrat)) if bool(fixed_mask[ind]))

    # Right-unit equivalence classes for rational reduced norm q.
    remaining=set(rat_keys)
    class_index={}
    classes=[]
    while remaining:
        representative=min(remaining)
        v=from_coords(representative)
        products=[coords(v*u) for u in unit_vectors]
        check("right_unit_coordinates_integral_q%s_index%s" % (q,len(classes)),
              all(z in ZZ for product in products for z in product))
        orbit={tuple(int(z) for z in product) for product in products}
        check("right_unit_orbit_q%s_index%s" % (q,len(classes)),len(orbit)==120 and orbit<=remaining)
        for w in orbit:
            class_index[w]=len(classes)
        classes.append(orbit)
        remaining-=orbit
    check("right_unit_partition_q%s" % q,len(class_index)==len(Vrat) and len(classes)*120==len(Vrat))
    permutation=[]
    for orbit in classes:
        representative=min(orbit)
        image=tuple(int(z) for z in np.array(representative,dtype=np.int64)@R5np)
        target=class_index[image]
        permutation.append(target)
        check("class_action_well_defined_q%s_index%s" % (q,len(permutation)-1),
              all(class_index[tuple(int(z) for z in np.array(v,dtype=np.int64)@R5np)]==target
                  for v in orbit))
    class_profile=class_cycles(permutation)
    check("class_cycle_lengths_divide_five_q%s" % q,
          set(class_profile).issubset({1,5}))

    # Compare the actual P-level affine Hecke wave values with this shell's
    # quaternion trace classes.  P=251 quartic teeth are marked separately.
    compared=[]
    for row in wave["rows"]:
        for newform in row["golden_newform_orbits"]:
            tooth=next(t for t in newform["wave"] if t["q"]==q)
            affine=tooth["affine_shell_over_Q"]
            item={"P":row["P"],"orbit":newform["pari_orbit"],"q":q,
                  "coefficient_polynomial":tooth["minimal_polynomial"]}
            if affine is None:
                item["status"]="coefficient_outside_single_Qsqrt5_shell"
            else:
                cI=QQ(affine["cI"])
                cG=QQ(affine["cGolden"])
                aplus=F(cI)+F(cG)*(phi-1)
                aminus=F(cI)+F(cG)*(-phi)
                pair=[]
                for a in [aplus,aminus]:
                    key=trace_key(a)
                    n=int(tcount.get(key,0))
                    nf=int(tfixed.get(key,0))
                    check("trace_class_cycles_q%s_P%s" % (q,row["P"]),(n-nf)%5==0)
                    witness=None
                    if n>0:
                        witness=trep[key]
                        witness_q=from_coords(witness)
                        check("direct_trace_witness_q%s_P%s" % (q,row["P"]),
                              witness_q.reduced_norm()==q and witness_q.reduced_trace()==a)
                    pair.append({"a":str(a),"vectors":n,"fixed_vectors":nf,
                                 "five_cycles":(n-nf)//5,
                                 "witness_fkn_coordinates":list(witness) if witness else None})
                item["status"]="affine_golden_trace"
                item["two_embeddings"]=pair
            compared.append(item)

    results.append({"q":q,"e8_squared_norm":2*q,"e8_shell_size":len(V),
                    "rational_reduced_norm_vectors":len(Vrat),
                    "rational_norm_fivefold_fixed_vectors":fixed_vectors,
                    "rational_norm_fivefold_five_cycles":(len(Vrat)-fixed_vectors)//5,
                    "right_unit_class_count":len(classes),
                    "right_unit_class_cycle_profile":{str(n):int(m) for n,m in class_profile.items()},
                    "right_unit_class_permutation":permutation,
                    "level_trace_comparison":compared})
    print("q=%d E8=%d rational_norm=%d right_classes=%d class_cycles=%s"
          % (q,len(V),len(Vrat),len(classes),dict(class_profile)),flush=True)

expected_shells={
    1:(240,120,1,{1:1}),
    2:(2160,600,5,{5:1}),
    3:(6720,1200,10,{5:2}),
    5:(30240,3720,31,{1:1,5:6}),
    7:(82560,6000,50,{5:10}),
}
check("five_selected_shell_censuses",
      all((r["e8_shell_size"],r["rational_reduced_norm_vectors"],
           r["right_unit_class_count"],
           {int(n):m for n,m in r["right_unit_class_cycle_profile"].items()})
          == expected_shells[r["q"]] for r in results))
check("all_available_selected_Hecke_traces_occur_on_matching_E8_shell",
      all(item["two_embeddings"][0]["vectors"] == item["two_embeddings"][1]["vectors"] > 0
          for row in results for item in row["level_trace_comparison"]
          if item["status"] == "affine_golden_trace") and
      sum(item["status"] == "coefficient_outside_single_Qsqrt5_shell"
          for row in results for item in row["level_trace_comparison"]) == 3)
check("level167_selected_trace_class_counts",
      [next(item for item in row["level_trace_comparison"] if item["P"] == 167)
       ["two_embeddings"][0]["vectors"] for row in results] == [20,60,60,240,60])

inputs=[
    project/"experiments/sage/_out/icosian_cm_chemical_bridge.json",
    project/"04_substrate/sage/_out/215_e8_mirror_on_icosian_hartnoll.json",
    project/"04_substrate/sage/_out/216_golden_PQ_shell_sweep.json",
    project/"04_substrate/chapter.md",
]
payload={"q_shells":selected_q,"common_denominator":den,"results":results,
         "checks":checks,"check_count":len(checks),"all_pass":all(v["passed"] for v in checks),
         "source_sha256":hashlib.sha256(source.read_bytes()).hexdigest(),
         "input_sha256":{str(p.relative_to(project)):hashlib.sha256(p.read_bytes()).hexdigest() for p in inputs},
         "seconds":time.monotonic()-started,
         "scope":"Exact E8 norm-2q shells at q=1,2,3,5,7, rational quaternion reduced-norm-q subsets, "
                 "fivefold/right-unit actions, and finite Hecke trace comparison at strict golden levels P<1000. "
                 "No physical orbital energy, Heegner height, or all-level packet embedding."}
output=source.parent/"_out"/"217_e8_norm_shell_PQ_bridge.json"
output.write_text(json.dumps(payload,indent=2,default=lambda v:int(v) if isinstance(v,Integer) else str(v))+"\n")
print(json.dumps({"checks":len(checks),"all_pass":payload["all_pass"],
                  "seconds":payload["seconds"],"output":str(output)}))
