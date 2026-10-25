"""Full Brandt q=2,3,5,7 trace Grams at all eleven strict golden levels.

Checks Ward row sums and reciprocal-Eichler reversibility for every actual
matrix, then records the normalized Gram and its universal Plancherel mass
diagonal.  The all-prime mass/class theorem lives in BrandtMassLink.lean;
these finite matrices are a concrete level-aspect illustration only.
"""

from sage.all import BrandtModule, QQ, matrix, vector
from pathlib import Path
import hashlib
import json


source=Path(__file__).resolve()
if source.name.endswith(".sage.py"):
    source=source.with_suffix("")
out_dir=source.parent/"_out"
sweep_path=out_dir/"216_golden_PQ_shell_sweep.json"
sweep=json.loads(sweep_path.read_text())
checks=[]


def check(name, condition):
    passed=bool(condition)
    checks.append({"name":name,"passed":passed})
    if not passed:
        raise AssertionError(name)


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


check("sweep_receipt_pass",sweep["all_pass"])
check("sweep_source_hash_matches",
      digest(source.parent/"216_golden_PQ_shell_sweep.sage")==sweep["source_sha256"])
teeth=(2,3,5,7)
rows=[]

for p in sweep["levels"]:
    module=BrandtModule(p)
    h=module.dimension()
    weights=[QQ(v) for v in module.monodromy_weights()]
    one=vector(QQ,[1]*h)
    T={q:matrix(QQ,module.hecke_matrix(q)) for q in teeth}
    for q in teeth:
        check("Ward_row_sum_%d_%d"%(p,q),T[q]*one==(q+1)*one)
        check("Eichler_balance_%d_%d"%(p,q),
              all(T[q][i,j]/weights[i]==T[q][j,i]/weights[j]
                  for i in range(h) for j in range(h)))
        check("Brandt_entries_nonnegative_%d_%d"%(p,q),
              all(T[q][i,j]>=0 for i in range(h) for j in range(h)))
    raw=matrix(QQ,4,4,lambda i,j:(T[teeth[i]]*T[teeth[j]]).trace())
    normalized=QQ(12)/(p-1)*raw
    mass=matrix(QQ,4,4,lambda i,j:teeth[i]+1 if i==j else 0)
    err=normalized-mass
    check("trace_gram_symmetric_%d"%p,raw==raw.transpose())
    rows.append({"P":int(p),"H":int(h),
                 "trace_product_gram":[[str(raw[i,j]) for j in range(4)] for i in range(4)],
                 "normalized_gram":[[str(normalized[i,j]) for j in range(4)] for i in range(4)],
                 "mass_kernel":[[str(mass[i,j]) for j in range(4)] for i in range(4)],
                 "class_error_after_mass_subtraction":
                     [[str(err[i,j]) for j in range(4)] for i in range(4)],
                 "max_abs_offdiagonal_error":str(max(abs(err[i,j]) for i in range(4)
                                                        for j in range(4) if i!=j)),
                 "max_abs_diagonal_error":str(max(abs(err[i,i]) for i in range(4)))})
    print("LEVEL",p,"full Brandt 4x4 prime Gram checked",flush=True)

check("all_eleven_levels",len(rows)==11)
result={"levels":sweep["levels"],"prime_teeth":list(teeth),"rows":rows,
        "checks":checks,"check_count":len(checks),
        "all_pass":all(v["passed"] for v in checks),
        "source_sha256":digest(source),
        "input_sha256":{sweep_path.name:digest(sweep_path)},
        "scope":"Actual full Brandt T2,T3,T5,T7 matrices at eleven levels. Finite fixed-tooth Gram only; no cofinal limit assertion."}
output=out_dir/"223_fixed_teeth_brandt_mass_gram.json"
output.write_text(json.dumps(result,indent=2,sort_keys=True)+"\n")
print("PASS",len(rows),"levels",len(checks),"checks",output)
