"""Two exact Eichler-orthogonal reflections on strict golden Brandt levels.

The fixed-generator flow determines the photon projector. The strict T2
golden factor determines a second canonical spectral projector. Compare
their reflections with the actual ramified Hecke involution at every strict
golden level below 1000. This is finite Brandt algebra, not an RH limit.
"""

from sage.all import *
from pathlib import Path
import json

source = Path(__file__).resolve()
if source.name.endswith(".sage.py"):
    source = source.with_suffix("")
out = source.parent / "_out" / "368_photon_golden_involution_split.json"
census = source.parent.parent.parent / "11_qm_brandt_arithmetic" / "sage" / "_out" / "134b_golden_fenceposts_to_1000.json"
levels = [int(p) for p in json.loads(census.read_text())["golden"]]

rows = []
for P in levels:
    module = BrandtModule(P)
    n = module.dimension()
    I = identity_matrix(QQ,n)
    B2 = matrix(QQ,module.hecke_matrix(2))
    W = matrix(QQ,module.hecke_matrix(P))
    D = diagonal_matrix(QQ,vector(QQ,module.monodromy_weights()))
    E = D.inverse()                 # Eichler inner-product matrix
    one = vector(QQ,[1]*n)
    Pph = one.column()*(one.row()*E)/(one*E*one)
    G = (B2*B2+B2-I).right_kernel()
    U = matrix(QQ,G.basis()).transpose()
    Pg = U*(U.transpose()*E*U).inverse()*U.transpose()*E
    Prest = I-Pph-Pg
    Jflow = 2*Pph-I
    Jgold = I-2*Pg
    Wodd = (I-W)/2

    assert Pph*Pph==Pph and Pg*Pg==Pg and Prest*Prest==Prest
    assert Pph*Pg==0 and Pg*Pph==0
    assert Pph+Pg+Prest==I
    assert Jflow*Jflow==I and Jgold*Jgold==I and W*W==I
    assert Jflow*Jgold==Jgold*Jflow
    assert W.transpose()*E==E*W and W*Pph==Pph
    assert Pg*B2==B2*Pg
    for q in [3,5,7,11]:
        Bq = matrix(QQ,module.hecke_matrix(q))
        assert Bq*Pph==Pph*Bq and Bq*Pg==Pg*Bq
    eps = 1 if W*Pg==Pg else -1
    assert W*Pg==eps*Pg
    rows.append({
        "level":int(P),
        "brandt_dimension":int(n),
        "golden_dimension":int(G.dimension()),
        "remaining_cusp_dimension":int(Prest.rank()),
        "endpoint_golden_sign":int(eps),
        "endpoint_odd_dimension":int(Wodd.rank()),
        "endpoint_equals_golden_reflection":bool(W==Jgold),
        "endpoint_equals_flow_reflection":bool(W==Jflow),
        "checked_good_primes":[3,5,7,11],
    })
    print(P,"photon/golden/rest",1,G.dimension(),Prest.rank(),
          "endpoint=golden reflection",W==Jgold,flush=True)

assert [r["level"] for r in rows if r["endpoint_equals_golden_reflection"]] == [107,167,191,251]
assert not any(r["endpoint_equals_flow_reflection"] for r in rows)
payload={
    "levels":rows,
    "two_involutions":{
        "flow_reflection":"Jflow=2*Pph-I, + on photon, - on every cusp mode",
        "golden_reflection":"Jgold=I-2*Pg, - on the golden T2 factor, + on photon and other cusp",
        "commute":True,
        "sector_resolution":"Pph=(I+Jflow)/2; Pg=(I-Jgold)/2; Prest=I-Pph-Pg",
    },
    "all_q_reason":"Pph is the common photon projector and Pg is a spectral projector of T2; all Hecke operators commute with T2 and preserve the Eichler metric.",
    "status":"exact finite Eichler-metric comparison; not nonlinear Ricci, Hopf geometry realization, cofinal transfer, or RH",
}
out.write_text(json.dumps(payload,indent=2,default=str)+"\n")
print("wrote",out)
