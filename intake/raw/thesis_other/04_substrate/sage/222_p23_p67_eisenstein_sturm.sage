"""Exact Sturm certificates for the P=23 and P=67 mod-11 Eisenstein packets.

For each normalized golden weight-two newform, compare q^0 through the Sage
Sturm bound with E_p=(p E2(pz)-E2(z))/24 modulo the prime ideal
(11, phi-4) in Z[phi].  Sturm's theorem then extends this coefficient
congruence to all q powers, subject to its standard modular-form hypotheses.
"""

from sage.all import (BrandtModule, Gamma0, ModularForms, NumberField,
                      PolynomialRing, QQ, divisors, gp, identity_matrix, matrix)
from pathlib import Path
import hashlib
import json


source = Path(__file__).resolve()
if source.name.endswith(".sage.py"):
    source = source.with_suffix("")
out_dir = source.parent / "_out"
sweep_path = out_dir / "216_golden_PQ_shell_sweep.json"
allprime_path = out_dir / "221_all_primes_to_677_cross_level.json"
sweep = json.loads(sweep_path.read_text())
allprime = json.loads(allprime_path.read_text())
checks = []


def check(name, condition):
    passed = bool(condition)
    checks.append({"name": name, "passed": passed})
    if not passed:
        raise AssertionError(name)


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


check("input_receipts_pass", sweep["all_pass"] and allprime["all_pass"])
check("allprime_source_hash_matches",
      digest(source.parent / "221_all_primes_to_677_cross_level.sage") == allprime["source_sha256"])

R = PolynomialRing(QQ, "y")
y = R.gen()
F = NumberField(y*y-y-1, "phi")
phi = F.gen()
prime_ideal = F.ideal(11, phi-4)
check("mod11_ideal_has_norm11", prime_ideal.norm() == 11)
check("phi_reduces_to_four", (phi-4).valuation(prime_ideal) >= 1)
check("golden_minpoly_mod11", phi*phi-phi-1 == 0)


def parse(expr):
    return R(expr.replace("^", "**"))


def eisenstein_coefficient(p, n):
    if n == 0:
        return QQ(p-1)/24
    return sum(divisors(n)) - (p*sum(divisors(n//p)) if n % p == 0 else 0)


levels = []
for p in (23,67):
    row = next(v for v in sweep["rows"] if v["P"] == p)
    orbit = row["golden_newform_orbits"][0]["pari_orbit"]
    endpoint = next(v for v in row["golden_newform_orbits"][0]["wave"] if v["q"] == p)
    check("Fricke_endpoint_plus_%d" % p, endpoint["coefficient_in_y"] == "1")
    bound = int(Gamma0(p).sturm_bound(2))
    E = ModularForms(Gamma0(p),2).eisenstein_subspace()
    check("one_dimensional_Eisenstein_%d" % p, E.dimension() == 1)
    eisenstein_qexp = (QQ(p-1)/24)*E.q_expansion_basis(bound+1)[0]
    check("Eisenstein_qexp_formula_%d" % p,
          all(eisenstein_qexp[n] == eisenstein_coefficient(p,n)
              for n in range(bound+1)))
    check("Eisenstein_constant_vanishes_mod11_%d" % p,
          F(eisenstein_coefficient(p,0)).valuation(prime_ideal) >= 1)
    gp.eval("mf=mfinit([%d,2],0); EE=mfeigenbasis(mf); co=mfcoefs(EE[%d],%d);"
            % (p,orbit,bound))
    check("PARI_level_weight_%d" % p,
          int(gp.eval("mfparams(EE[%d])[1]" % orbit)) == p and
          int(gp.eval("mfparams(EE[%d])[2]" % orbit)) == 2 and
          int(gp.eval("mfparams(EE[%d])[3]" % orbit)) == 1)
    coefficients = []
    for n in range(bound+1):
        fcoef = F(0) if n == 0 else parse(gp.eval("lift(co[%d])" % (n+1)).strip())(phi)
        ecoef = F(eisenstein_coefficient(p,n))
        check("Sturm_coefficient_mod11_%d_%d" % (p,n),
              fcoef-ecoef == 0 or (fcoef-ecoef).valuation(prime_ideal) >= 1)
        coefficients.append({"n":n,"newform":str(fcoef),
                             "Eisenstein":str(ecoef),
                             "difference_mod_ideal_zero":True})
    check("newform_normalized_%d" % p, coefficients[1]["newform"] == "1")
    brandt = BrandtModule(p)
    T2 = matrix(QQ, brandt.hecke_matrix(2))
    ambient_identity = identity_matrix(QQ, brandt.dimension())
    golden_space = (T2*T2+T2-ambient_identity).right_kernel()
    check("actual_Brandt_golden_dim_%d" % p, golden_space.dimension() == 2)
    basis = matrix(QQ, golden_space.basis()).transpose()
    G = matrix(QQ,[golden_space.coordinate_vector(T2*v)
                   for v in golden_space.basis()]).transpose()
    intrinsic_identity = identity_matrix(QQ,2)
    for n in range(1,bound+1):
        coeff_poly = parse(gp.eval("lift(co[%d])" % (n+1)).strip())
        c0, c1 = QQ(coeff_poly[0]+coeff_poly[1]), QQ(coeff_poly[1])
        action = c0*intrinsic_identity+c1*G
        Tn = matrix(QQ,brandt.hecke_matrix(n))
        check("actual_Brandt_newform_action_%d_%d" % (p,n),
              Tn*basis == basis*action)
    levels.append({"P":p,"pari_orbit":orbit,"weight":2,
                   "Sturm_bound":bound,"Eisenstein_constant":str(eisenstein_coefficient(p,0)),
                   "coefficients_through_bound":coefficients})

# Extra finite check far beyond the Sturm bound, using every available good
# prime q<=677 from the independent all-prime receipt.
for p in (23,67):
    for q in allprime["all_prime_indices"]:
        if q == p:
            continue
        fcoef = parse(allprime["coefficients_in_pari_field_generator"][str(p)][str(q)])(phi)
        check("extended_prime_Eisenstein_%d_%d" % (p,q),
              fcoef-F(1+q) == 0 or
              (fcoef-F(1+q)).valuation(prime_ideal) >= 1)

joint_differences = []
for q in allprime["all_prime_indices"]:
    if q in (23,67):
        continue
    c23 = parse(allprime["coefficients_in_pari_field_generator"]["23"][str(q)])(phi)
    c67 = parse(allprime["coefficients_in_pari_field_generator"]["67"][str(q)])(phi)
    joint_differences.append(c23-c67)
check("joint_good_prime_difference_ideal_is_exactly_mod11_place",
      F.ideal(joint_differences) == prime_ideal)

result = {
    "prime_ideal": "(11, phi-4) in Z[phi], phi^2-phi-1=0",
    "prime_ideal_norm": 11,
    "Eisenstein_form": "(p*E2(p*z)-E2(z))/24",
    "levels":levels,
    "extended_prime_cutoff":677,
    "checks":checks,
    "check_count":len(checks),
    "all_pass":all(v["passed"] for v in checks),
    "source_sha256":digest(source),
    "input_sha256":{sweep_path.name:digest(sweep_path),
                     allprime_path.name:digest(allprime_path)},
    "scope":"Exact finite q-expansion checks through Sturm bounds 4 and 12 plus all good primes through 677. All-coefficient conclusion uses the classical Sturm theorem and modularity of the stated forms; no Lean port.",
}
output=out_dir/"222_p23_p67_eisenstein_sturm.json"
output.write_text(json.dumps(result,indent=2,sort_keys=True)+"\n")
print("PASS mod-11 Eisenstein coefficients through Sturm bounds",
      [(v["P"],v["Sturm_bound"]) for v in levels])
print("all good primes <=677 match 1+q mod (11,phi-4)")
print("checks",len(checks),"receipt",output)
