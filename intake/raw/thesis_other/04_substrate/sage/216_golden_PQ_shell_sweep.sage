"""Finite P-level/Q-prime sweep of the intrinsic golden shell, 2026-09-19.

P runs over the eleven strict x^2+x-1 closure levels below 1000 listed in
Chapter 4.  For each P, q runs over every prime 2 <= q <= P, plus q=1 as
an identity control.  PARI newform coefficients give each actual golden
wave; selected Brandt matrices independently check the shell restrictions.
No all-level metric packet or E8-to-Brandt intertwiner is constructed.
"""

from sage.all import *
from pathlib import Path
import hashlib
import json
import time


source = Path(__file__).resolve()
if source.name.endswith(".sage.py"):
    source = source.with_suffix("")
project = source.parents[2]
started = time.monotonic()
checks = []


def check(name, condition):
    passed = bool(condition)
    checks.append({"name": name, "passed": passed})
    if not passed or not name.startswith(("coefficient_minpoly", "deligne_bound",
                                        "selected_hecke_preserves", "minpoly_degree_divides",
                                        "e8_affine_shell_commutes")):
        print(("PASS " if passed else "FAIL ") + name, flush=True)
    assert passed, name


Rx = PolynomialRing(QQ, "x")
x = Rx.gen()
Ry = PolynomialRing(QQ, "y")
y = Ry.gen()
golden = x*x + x - 1
K = QuadraticField(5, "r5", embedding=AA(5).sqrt())
phi = (1 + K.gen()) / 2
aplus, aminus = phi - 1, -phi
levels = [23, 67, 107, 167, 191, 199, 251, 383, 461, 499, 677]
control_q = [1, 2, 3, 5, 7]


def parse_poly(expr, ring):
    var = str(ring.gen())
    return ring(sage_eval(expr.replace("^", "**"), locals={var: ring.gen()}))


def restricted_matrix(operator, space):
    b = space.basis()
    check("selected_hecke_preserves_golden_space_%s" % len(checks),
          all(operator*v in space for v in b))
    return matrix(QQ, [space.coordinate_vector(operator*v) for v in b]).transpose()


def prime_orbit_counts(B, cap=6):
    traces = [0] + [ZZ((B**d).trace()) for d in range(1,cap+1)]
    counts = [0]
    for d in range(1,cap+1):
        counts.append(QQ(sum(moebius(d//e)*traces[e] for e in divisors(d)))/d)
    check("directed_orbit_counts_integral_nonnegative_%s" % len(checks),
          all(c in ZZ and c >= 0 for c in counts[1:]))
    return [int(c) for c in counts[1:]]


rows = []
for P in levels:
    print("LEVEL P=%d" % P, flush=True)
    Bm = BrandtModule(P)
    B2 = matrix(QQ, Bm.hecke_matrix(2))
    H = B2.nrows()
    I = identity_matrix(QQ,H)
    cp2 = Rx(B2.charpoly())
    multiplicity = 0
    quotient = cp2
    while quotient % golden == 0:
        quotient //= golden
        multiplicity += 1
    check("strict_golden_factor_P%s" % P, multiplicity >= 1)
    if P == 23:
        check("P23_is_exact_photon_plus_one_golden_pair",
              cp2 == (x-3)*golden)
    if P == 67:
        check("P67_has_actual_eigenvalue_two_complement",
              cp2 == (x-3)*(x-2)*golden*(x*x+3*x+1) and
              (B2-2*I).right_kernel().dimension() == 1)
    golden_space = ((golden(B2))**multiplicity).right_kernel()
    check("golden_dimension_with_multiplicity_P%s" % P,
          golden_space.dimension() == 2*multiplicity)

    # PARI supplies exact eigenform coefficients at every prime tooth.
    gp.eval("mf=mfinit([%d,2],0); E=mfeigenbasis(mf);" % P)
    n_orbits = int(gp.eval("#E"))
    qs = [int(q) for q in prime_range(2,P+1)]
    teeth = [n for n in range(2,P+1) if Integer(n).is_prime_power()]
    newform_orbits = []
    for orbit in range(1,n_orbits+1):
        minpoly_a2 = parse_poly(gp.eval("minpoly(mfcoefs(E[%d],2)[3],x)" % orbit),Rx)
        if minpoly_a2 != golden:
            continue
        field_polynomial = parse_poly(gp.eval("mfparams(E[%d])[4]" % orbit),Ry)
        degree = field_polynomial.degree()
        coefficient_field = NumberField(field_polynomial,"z")
        embeddings = field_polynomial.roots(AA,multiplicities=False)
        check("field_degree_and_real_embeddings_P%s_orbit%s" % (P,orbit),
              len(embeddings) == degree)
        gp.eval("co=mfcoefs(E[%d],%d);" % (orbit,P))
        wave = []
        for q in [1] + teeth:
            expression = gp.eval("lift(co[%d])" % (q+1)).strip()
            coefficient = parse_poly(expression,Ry)
            minpoly = parse_poly(gp.eval("minpoly(co[%d],x)" % (q+1)),Rx)
            values = [coefficient(v) for v in embeddings]
            check("coefficient_minpoly_P%s_i%s_q%s" % (P,orbit,q),
                  all(minpoly(v) == 0 for v in values))
            phase = None
            if q in qs and q < P:
                check("deligne_bound_P%s_i%s_q%s" % (P,orbit,q),
                      all(v*v <= 4*q for v in values))
                phase = [str((RealField(80)(v)/(2*RealField(80)(q).sqrt())).arccos())
                         for v in values]
            wave.append({"q":q,"kind":"identity" if q == 1 else
                         ("prime" if q in qs else "prime_power"),
                         "coefficient_in_y":str(coefficient),
                         "minimal_polynomial":str(minpoly),
                         "real_values":[str(RealField(50)(v)) for v in values],
                         "phase_radians":phase,
                         "coefficient_degree":int(minpoly.degree())})
        by_index = {v["q"]:parse_poly(v["coefficient_in_y"],Ry) for v in wave}
        for n in teeth:
            if n in qs:
                continue
            base = min(q for q in qs if n % q == 0)
            exponent = 0
            power = n
            while power % base == 0:
                power //= base
                exponent += 1
            check("prime_power_factorization_P%s_i%s_n%s" % (P,orbit,n),
                  power == 1 and exponent >= 2)
            previous = by_index[base**(exponent-1)]
            prior = by_index[base**(exponent-2)] if exponent > 2 else Ry(1)
            check("hecke_prime_power_recurrence_P%s_i%s_n%s" % (P,orbit,n),
                  (by_index[n] - by_index[base]*previous + base*prior) % field_polynomial == 0)
        a2_poly = parse_poly(next(v for v in wave if v["q"] == 2)["coefficient_in_y"],Ry)
        affine_basis = matrix(QQ,degree,2,
                              lambda r,c: (Ry(1) if c == 0 else a2_poly)[r])
        check("affine_shell_basis_rank_P%s_i%s" % (P,orbit),affine_basis.rank() == 2)
        for tooth in wave:
            coeff_poly = parse_poly(tooth["coefficient_in_y"],Ry)
            rhs = vector(QQ,[coeff_poly[r] for r in range(degree)])
            if rhs in affine_basis.column_space():
                cI,cG = affine_basis.solve_right(rhs)
                tooth["affine_shell_over_Q"]={"cI":str(cI),"cGolden":str(cG)}
            else:
                tooth["affine_shell_over_Q"]=None
        check("shell_identity_generator_endpoint_P%s_i%s" % (P,orbit),
              next(v for v in wave if v["q"] == 1)["affine_shell_over_Q"] ==
                  {"cI":"1","cGolden":"0"} and
              next(v for v in wave if v["q"] == 2)["affine_shell_over_Q"] ==
                  {"cI":"0","cGolden":"1"} and
              next(v for v in wave if v["q"] == P)["affine_shell_over_Q"] is not None and
              next(v for v in wave if v["q"] == P)["affine_shell_over_Q"]["cGolden"] == "0")
        if degree == 2:
            check("every_prime_tooth_is_affine_golden_shell_P%s_i%s" % (P,orbit),
                  all(v["affine_shell_over_Q"] is not None for v in wave))
        newform_orbits.append({"pari_orbit":orbit,"field_polynomial":str(field_polynomial),
                               "field_degree":degree,
                               "field_discriminant":str(coefficient_field.discriminant()),
                               "field_signature":list(map(int,coefficient_field.signature())),
                               "n_affine_shell_teeth":sum(v["affine_shell_over_Q"] is not None for v in wave),
                               "wave":wave})

    check("newform_orbits_fill_golden_multiplicity_P%s" % P,
          sum(v["field_degree"] for v in newform_orbits) == 2*multiplicity)
    q2_values = [parse_poly(v["wave"][1]["coefficient_in_y"],Ry)(e)
                 for v in newform_orbits
                 for e in parse_poly(v["field_polynomial"],Ry).roots(AA,multiplicities=False)]
    check("q2_golden_roots_with_multiplicity_P%s" % P,
          q2_values.count(AA(aplus)) == multiplicity and
          q2_values.count(AA(aminus)) == multiplicity)
    if P == 251:
        exceptional = newform_orbits[0]
        q3 = next(v for v in exceptional["wave"] if v["q"] == 3)
        check("P251_quartic_shell_obstruction",
              multiplicity == 2 and exceptional["field_degree"] == 4 and
              exceptional["field_signature"] == [4,0] and
              exceptional["field_discriminant"] == "725" and
              q3["coefficient_degree"] == 4 and
              q3["affine_shell_over_Q"] is None and
              sum(next(v for v in exceptional["wave"] if v["q"] == q)["affine_shell_over_Q"] is not None
                  for q in qs) == 2)
    else:
        check("single_quadratic_shell_at_every_prime_P%s" % P,
              multiplicity == 1 and len(newform_orbits) == 1 and
              newform_orbits[0]["field_degree"] == 2 and
              newform_orbits[0]["field_signature"] == [2,0])

    selected = {}
    M2_shell = restricted_matrix(B2,golden_space)
    for q in sorted(set(control_q + [P])):
        Tq = matrix(QQ,Bm.hecke_matrix(q))
        Mq = restricted_matrix(Tq,golden_space)
        actual = Rx(Mq.charpoly())
        expected = Rx(1)
        for orbit in newform_orbits:
            tooth = next(v for v in orbit["wave"] if v["q"] == q)
            mp = parse_poly(tooth["minimal_polynomial"],Rx)
            check("minpoly_degree_divides_field_P%s_i%s_q%s" %
                  (P,orbit["pari_orbit"],q),orbit["field_degree"] % mp.degree() == 0)
            expected *= mp**(orbit["field_degree"]//mp.degree())
        check("selected_Brandt_shell_matches_PARi_P%s_q%s" % (P,q),actual == expected)
        affine_rows = [next(v for v in orbit["wave"] if v["q"] == q)["affine_shell_over_Q"]
                       for orbit in newform_orbits]
        if affine_rows and all(v is not None and v == affine_rows[0] for v in affine_rows):
            cI = QQ(affine_rows[0]["cI"])
            cG = QQ(affine_rows[0]["cGolden"])
            check("selected_Brandt_affine_shell_operator_P%s_q%s" % (P,q),
                  Mq == cI*identity_matrix(QQ,2*multiplicity) + cG*M2_shell)
        selected[str(q)]={"full_trace":int(Tq.trace()),
                          "golden_shell_charpoly":str(actual),
                          "golden_shell_trace":str(Mq.trace())}

    if P in [23,67]:
        orbit = newform_orbits[0]
        for n in [1] + teeth:
            Tn = matrix(QQ,Bm.hecke_matrix(n))
            Mn = restricted_matrix(Tn,golden_space)
            affine = next(v for v in orbit["wave"] if v["q"] == n)["affine_shell_over_Q"]
            check("complete_small_level_Brandt_shell_P%s_n%s" % (P,n),
                  affine is not None and
                  Mn == QQ(affine["cI"])*identity_matrix(QQ,2) +
                        QQ(affine["cGolden"])*M2_shell)

    W = matrix(QQ,Bm.hecke_matrix(P))
    check("terminal_operator_is_involution_P%s" % P,W*W == I and W*B2 == B2*W)
    plus = golden_space.intersection((W-I).right_kernel()).dimension()
    minus = golden_space.intersection((W+I).right_kernel()).dimension()
    check("terminal_golden_parity_complete_P%s" % P,plus+minus == 2*multiplicity)
    check("q1_is_identity_P%s" % P, matrix(QQ,Bm.hecke_matrix(1)) == I)
    row={"P":P,"H":H,"golden_multiplicity":multiplicity,
         "golden_dimension":2*multiplicity,"prime_q_count":len(qs),
         "prime_power_tooth_count":len(teeth),
         "q_range":[2,P],"all_prime_q":qs,"all_prime_power_teeth":teeth,
         "golden_newform_orbits":newform_orbits,
         "selected_Brandt":selected,
         "terminal_golden_parity":{"plus":plus,"minus":minus},
         "directed_B2_prime_orbit_counts_d1_to_d6":prime_orbit_counts(B2),
         "p_inert_in_Qsqrt5":bool(kronecker(5,P)==-1),
         "Heegner_D_split_symbols":{str(D):int(kronecker(D,P)) for D in [-20,-15,-43]}}
    rows.append(row)
    print("P=%d H=%d golden=%d field_degrees=%s q_count=%d endpoint=(%d,%d)"
          % (P,H,multiplicity,[v["field_degree"] for v in newform_orbits],len(qs),plus,minus),flush=True)

carrier = json.loads((project/"04_substrate/sage/_out/215_e8_mirror_on_icosian_hartnoll.json").read_text())
R5 = matrix(QQ,carrier["fivefold_E8_matrix_row_basis"])
Sgold = matrix(QQ,carrier["golden_scalar_E8_matrix_row_basis"])
check("icosian_carrier_fivefold_commutes_golden_generator",
      carrier["all_pass"] and R5**5 == identity_matrix(QQ,8) and
      Sgold*Sgold+Sgold == identity_matrix(QQ,8) and R5*Sgold == Sgold*R5)
affine_teeth = 0
nonaffine_teeth = []
for row in rows:
    for orbit in row["golden_newform_orbits"]:
        for tooth in orbit["wave"]:
            affine = tooth["affine_shell_over_Q"]
            if affine is None:
                nonaffine_teeth.append({"P":row["P"],"orbit":orbit["pari_orbit"],"q":tooth["q"]})
                continue
            affine_teeth += 1
            action = QQ(affine["cI"])*identity_matrix(QQ,8) + QQ(affine["cGolden"])*Sgold
            check("e8_affine_shell_commutes_P%s_i%s_q%s" %
                  (row["P"],orbit["pari_orbit"],tooth["q"]),R5*action == action*R5)
check("all_finite_shell_teeth_accounted_for",
      sum(row["prime_q_count"] for row in rows) == 621 and
      sum(row["prime_power_tooth_count"] for row in rows) == 779 and
      affine_teeth + len(nonaffine_teeth) ==
          sum(1+row["prime_power_tooth_count"] for row in rows) and
      affine_teeth == 729 and len(nonaffine_teeth) == 61 and
      all(item["P"] == 251 for item in nonaffine_teeth))
check("P251_affine_tooth_set_is_two_power_chain_plus_endpoint",
      [v["q"] for v in next(row for row in rows if row["P"] == 251)
       ["golden_newform_orbits"][0]["wave"] if v["affine_shell_over_Q"] is not None]
      == [1,2,4,8,16,32,64,128,251])

inputs=[
    project/"04_substrate/chapter.md",
    project/"16_riemann_hypothesis/sage/_out/129_golden_prime_census.json",
    project/"16_riemann_hypothesis/lean_rh_final/RHClose/InvoluteQToP.lean",
    project/"16_riemann_hypothesis/lean_rh_final/RHClose/GoldenWaveShellBridge.lean",
    project/"16_riemann_hypothesis/sage/336_wave_function_across_golden_rungs.sage",
    project/"04_substrate/sage/215_e8_mirror_on_icosian_hartnoll.sage",
    project/"04_substrate/sage/_out/215_e8_mirror_on_icosian_hartnoll.json",
]
payload={"levels":levels,"rows":rows,"checks":checks,"check_count":len(checks),
         "affine_icosian_shell_teeth":affine_teeth,
         "nonaffine_teeth":nonaffine_teeth,
         "all_pass":all(v["passed"] for v in checks),
         "source_sha256":hashlib.sha256(source.read_bytes()).hexdigest(),
         "input_sha256":{str(v.relative_to(project)):hashlib.sha256(v.read_bytes()).hexdigest() for v in inputs},
         "seconds":time.monotonic()-started,
         "scope":"Finite strict golden-factor levels P<1000, every prime q<=P, q=1 identity control. "
                 "Exact modular-form wave and selected Brandt shell checks. "
                 "No all-level E8 packet embedding, physical chemical-potential dynamics, or RH proof."}
output=source.parent/"_out"/"216_golden_PQ_shell_sweep.json"
output.write_text(json.dumps(payload,indent=2,
                             default=lambda v: int(v) if isinstance(v,Integer) else str(v))+"\n")
print(json.dumps({"checks":len(checks),"all_pass":payload["all_pass"],
                  "levels":len(levels),"seconds":payload["seconds"],"output":str(output)}))
