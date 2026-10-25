"""
346_signed_kohnen_golden_supplier.sage -- 2026-09-13

Test the finite signed Kohnen supplier at the three measured strict-golden
levels whose Brandt endpoint/root-number sign is negative: 107, 167, 383.

For q = 3, 5, 7, compute the characteristic polynomial of T_q on the
two-dimensional golden Brandt block.  Independently construct PARI's Kohnen
plus space S^+_{3/2}(4P), cut out the rational subspace annihilated by the
matching T_3 polynomial, and compute the exact restricted T(q^2) actions on
that two-dimensional subspace.  Verify that their polynomials match T_5 and
T_7 on the Brandt block and that the Fourier support lies in the plus space.

This is the algorithm used by Chapter 11 receipt 110 at P=167, now tested at
the other measured negative-sign levels.  It constructs a finite signed
half-integral-weight supplier.  It does not compute Neron--Tate heights,
construct a cofinal family, or prove a Polya limit or RH.
"""

from sage.all import *
from pathlib import Path
import json


SOURCE = Path(__file__).resolve()
if SOURCE.name.endswith(".sage.py"):
    SOURCE = SOURCE.with_suffix("")
OUT = SOURCE.parent / "_out"
OUT.mkdir(exist_ok=True)
STEM = "346_signed_kohnen_golden_supplier"
LOG = (OUT / (STEM + ".log")).open("w")
JSONL = (OUT / (STEM + ".jsonl")).open("w")


def say(message=""):
    print(message)
    LOG.write(str(message) + "\n")
    LOG.flush()


def plain(value):
    if isinstance(value, dict):
        return {str(k): plain(v) for k, v in value.items()}
    if isinstance(value, (list, tuple)):
        return [plain(v) for v in value]
    if isinstance(value, bool) or value is None:
        return value
    if isinstance(value, (int, Integer)):
        return int(value)
    return str(value)


def rowj(tag, **fields):
    record = {"tag": tag}
    record.update({key: plain(value) for key, value in fields.items()})
    JSONL.write(json.dumps(record, sort_keys=True) + "\n")
    JSONL.flush()


def restricted_charpoly(module, golden_basis, metric, prime):
    gram = golden_basis * metric * golden_basis.transpose()
    hecke = module.hecke_matrix(prime).change_ring(QQ)
    restricted = (
        gram.inverse() * golden_basis * metric * hecke * golden_basis.transpose()
    )
    return restricted.charpoly()


def gp_matrix_polynomial(coefficients, matrix_name, dimension_name="d"):
    # coefficients are in ascending order; the target polynomials are monic.
    terms = []
    for exponent, coefficient in enumerate(coefficients):
        if coefficient == 0:
            continue
        if exponent == 0:
            atom = "matid(%s)" % dimension_name
        elif exponent == 1:
            atom = matrix_name
        else:
            atom = "%s^%d" % (matrix_name, exponent)
        terms.append("(%s)*%s" % (coefficient, atom))
    return " + ".join(terms) if terms else "matrix(%s,%s)" % (
        dimension_name,
        dimension_name,
    )


LEVELS = [107, 167, 383]
PRIMES = [3, 5, 7]

say("=" * 92)
say("346: SIGNED KOHNEN SUPPLIER ON NEGATIVE-ENDPOINT GOLDEN LEVELS")
say("=" * 92)

# Keep PARI in one process so its modular-form caches are reused across levels.
gp.eval("default(parisize, 2000000000);")

all_pass = True
for level in LEVELS:
    module = BrandtModule(level)
    dimension = module.dimension()
    hecke_two = module.hecke_matrix(2).change_ring(QQ)
    golden_operator = hecke_two * hecke_two + hecke_two - 1
    golden_kernel = golden_operator.right_kernel()
    golden_basis = golden_kernel.basis_matrix()
    weights = [QQ(weight) for weight in module.monodromy_weights()]
    metric = diagonal_matrix(QQ, [1 / weight for weight in weights])

    target = {
        prime: restricted_charpoly(module, golden_basis, metric, prime)
        for prime in PRIMES
    }

    gp.eval("mfh=mfinit([%d,3/2],1);" % (4 * level))
    gp.eval("Kb=mfkohnenbasis(mfh); d=matsize(Kb)[2];")
    gp.eval(
        "G=vector(d,i,mflinear(mfh,Kb[,i]));"
        "KtK=Kb~*Kb;"
        "hmat(m)={my(M=matrix(d,d),w,z);"
        "for(i=1,d,w=mftobasis(mfh,mfhecke(mfh,G[i],m));"
        "z=matsolve(KtK,Kb~*w);"
        "for(r=1,d,M[r,i]=z[r]));M;}"
    )
    # One full T(9) matrix cuts out the target.  For T(25) and T(49), act only
    # on its two basis vectors rather than rebuilding every full-space column.
    gp.eval("M3=hmat(9);")

    p3 = gp_matrix_polynomial(target[3].list(), "M3")
    gp.eval("V=matker(%s); k=matsize(V)[2];" % p3)
    plus_dimension = int(gp.eval("d"))
    supplier_dimension = int(gp.eval("matsize(V)[2]"))

    polynomial_checks = {}
    for prime in PRIMES:
        if prime == 3:
            gp.eval("TV=M3*V;")
        else:
            gp.eval(
                "TV=matrix(d,k);"
                "for(j=1,k,w=mftobasis(mfh,mfhecke(mfh,"
                "mflinear(mfh,Kb*V[,j]),%d));"
                "z=matsolve(KtK,Kb~*w);"
                "for(r=1,d,TV[r,j]=z[r]));"
                % (prime * prime)
            )
        gp.eval("A=matinverseimage(V,TV);")
        expression = gp_matrix_polynomial(
            target[prime].list(), "A", "matsize(V)[2]"
        )
        polynomial_checks[prime] = bool(
            int(
                gp.eval(
                    "(V*A==TV)&&((%s)==matrix(matsize(V)[2],matsize(V)[2]))"
                    % expression
                )
            )
        )

    gp.eval("coef=Kb*V[,1]; g=mflinear(mfh,coef);")
    gp.eval("C=mfcoefs(g,%d); nz=List();" % (2 * level))
    gp.eval(
        "for(n=1,%d,if(C[n+1]!=0,listput(nz,n))); nz=Vec(nz);"
        % (2 * level)
    )
    first_nonzero_raw = gp.eval("vector(min(12,#nz),i,nz[i])")
    plus_support = bool(
        int(gp.eval("prod(i=1,#nz,(nz[i]%4==0)||(nz[i]%4==3))"))
    )

    local_pass = (
        golden_kernel.dimension() == 2
        and supplier_dimension == 2
        and all(polynomial_checks.values())
        and plus_support
        and first_nonzero_raw != "[]"
    )
    all_pass = all_pass and local_pass

    say(
        "level %3d  Brandt H=%2d  Kohnen dim=%2d  golden supplier dim=%d  "
        "T9/T25/T49=%s  plus=%s  first n=%s  PASS=%s"
        % (
            level,
            dimension,
            plus_dimension,
            supplier_dimension,
            [polynomial_checks[p] for p in PRIMES],
            plus_support,
            first_nonzero_raw,
            local_pass,
        )
    )
    say("  target polynomials: %s" % {p: str(target[p]) for p in PRIMES})

    rowj(
        "level",
        level=level,
        brandt_dimension=dimension,
        kohnen_dimension=plus_dimension,
        golden_supplier_dimension=supplier_dimension,
        target_polynomials={p: str(target[p]) for p in PRIMES},
        polynomial_checks=polynomial_checks,
        plus_support=plus_support,
        first_nonzero_indices=first_nonzero_raw,
        passed=local_pass,
    )

say("")
say("BOUNDARY")
say("  signed Kohnen golden supplier at P=107,167,383: %s" % all_pass)
say("  finite exact Hecke matching only; height normalization and cofinal limit remain open")
rowj(
    "boundary",
    levels=LEVELS,
    all_levels_pass=all_pass,
    finite_signed_kohnen_supplier=True,
    identifies_neron_tate_height=False,
    proves_cofinal_polya_limit=False,
    proves_RH=False,
)

JSONL.close()
LOG.close()

if not all_pass:
    raise RuntimeError("one or more signed Kohnen supplier checks failed")
