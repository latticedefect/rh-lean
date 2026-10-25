"""Positive-endpoint Gross/Waldspurger ratio test at golden levels 23 and 67.

The Brandt side is rebuilt from varying left-order ternary theta coefficients;
the twisted central L-values come independently from PARI modular forms.
This tests finite spectral ratios, not a cross-level normalization or RH.

Run with ``sage -python gross_positive_branch_ratio_2026_09_20.py``.
"""

from sage.all import (
    BrandtModule,
    QuadraticField,
    QQ,
    RealField,
    diagonal_matrix,
    gp,
    identity_matrix,
    vector,
)


LEVELS = {
    23: {"pari_orbit": 1, "base": 3, "discriminants": [3, 4, 8, 24]},
    67: {"pari_orbit": 2, "base": 4, "discriminants": [4, 15, 19, 23, 24, 35]},
}

RR = RealField(100)
K = QuadraticField(5, "s")
s = K.gen()
golden_minus = (-1 - s) / 2
golden_plus = (-1 + s) / 2

gp.eval("default(realprecision, 35); default(parisize, 1000000000);")
maximum_relative_error = RR(0)

for level, test in LEVELS.items():
    module = BrandtModule(level)
    ideals = module.right_ideals()
    dimension = len(ideals)
    hecke_two = module.hecke_matrix(2).change_ring(QQ)
    rational_identity = identity_matrix(QQ, dimension)
    golden_kernel = (
        hecke_two * hecke_two + hecke_two - rational_identity
    ).right_kernel()
    assert golden_kernel.dimension() == 2

    weights = [QQ(weight) for weight in module.monodromy_weights()]
    rational_metric = diagonal_matrix(QQ, [1 / weight for weight in weights])
    basis = golden_kernel.basis_matrix()
    gram = basis * rational_metric * basis.transpose()
    projector = basis.transpose() * gram.inverse() * basis * rational_metric
    assert projector * projector == projector
    assert projector.transpose() * rational_metric == rational_metric * projector

    B = hecke_two.change_ring(K)
    metric = rational_metric.change_ring(K)
    identity = identity_matrix(K, dimension)
    spectral_minus = (B - golden_plus * identity) / (golden_minus - golden_plus)
    spectral_plus = (B - golden_minus * identity) / (golden_plus - golden_minus)

    theta = [
        ideal.left_order().ternary_quadratic_form().theta_series(
            max(test["discriminants"]) + 1
        )
        for ideal in ideals
    ]
    spectral_norms = {}
    for discriminant in test["discriminants"]:
        raw = vector(QQ, [series[discriminant] for series in theta])
        projected = projector * raw
        assert projected != 0
        assert (hecke_two * hecke_two + hecke_two - rational_identity) * projected == 0
        v = vector(K, projected)
        minus_vector = spectral_minus * v
        plus_vector = spectral_plus * v
        spectral_norms[discriminant] = (
            RR(minus_vector.dot_product(metric * minus_vector)),
            RR(plus_vector.dot_product(metric * plus_vector)),
        )

    orbit = test["pari_orbit"]
    gp.eval(
        f"mf=mfinit([{level},2,1],0); E=mfeigenbasis(mf); "
        f"Kf=mffields(mf); idx={orbit}; F=E[idx]; L=lfunmf(mf,F);"
    )
    assert gp.eval("mfcoefs(F,2)[3]==Mod(y-1,Kf[idx])") == "1"
    assert abs(RR(gp.eval("lfunan(L[1],2)[2]")) - RR(golden_minus)) < RR("1e-25")
    assert abs(RR(gp.eval("lfunan(L[2],2)[2]")) - RR(golden_plus)) < RR("1e-25")

    base = test["base"]
    print(f"P={level} strict_golden_orbit={orbit} base_D=-{base}")
    for place in (1, 2):
        assert gp.eval(f"lfunrootres(L[{place}])[3]") == "1"
        base_value = RR(gp.eval(f"lfun(lfuntwist(L[{place}],-{base}),1)"))
        for discriminant in test["discriminants"]:
            assert gp.eval(f"isfundamental(-{discriminant})") == "1"
            assert gp.eval(f"kronecker(-{discriminant},{level})") == "-1"
            assert gp.eval(
                f"lfunrootres(lfuntwist(L[{place}],-{discriminant}))[3]"
            ) == "1"
            central_value = RR(
                gp.eval(f"lfun(lfuntwist(L[{place}],-{discriminant}),1)")
            )
            predicted = (RR(discriminant) / base).sqrt() * central_value / base_value
            actual = spectral_norms[discriminant][place - 1] / spectral_norms[base][place - 1]
            relative_error = abs(actual - predicted) / predicted
            maximum_relative_error = max(maximum_relative_error, relative_error)
            print(
                f"  place={place} D=-{discriminant} "
                f"Gross_norm_ratio={actual} central_L_ratio={predicted} "
                f"relative_error={relative_error}"
            )

print(f"maximum_relative_error={maximum_relative_error}")
assert maximum_relative_error < RR("1e-25")
