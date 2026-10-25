#!/usr/bin/env sage
"""
Cascade rung walk counts — do the lower golden-φ rungs' spectral data
appear in the quark/hadron backbone formulas?

The cascade {23, 67, 107, 167} has dims {3, 6, 10, 15} = {T_2,...,T_5}.
Each rung has its own walk counts, cavity NB_6, and determinant.
Question: are the quark bridge formula (in-plane 32) and the hadron
backbones (proton 1836, pion 273) visible at the lower rungs?

OUTPUT: terminal + saved results
"""

cascade = [23, 67, 107, 167]

for p in cascade:
    B = BrandtModule(p)
    d = B.dimension()
    T2 = B.hecke_matrix(2)
    I = matrix.identity(d)

    s1 = int(T2.trace())
    s2 = int((T2^2).trace())
    s3 = int((T2^3).trace())
    s4 = int((T2^4).trace())

    # NB6 via Bass-Hashimoto
    p0=I; p1=T2
    p2=T2*p1-2*p0; p3=T2*p2-2*p1
    p4=T2*p3-2*p2; p5=T2*p4-2*p3
    p6=T2*p5-2*p4
    nb6 = int(p6.trace())

    det_val = int(T2.det())

    # Charpoly and golden division
    cp = T2.charpoly()
    R = cp.parent(); x = R.gen()
    golden = x^2 + x - 1
    q_rem, r_rem = cp.quo_rem(golden)

    print(f'=== p={p}, dim={d} ===')
    print(f'  sigma_1={s1}, sigma_2={s2}, sigma_3={s3}, sigma_4={s4}')
    print(f'  NB_6={nb6}, NB_6 - 7 = {nb6-7}')
    print(f'  det={det_val}')
    print(f'  charpoly remainder mod (x^2+x-1): {r_rem}')
    print(f'  --- backbone tests ---')
    print(f'  sigma_3 * 54 = {s3*54}  (proton at 167: 34*54=1836)')
    print(f'  sigma_4 - 5 = {s4-5}  (pion at 167: 278-5=273)')
    print(f'  sigma_2 + 47 = {s2+47}  (Z at 167: 50+47=97)')
    print(f'  NB_6 - 11 = {nb6-11}  (Higgs at 167: 144-11=133)')
    print(f'  2*sigma_1^2 = {2*s1**2}  (in-plane bridge at 167: 32)')
    print()

print('DONE')
