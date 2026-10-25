"""
node_transform_check.sage (2026-09-27)
Compares the Lean node pipeline (NodeTransformEval.lean, #eval) with 2(-1)^i j_{2i}(u) at u = P/2^64,
i in {0, 10, 44}, via mpmath at 60 digits.
"""
import mpmath as mp
mp.mp.dps = 60
Ps = [909424482833880894668, 27670116110564327424, 318206335271489765376]
lean = [[(-48755667355814993480880021938284980657888968788, 86359507366467070),
    (-13336695613253032381258519124452801579243143978, 1248557523127146),
    (379376617807843931835641870550872, 26975568768073)],
  [(1943787408201590164825679039780887774122213454605, 181), (722073017969189343532761522, 180), (-11, 180)],
  [(-169379392990761231449387043515351633827955078818, 25110), (27168303835492092798169824406538183564240207256, 180),
    (-26, 180)]]
S = mp.mpf(2) ** 160
for P, row in zip(Ps, lean):
    u = mp.mpf(P) / mp.mpf(2) ** 64
    for i, (v, e) in zip([0, 10, 44], row):
        ref = 2 * (-1) ** i * mp.sqrt(mp.pi / (2 * u)) * mp.besselj(2 * i + mp.mpf(1) / 2, u)
        val = mp.mpf(v) / S
        err = mp.mpf(e) / S
        dev = abs(val - ref)
        print(mp.nstr(u, 12), i, mp.nstr(ref, 25), mp.nstr(val, 25), "dev", mp.nstr(dev, 5), "bound", mp.nstr(err, 5), "(J=90 tail not included)", "ok" if dev <= err + mp.mpf(10) ** -24 else "CHECK")
