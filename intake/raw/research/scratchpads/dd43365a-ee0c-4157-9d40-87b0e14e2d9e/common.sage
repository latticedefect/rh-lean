pari.allocatemem(2*10^9)
mf = pari('mfinit([3,7,Mod(2,3)],0)'); f = pari('mfbasis')(mf)[0]
L = pari('lfunmf')(mf, f)
Z = pari('lfuncreate')(pari('x^2+x+1'))   # Dedekind zeta of Q(omega) = zeta * L(chi_-3) = L(eta_0)
zs = pari('lfunzeros')(L, 300)
print("zeros of L(f) on Re=7/2 with t<=300:", len(zs), flush=True)
vals = []
for g in zs:
    s0 = pari('7/12') + pari('I')*g/6
    v = abs(pari('lfun')(Z, s0).sage())
    hz = abs(pari('lfun')(L, 6*s0).sage())
    vals.append((float(g), float(v), float(hz)))
for g,v,hz in vals[:8]:
    print("gamma=%.6f  s0=7/12+%.6fi  |zeta_K(s0)|=%.6g  |L(f,6 s0)|=%.2g" % (g, g/6, v, hz), flush=True)
m = min(vals, key=lambda t: t[1])
print("min |zeta_K(7/12+i gamma/6)| over all %d zeros: %.6g at gamma=%.6f" % (len(vals), m[1], m[0]))
print("max |L(f,6 s0)| (should be ~0):", max(t[2] for t in vals))
