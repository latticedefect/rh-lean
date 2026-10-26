# ds_phaseA.sage : first three levels (167, 1013, 5003) only. Diagonal c_jj, exact zero set (j, m values <= 100), identities S and G.
import json, sys
sys.stdout.reconfigure(line_buffering=True)
Kc = CyclotomicField(54); z = Kc.gen()
def elt(s): return Kc(sage_eval(s, locals={"zeta54": z}))
def table(p):
    J = json.load(open("sl_%d.json" % p)); return {(r["j"], r["m"]): elt(r["exact"]) for r in J["coef_over_sqrt_p108"]}
forms = [(1, 0, 27), (4, 2, 7), (4, -2, 7)]
vals = sorted(set(a*x*x + b*x*y + c*y*y for (a, b, c) in forms for x in range(-12, 13) for y in range(-12, 13)) - {0})
V = [v for v in vals if v <= 100]
print("values <= 100 of primitive disc -108 forms:", V)
def bfor(p): return [b for b in range(54) if (b*b + p) % 27 == 0 and b % 2 == ((p - 1)//2) % 2][0]
out = {}
def sage_to_py(o):
    if isinstance(o, dict): return {str(k): sage_to_py(v) for k, v in o.items()}
    if isinstance(o, (list, tuple)): return [sage_to_py(x) for x in o]
    if o in ZZ: return int(o)
    return str(o)
for p in (167, 1013, 5003):
    T = table(p); b = bfor(p)
    c = lambda j, m: T.get((j, m), Kc(0))
    diag = {j: c(j, j) for j in V}
    nz = [j for j in V if diag[j] != 0]
    print("\n== p = %d (mod 108 = %d), b = %d" % (p, p % 108, b))
    print("diagonal c_jj nonzero at j =", nz)
    print("diagonal c_jj zero at j =", [j for j in V if diag[j] == 0])
    for j in nz: print("   c_{%d,%d}/sqrt = %s = %.10f" % (j, j, diag[j], float(diag[j].real() if hasattr(diag[j],'real') else 0) if False else CC(diag[j].complex_embedding()).real()))
    zs = [(j, m) for j in V for m in V if j*m <= 100 and c(j, m) == 0]
    print("zeros with jm <= 100:", zs)
    zsq = [(j, m) for j in V for m in V if c(j, m) == 0]
    out[p] = dict(b=b, diag_nonzero=nz, zeros_jm100=zs, zeros_square=zsq)
    # identities
    S = all(c(25*j, m) == c(j, 25*m) for j in V for m in V if 25*j <= 100 and 25*m <= 100)
    sig25 = Kc.hom([z**25]); sig5 = Kc.hom([z**5])
    G = all(c(25*j, 25*m) == sig25(c(j, m)) for j in V for m in V if 25*j <= 100 and 25*m <= 100)
    print("S: c_{25j,m} = c_{j,25m} (all j,m with 25j,25m <= 100):", S, "  G: c_{25j,25m} = sigma_25(c_jm):", G)
    print("c_{1,25} =", c(1, 25), "; c_{25,1} =", c(25, 1), "; sigma_5(c11) =", sig5(c(1, 1)), "; 2(z^5b + z^-5b) =", 2*(z**(5*b) + z**(-5*b)))
    print("c_{25,25} =", c(25, 25), "; 2(z^25b + z^-25b) =", 2*(z**(25*b) + z**(-25*b)))
    print("any j or m = 0 mod 5 but not 0 mod 25 in support:", [k for k in T if (k[0] % 5 == 0 and k[0] % 25) or (k[1] % 5 == 0 and k[1] % 25)])
    print("support j:", sorted(set(k[0] for k in T if T[k] != 0)))
    print("support m:", sorted(set(k[1] for k in T if T[k] != 0)))
    print("zeros on the square (j,m values <= 100):", len(zsq), "of", len(V)**2)
json.dump(sage_to_py(out), open("phaseA.json", "w"), indent=0)
# grid at 5003 of zero/nonzero
T = table(5003)
print("\nzero map at 5003 (rows j, cols m; '.' = 0, '#' = nonzero):")
print("      " + " ".join("%3d" % m for m in V))
for j in V: print("%4d  " % j + " ".join("  ." if T.get((j, m), 0) == 0 else "  #" for m in V))
