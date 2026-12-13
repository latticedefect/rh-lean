# Copied 2026-12-12 unchanged below this line from another session's scratchpad (/private/tmp/claude-501/s/824713970963/scratchpad/hilbert_analyse.sage), read end to end before copying; rerun output in hilbert_analyse.out.
# Analyse the two theta series over Q(sqrt5): D = plain - golden, indexed by ideals.
d = load('hilbert_theta.sobj')
tg, tr, TMAX = d['gold'], d['plain'], d['TMAX']
K.<r5> = QuadraticField(5); phi = (1 + r5)/2; O = K.maximal_order()
def elt(a, b): return K(a) + K(b)*phi                    # Q(v) = a + b*phi

# 1. diagonal restriction: sum over Q(v) with Euclidean norm n (= coefficient a) must give 720*Delta
D = {key: tr.get(key, 0) - tg.get(key, 0) for key in set(tr) | set(tg)}
delta = (q*prod((1 - q^m)^24 for m in range(1, 6))).list() if False else None
R.<q> = PowerSeriesRing(ZZ, default_prec=6)
Delta = q*prod((1 - q^m)^24 for m in range(1, 6))
for n in (2, 4, 6):
    s = sum(v for (a, b), v in D.items() if a == n)
    print(f"Euclidean norm {n}: sum of D = {s},  720*tau({n//2}) = {720*Delta[n//2]}")

# 2. index by ideals of Z[phi]: nu = Q(v)/2
assert all(a % 2 == 0 and b % 2 == 0 for (a, b) in D)
by_ideal = {}
for (a, b), v in D.items():
    nu = elt(a//2, b//2)
    I = K.ideal(nu)
    by_ideal.setdefault(I, set()).add(v)
print("\nD depends only on the ideal (unit-invariant):", all(len(s) == 1 for s in by_ideal.values()))
val = {I: s.pop() for I, s in by_ideal.items()}

def complete(I):     # every totally positive generator of I with small trace is within the trace bound?
    return True
one = K.ideal(1)
D1 = val[one]
print("D at the unit ideal:", D1)
norm = lambda I: I.norm()
P2, P3, P5 = K.ideal(2), K.ideal(3), K.ideal(r5)
P11 = [p for p, e in K.ideal(11).factor()]
P19 = [p for p, e in K.ideal(19).factor()]
show = [("(2)", P2), ("(3)", P3), ("(sqrt5)", P5), ("p11", P11[0]), ("p11'", P11[1]), ("p19", P19[0]), ("p19'", P19[1]),
        ("(4)", P2^2), ("(5)", P5^2), ("(2 sqrt5)", P2*P5), ("(6)", P2*P3)]
norm_vals = {}
print("\nnormalized eigenvalues a(I) = D(I)/D(1):")
for name, I in show:
    if I in val:
        norm_vals[name] = val[I] / D1
        print(f"  {name:10s} N={int(norm(I)):4d}  a = {norm_vals[name]}")
    else:
        print(f"  {name:10s} N={int(norm(I)):4d}  (outside the trace bound)")

# 3. Hecke relations for parallel weight 6 (k-1 = 5)
a = norm_vals
def chk(label, lhs, rhs): print(f"  {label}: {lhs} vs {rhs} -> {lhs == rhs}")
print("\nHecke relations:")
if "(4)" in a: chk("a(4) = a(2)^2 - 4^5", a["(4)"], a["(2)"]^2 - 4^5)
if "(5)" in a: chk("a(5) = a(sqrt5)^2 - 5^5", a["(5)"], a["(sqrt5)"]^2 - 5^5)
if "(2 sqrt5)" in a: chk("a(2 sqrt5) = a(2) a(sqrt5)", a["(2 sqrt5)"], a["(2)"]*a["(sqrt5)"])
if "(6)" in a: chk("a(6) = a(2) a(3)", a["(6)"], a["(2)"]*a["(3)"])

# 4. Doi-Naganuma / base change of the level-5 weight-6 newform with the golden character
G = DirichletGroup(5); chi = [c for c in G if c.order() == 2][0]
f = Newforms(chi, 6, names='a')[0]
b = lambda p: f[p]
pred = {"(2)": b(2)^2 - 2*chi(2)*2^5, "(3)": b(3)^2 - 2*chi(3)*3^5, "p11": b(11), "p11'": b(11), "p19": b(19), "p19'": b(19),
        "(sqrt5)": b(5) + b(5).conjugate() if hasattr(b(5), 'conjugate') else None}
print("\ncompare with the lift of the level-5 newform (coefficients in Q(sqrt(-11))):")
for name in ("(2)", "(3)", "(sqrt5)", "p11", "p11'", "p19", "p19'"):
    if name in a: print(f"  {name:8s} ours {a[name]}   lift {pred[name]}   match: {a[name] == pred[name]}")
