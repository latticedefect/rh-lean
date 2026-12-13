# Copied 2026-12-12 unchanged below this line from another session's scratchpad (/private/tmp/claude-501/s/824713970963/scratchpad/dn_check.sage), read end to end before copying; rerun output in dn_check.out.
G = DirichletGroup(5); chi = [c for c in G if c.order() == 2][0]
f = Newforms(chi, 6, names='a')[0]
F = f.hecke_eigenvalue_field(); a0 = F.gen()
emb = F.embeddings(CC)[0]
b = lambda p: f[p]
c = lambda p: ZZ(chi(p))
pred = {"(2)": b(2)^2 - 2*c(2)*2^5, "(3)": b(3)^2 - 2*c(3)*3^5, "p11": b(11), "p19": b(19)}
b5 = emb(b(5)); pred["(sqrt5)"] = 2*b5.real()
ours = {"(2)": 20, "(3)": 90, "(sqrt5)": -90, "p11": 252, "p19": -220}
print("level-5 newform: b(2) =", b(2), " b(3) =", b(3), " b(5) =", b(5), " (a0^2 =", a0^2, ")")
for k in ours: print(f"  {k:8s} golden-twist matter {ours[k]:6d}   lift of level-5 form {pred[k]}   match: {QQ(round(pred[k])) == ours[k] if k == '(sqrt5)' else pred[k] == ours[k]}")
print("  |b(5)|^2 =", emb(b(5)).abs()^2, " = 5^5 =", 5^5)
