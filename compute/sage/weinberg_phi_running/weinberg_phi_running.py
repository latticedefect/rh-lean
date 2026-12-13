# weinberg_phi_running (2026-12-13; Tom: "it doesn't ahve the vaccume corrections", "yes and they will be higher dimenasional fix phi^").
# Leading-log MS-bar running of sin^2(theta_W) below M_Z from fermion loops (no QCD corrections, sharp thresholds):
#   d s2/d ln mu = -(2 alpha/(3 pi)) sum_f Nc Q (T3/2 - Q s2),  d(1/alpha)/d ln mu = -(2/(3 pi)) sum_f Nc Q^2.
# Check: run from the Z pole to mu -> 0 and compare with the low-energy value 0.23867 +- 0.00016 (Erler, Ramsey-Musolf).
# Then: where the running crosses phi^-3 (mu*), and the fixed rule "one step of eight dimensions": phi^-3 - phi^-11.
import math
MZ, s2Z, ainvZ = 91.1876, 0.23122, 127.95
phi = (1 + 5 ** 0.5) / 2
def fermions(light, mc, mb):
    mu_, md_, ms_ = light
    return [(0.000511,1,-1,-0.5),(0.10566,1,-1,-0.5),(1.777,1,-1,-0.5),
            (mu_,3,2/3,0.5),(md_,3,-1/3,-0.5),(ms_,3,-1/3,-0.5),(mc,3,2/3,0.5),(mb,3,-1/3,-0.5)]
def run(light, mc, mb, mu_end, steps):
    fs = fermions(light, mc, mb); s2, ainv = s2Z, ainvZ
    lmu = math.log(MZ); h = (math.log(mu_end) - lmu) / steps; path = [(MZ, s2)]
    for _ in range(steps):
        mu = math.exp(lmu); act = [f for f in fs if f[0] < mu]; a = 1 / ainv
        s2 += -(2 * a / (3 * math.pi)) * sum(Nc * Q * (T3 / 2 - Q * s2) for m, Nc, Q, T3 in act) * h
        ainv += -(2 / (3 * math.pi)) * sum(Nc * Q * Q for m, Nc, Q, T3 in act) * h
        lmu += h; path.append((math.exp(lmu), s2))
    return path
t = phi ** -3
print(f"phi^-3 = {t:.6f}")
for light in [(0.3, 0.3, 0.5), (0.1, 0.1, 0.3), (0.5, 0.5, 0.7)]:
    p = run(light, 1.27, 4.18, 1e-4, 200000)
    print(f"light-quark thresholds {light}: s2(mu -> 0) = {p[-1][1]:.5f} (measured 0.23867 +- 0.00016); mu* = {next(m for m, s in p if s >= t):.2f} GeV")
for mc, mb in [(1.27, 4.18), (1.5, 4.5), (1.67, 4.78)]:
    p = run((0.3, 0.3, 0.5), mc, mb, 0.5, 60000)
    print(f"m_c = {mc}, m_b = {mb}: mu* = {next(m for m, s in p if s >= t):.2f} GeV")
c = t - phi ** -11
print(f"phi^-11 = {phi ** -11:.6f};  phi^-3 - phi^-11 = {c:.6f};  minus Z pole 0.23122 = {c - 0.23122:+.6f} = {(c - 0.23122) / 0.00003:+.1f} x 0.00003")
