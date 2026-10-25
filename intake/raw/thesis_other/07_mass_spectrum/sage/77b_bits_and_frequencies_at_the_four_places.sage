# 77b_bits_and_frequencies_at_the_four_places.sage (2026-09-06)
# Real axis of s = cost per flip in bits; imaginary axis = phase at frequency log q (Ihara period 2 pi / log q).
# At Hecke place q: Perron point q+1 (walk entropy per flip log2(q+1) bits), cuspidal edge 2 sqrt q (log2(2 sqrt q) bits),
# condensation depth log2((q+1)/(2 sqrt q)); electron anchor x = 1 on the critical line: cos(theta_e) = 1/(2 sqrt 2);
# muon/tau excess cost per flip over log 3. Output: _out/77b_*.txt/json
import json, os
RF = RealField(100); L2 = RF(2).log()
phi = (1 + RF(5).sqrt())/2
lines = []; rows = []
def P(s=""):
    print(s); lines.append(str(s))
P("place q | Perron q+1 (bits) | edge 2sqrt(q) (bits) | depth log2((q+1)/(2sqrt q)) | gap (q+1)-2sqrt(q) | Ihara period 2pi/log q")
for q in [2, 3, 5, 7]:
    q = RF(q); per = (q + 1).log()/L2; edge = (2*q.sqrt()).log()/L2
    P("  %d | %.6f | %.6f | %.6f | %.6f | %.6f" % (q, per, edge, per - edge, (q + 1) - 2*q.sqrt(), 2*RF.pi()/q.log()))
    rows.append({"q": int(q), "perron_bits": float(per), "edge_bits": float(edge), "depth_bits": float(per - edge)})
th_e = (1/(2*RF(2).sqrt())).arccos()
P("electron anchor x = 1: theta_e = arccos(1/(2 sqrt2)) = %.12f rad = %.6f deg, cos^2 = %.6f, tau_e = theta_e/log2 = %.12f" % (th_e, th_e*180/RF.pi(), th_e.cos()**2, th_e/L2))
for name, n in [("muon", RF("11.07952565046654")), ("tau", RF("16.94470160162334"))]:
    cost = n*phi.log()
    P("%s: cost per flip n log(phi) = %.9f nats = %.9f bits; excess over log 3 = %.9f nats = %.9f bits" % (name, cost, cost/L2, cost - RF(3).log(), (cost - RF(3).log())/L2))
# gas term c (Z_p - H) = n* - b - delta at the roots, from the note's inputs (b, c, digits)
for name, n, b, digits in [("muon", RF("11.07952565046654"), QQ(144)/13, [0,-1,-22,35,9,-85,-53,116]),
                           ("tau", RF("16.94470160162334"), QQ(305)/18, [0,-21,-34,-49,89,-103,-116,86])]:
    delta = sum(QQ(digits[k])/240**(k+1) for k in range(8))
    P("%s: b = %.15f  delta = %.12e  n* - b = %.12e  gas term c(Z-H) = n* - b - delta = %.12e" % (name, RF(b), RF(delta), n - RF(b), n - RF(b) - RF(delta)))

os.makedirs("_out", exist_ok=True)
open("_out/77b_bits_and_frequencies_at_the_four_places.txt", "w").write("\n".join(lines) + "\n")
json.dump({"rows": rows, "theta_e": float(th_e)}, open("_out/77b_bits_and_frequencies_at_the_four_places.json", "w"), indent=1)
