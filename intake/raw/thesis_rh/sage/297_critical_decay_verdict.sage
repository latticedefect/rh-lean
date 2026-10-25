"""
297_critical_decay_verdict.sage (2026-09-04) — does the critical-decay route (CombBound.
combAbs_le_of_criticalDecay) have any chance? Reads the STORED minimizer split of sage/255
(no recomputation) and compares three O(1) numbers in the levy-form coordinates of
RHClose/ArchDominance:  W/mass = pole + arch + k(0) - 2*primeComb/mass.
The ceiling the critical-decay theorem would give is (log4+4)*A*(1+log x) with A >= mass,
so 2*combAbs/mass >= 2*(log4+4)*(1+log x). Compare against the actual prime side.
"""
import os, json, math
HERE = os.path.dirname(os.path.abspath(__file__)); OUT = os.path.join(HERE,"_out","297_critical_decay_verdict")
d = json.load(open(os.path.join(HERE,"_out","255_levy_energy_identity.json")))
k0 = d["constants"]["k0"]
best = {}
for e in d["ritz"]:
    k = e["x"]
    if k not in best or e["N"] > best[k]["N"]: best[k] = e
print("k(0) = psi(1/4) - log(pi) = %.7f   (|k0| = %.7f)" % (k0, -k0))
print()
print("%-6s %-9s %-9s %-11s %-12s %-12s %-11s %-9s" %
      ("x","pole","arch","pole+arch","surplus","2*comb/mass","lam_min","ceiling"))
rows=[]
for x in sorted(best):
    e = best[x]; s = e["split_at_min"]
    pole, arch = s["pole"], s["energy_arch"]
    surplus = pole + arch + k0                 # archimedean budget over |k(0)|
    lam = e["lam_min_full"]
    prime_side = surplus - lam                 # = 2*primeComb/mass, from the levy form
    ceiling = 2*(math.log(4)+4)*(1+math.log(x))  # what critical decay would give, per unit mass
    rows.append({"x":x,"pole":pole,"arch":arch,"surplus":surplus,"prime_side":prime_side,
                 "lam":lam,"ceiling":ceiling})
    print("%-6s %-9.5f %-9.5f %-11.5f %-12.6f %-12.6f %-11.4g %-9.2f" %
          (x, pole, arch, pole+arch, surplus, prime_side, lam, ceiling))
print()
print("VERDICT")
big=[r for r in rows if r["x"]>=3.0]
print("  archimedean side pole+arch: %.5f -> %.5f  (BOUNDED, converging, not growing like log x)"
      % (rows[0]["pole"]+rows[0]["arch"], rows[-1]["pole"]+rows[-1]["arch"]))
print("  actual prime side 2*primeComb/mass at x=2,3,4,5: %s"
      % [round(r["prime_side"],5) for r in rows if r["x"] in (2.0,3.0,4.0,5.0)])
print("  critical-decay CEILING at the same x:            %s"
      % [round(r["ceiling"],2) for r in rows if r["x"] in (2.0,3.0,4.0,5.0)])
r5=[r for r in rows if r["x"]==5.0][0]
print("  at x=5 the ceiling overshoots the true prime side by a factor of %.0f" % (r5["ceiling"]/r5["prime_side"]))
print("  => the critical-decay route is DEAD: its ceiling grows like log x while the whole")
print("     archimedean budget is bounded (~5.40) and the true prime side is ~0.03.")
json.dump({"k0":k0,"rows":rows}, open(OUT+".json","w"), indent=1)
print("saved", OUT+".json")
