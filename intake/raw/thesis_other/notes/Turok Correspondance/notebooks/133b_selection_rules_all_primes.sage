# 133b_selection_rules_all_primes.sage  (2026-09-05)
# Candidate MASS-FREE selection rules for the framework levels, evaluated at every prime 5 <= p < 400 (H >= 3):
#   ingredients: H(p); E8 Coxeter exponents {1,7,11,13,17,19,23,29}; golden closure (x^2+x-1 | charpoly B_2(p)); p mod 12 (Dirac residue 11);
#   tonight's flow data: phase (b1 >= 4), balanced shed (rings exactly {-3,-4,-7}, trace split (3,1)).
#   Rules: V = golden ∧ balanced ∧ curved ; E = H in E8-exponents ∧ golden absent ∧ (H = 17) ; M = H = 23 ∧ p ≡ 11 (12) ; T = H = 29 ;
#   and the single-rule attempts: R_a = H in E8exp ∧ golden absent ; R_b = H in E8exp ∧ curved ; R_c = golden absent ∧ p mod 12 in {1,5,11} ∧ H in E8exp.
import json, os
HERE = os.path.dirname(os.path.abspath(__file__)); OUT = os.path.join(HERE, "_out")
inv = {int(k): v for k, v in json.load(open(os.path.join(OUT, "133_mass_free_selection_chase.json"))).items()}
def I(x):
    return None if x in (None, "None") else int(x)
def Bo(x):
    return x if isinstance(x, bool) else (str(x) == "True")
E8 = {1, 7, 11, 13, 17, 19, 23, 29}; LEVELS = [167, 197, 263, 349]
tab = {}
for p, v in inv.items():
    rings = tuple(int(x) for x in v["rings"]) if v["rings"] else ()
    balanced = (set(rings) == {-3, -4, -7}) and (I(v["tr_shed"]), I(v["tr_core"])) == (3, 1)
    tab[p] = dict(H=I(v["H"]), e8=I(v["H"]) in E8, golden=Bo(v["golden_full"]), mod12=p % 12, curved=I(v["b1"]) >= 4, balanced=balanced, rings=rings, trS=I(v["tr_shed"]), trC=I(v["tr_core"]))
def show(name, pred):
    S = sorted(p for p in tab if pred(p, tab[p])); print("  %-42s -> %s" % (name, S))
    return S
print("rules (mass-free):")
show("V: golden ∧ balanced shed ∧ curved", lambda p, t: t["golden"] and t["balanced"] and t["curved"])
show("golden ∧ curved", lambda p, t: t["golden"] and t["curved"])
show("balanced shed (any)", lambda p, t: t["balanced"])
show("H = 17", lambda p, t: t["H"] == 17)
show("H = 17 ∧ golden absent", lambda p, t: t["H"] == 17 and not t["golden"])
show("H = 23", lambda p, t: t["H"] == 23)
show("H = 23 ∧ p ≡ 11 (12)", lambda p, t: t["H"] == 23 and t["mod12"] == 11)
show("H = 15", lambda p, t: t["H"] == 15)
show("H = 15 ∧ golden", lambda p, t: t["H"] == 15 and t["golden"])
show("H = 15 ∧ p ≡ 11 (12)", lambda p, t: t["H"] == 15 and t["mod12"] == 11)
show("H = 29", lambda p, t: t["H"] == 29)
print("single-rule attempts:")
show("H ∈ E8exp ∧ golden absent", lambda p, t: t["e8"] and not t["golden"])
show("H ∈ E8exp ∧ golden absent ∧ curved", lambda p, t: t["e8"] and not t["golden"] and t["curved"])
show("H ∈ E8exp ∧ curved ∧ trC = 1", lambda p, t: t["e8"] and t["curved"] and t["trC"] == 1)
show("H ∈ E8exp ∧ curved ∧ trC = 1 ∧ golden absent", lambda p, t: t["e8"] and t["curved"] and t["trC"] == 1 and not t["golden"])
show("H ∈ {15}∪E8exp ∧ curved ∧ trC = 1 ∧ rings ⊆ force rings (no covers)", lambda p, t: (t["H"] == 15 or t["e8"]) and t["curved"] and t["trC"] == 1 and set(t["rings"]) <= {-3, -4, -7} and t["rings"])
print("\nlevels' data:", {p: tab[p] for p in LEVELS})
print("383 (second golden+balanced level): H =", tab[383]["H"], "; 33 = n_c * beta_0 =", 3*11)
json.dump({str(p): v for p, v in tab.items()}, open(os.path.join(OUT, "133b_selection_rules_all_primes.json"), "w"), indent=1, default=str)
