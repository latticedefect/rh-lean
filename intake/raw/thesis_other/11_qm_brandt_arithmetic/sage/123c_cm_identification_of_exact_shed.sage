# 123c_cm_identification_of_exact_shed.sage  (2026-09-05)
# Receipt 94's CM-identification step (fingerprint (T2,T3,T5,T7, Eichler weight) matched against the supersingular j-module;
# class-number-one CM j-invariants reduced mod p) rerun on the EXACT-map shed sets of receipt 123 (123b where it superseded 123).
# Per prime: shed vertices -> CM discriminants; CM cells present but kept; shed cells that are not class-number-one CM.
# RowLog keyed by (p, shed set) so a changed shed set is recomputed.  Data only.
import json, os, sys, time
HERE = os.path.dirname(os.path.abspath(__file__)); OUT = os.path.join(HERE, "_out"); sys.path.insert(0, HERE)
from _rows import RowLog
log = RowLog(os.path.join(OUT, "123c_cm_identification_of_exact_shed.jsonl"), echo=False)
CM1 = {-3: 0, -4: 1728, -7: -3375, -8: 8000, -11: -32768, -12: 54000, -16: 287496, -19: -884736,
       -27: -12288000, -28: 16581375, -43: -884736000, -67: -147197952000, -163: -262537412640768000}
HECKE_NS = [2, 3, 5, 7]
def eichler_weights(B):
    nn = B.nrows(); w = [None]*nn; w[0] = QQ(1); ch = True
    while ch:
        ch = False
        for i in range(nn):
            for j in range(nn):
                if w[i] is not None and w[j] is None and B[i,j] != 0:
                    w[j] = w[i]*B[j,i]/B[i,j]; ch = True
    m = min(w); return [QQ(v/m) for v in w]
shed_of = {}
for src in ("123_exact_surgery_all_primes.jsonl", "123b_exact_surgery_unconverged_long.jsonl"):
    pth = os.path.join(OUT, src)
    if os.path.exists(pth):
        for l in open(pth):
            r = json.loads(l)["row"]; shed_of[int(r["p"])] = (sorted(int(v) for v in r["shed"]), bool(r.get("converged", True)), src[:4])
print("shed sets loaded for %d primes" % len(shed_of))
tot_shed = 0; tot_noncm = 0; kept_cm = {}; shed_D_all = {}
for p in sorted(shed_of):
    shed, conv, src = shed_of[p]
    if log.done([p, shed]):
        row = log.rows[json.dumps([p, shed])]
    else:
        pz = Integer(p); Bm = BrandtModule(pz); B = Bm.hecke_matrix(2); nn = B.nrows(); wts = eichler_weights(B)
        fpB = {v: tuple(int(Bm.hecke_matrix(n)[v,v]) for n in HECKE_NS) + (str(wts[v]),) for v in range(nn)}
        S = SupersingularModule(pz); js = S.supersingular_points()[0]; Sh = {n: S.hecke_matrix(n) for n in HECKE_NS}; wS = eichler_weights(Sh[2])
        fpS = {str(js[k]): tuple(int(Sh[n][k,k]) for n in HECKE_NS) + (str(wS[k]),) for k in range(len(js))}
        F = js[0].parent(); cm_here = {}
        for D, jD in CM1.items():
            jr = F(jD)
            if jr in js: cm_here[D] = str(jr)
        ident = []
        for v in shed:
            fp = fpB[v]; matches = [j for j, f in fpS.items() if f == fp]; Ds = [D for D, jr in cm_here.items() if jr in matches]
            ident.append([int(v), [str(x) for x in fp], matches, [int(D) for D in Ds]])
        shed_D = sorted(set(D for _,_,_,Ds in ident for D in Ds), reverse=True)
        row = dict(p=int(p), dim=int(nn), shed=shed, converged=conv, source=src, cm_present={int(D): j for D, j in cm_here.items()}, shed_ident=ident,
                   shed_D=shed_D, cm_kept=sorted(set(cm_here) - set(shed_D), reverse=True), n_shed_noncm=sum(1 for _,_,_,Ds in ident if not Ds))
        log.add([p, shed], row)
    tot_shed += len(row["shed"]); tot_noncm += row["n_shed_noncm"]
    if row["cm_kept"]: kept_cm[p] = row["cm_kept"]
    shed_D_all[p] = row["shed_D"]
    if row["shed"]:
        print("p=%3d dim=%2d shed=%-16s -> CM disc %-22s kept CM %-18s non-CM shed %d %s" % (p, row["dim"], row["shed"], row["shed_D"], row["cm_kept"], row["n_shed_noncm"], "" if row["converged"] else "(unconverged in 123)"))
print("\nTOTAL: shed cells %d ; shed cells that are not class-number-one CM: %d ; primes with CM cells kept: %d" % (tot_shed, tot_noncm, len(kept_cm)))
from collections import Counter
print("shed discriminant multiset:", sorted(Counter(D for Ds in shed_D_all.values() for D in Ds).items()))
print("at 167:", shed_D_all.get(167), "; 197:", shed_D_all.get(197), "; 263:", shed_D_all.get(263), "; 349:", shed_D_all.get(349))
log.finish(os.path.join(OUT, "123c_cm_identification_of_exact_shed.json"))
