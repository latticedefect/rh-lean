import json, numpy as np
d = json.load(open("ct_data.json"))
P = np.array(d["P"], float); PHI = np.array(d["PHI"]); KS = np.array(d["KS"])
n = len(P); rng = np.random.default_rng(1)
SHUF = [rng.permutation(n) for _ in range(200)]


def best_sheet(pred):           # pred: (models, n) ints; best match fraction over 6 relabelings
    out = np.zeros(pred.shape[0])
    for s in (1, -1):
        for c in range(3):
            out = np.maximum(out, ((s * pred + c) % 3 == KS_cur[None, :]).mean(1))
    return out.max()
def best_phase(phat):           # phat: (models, n) radians
    return np.cos(PHI_cur[None, :] - phat).mean(1).max()

def report(name, pred, phat=None):
    global KS_cur, PHI_cur
    KS_cur, PHI_cur = KS, PHI
    obs_s = best_sheet(pred); obs_p = best_phase(phat) if phat is not None else None
    ns, npz = [], []
    for perm in SHUF:
        KS_cur, PHI_cur = KS[perm], PHI[perm]
        ns.append(best_sheet(pred))
        if phat is not None: npz.append(best_phase(phat))
    line = f"{name}: sheet match {obs_s:.3f} (null max median {np.median(ns):.3f}, p = {np.mean(np.array(ns) >= obs_s):.2f})"
    if phat is not None:
        line += f" | phase corr {obs_p:+.3f} (null median {np.median(npz):+.3f}, p = {np.mean(np.array(npz) >= obs_p):.2f})"
    print(line)

# Model 1: time phases t log p on the 6pi cover
T = np.arange(0.01, 300.0, 0.01)
theta = T[:, None] * np.log(P)[None, :]
report("Model 1  time phase t*log p, t in (0,300]", np.floor(theta / (2 * np.pi)).astype(int) % 3,
       (theta % (6 * np.pi)) / 3)


fams = [(nm, np.arccos(np.clip(np.array(ap) / (2 * np.sqrt(P)), -1, 1))) for nm, ap in d["fams"]]
print("level-167 eigenforms (embeddings):", len(fams), "| coefficient-field degrees:", sorted({nm for nm, _ in fams}))
TH = np.array([th for _, th in fams])
report("Model 2  Frobenius angle (all forms)  ", np.floor(3 * TH / np.pi).astype(int) % 3, 3 * TH % (2 * np.pi))
gold = np.array([th for nm, th in fams if nm == "2"])
if len(gold):
    report("Model 2g golden doublet only        ", np.floor(3 * gold / np.pi).astype(int) % 3, 3 * gold % (2 * np.pi))
