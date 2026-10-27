# fl_merge.py -- merge the height chunks of the 50021 P3a run (each chunk's windings are its own argument-principle count)
import json, glob
fs = sorted(glob.glob("zeros_P3a_eta_50021_c*.json")); zs = []; tw = 0; meta = None
for f in fs:
    Z = json.load(open(f)); zs += Z['zeros']; tw += Z['stats']['total_winding']; meta = meta or Z
    print(f, Z['ystart'], Z['box'][2], "winding", Z['stats']['total_winding'], "located", len(Z['zeros']), "seconds %.0f" % Z['seconds'])
zs.sort(key=lambda z: z['w_im'])
dups = sum(1 for a, b in zip(zs, zs[1:]) if abs(complex(a['w_re'], a['w_im']) - complex(b['w_re'], b['w_im'])) < 1e-8)
meta = dict(meta); meta.update(zeros=zs, chunks=fs, stats=dict(total_winding=tw), box=[5.0, 20.0, 11846.81], ystart=0.001)
json.dump(meta, open("zeros_P3a_eta_50021_merged.json", "w"), indent=1)
print("merged: winding %d, located %d, duplicates %d" % (tw, len(zs), dups))
