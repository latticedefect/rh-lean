# compute/sage/dh_control.py -- receipt-writing driver for the Davenport-Heilbronn / Epstein off-line-zero controls.
# Usage (from the repository root):   sage -python compute/sage/dh_control.py
#         verdict only, on an existing output folder:   python3 compute/sage/dh_control.py --verdict-only <folder>
#
# NOTE ON FORMAT. The README says Sage scripts (.sage); this run was PYTHON with mpmath, numpy and scipy, executed under Sage's
# interpreter (`sage -python`, Sage 10.9, mpmath 1.4.1 per proposal.md). There is no Sage-specific code, so this is a plain .py driver.
# The mathematics lives, unchanged, in compute/sage/dh_control/*.py (copied verbatim from the run's scratch directory); this file
# only calls those scripts in the order and with the arguments the run used, then writes the receipt in the template's form.
#
# NOTE ON PROVENANCE. The original run (2026-10-25, by a Sonnet agent, in a scratch directory) was driven by hand. The stage order and
# arguments below are reconstructed from each script's `Usage:` line, the log headers and the numbers in the receipt's RESULTS.md. This
# driver has NOT been executed as a whole: the receipt compute/receipts/2026-10-25_dh_control/ packages the original run's outputs
# (see its RUN.md). A rerun of this driver is a new dated receipt folder.
#
# ---- PROPOSAL (written 2026-10-25 before the run, proposal.md; copied verbatim into the receipt's RUN.md) ----
QUESTION   = ("Does the window form's negative-square count kappa(Arch - Comb on a span) (and the box-versus-line zero count) detect off-line zeros "
              "when they exist, using Davenport-Heilbronn (no Euler product, functional equation, off-line zeros from height 85.7) and the "
              "Epstein combinations F_c = (Z_1 + c Z_2)/2 of Q(sqrt-5) as controls, against zeta, L(eta), zeta_K, L(chi_-4)L(chi_5), L(chi_-4) baselines?")
HYPOTHESIS = ("Off-line quartets contribute 4 Re[ghat(gamma + i delta)^2], which can be negative, so kappa(Q) >= 2 (pole-bearing; W = Q + Pole has a "
              "negative square) or kappa(Q) >= 1 (pole-free) when the span resolves an off-line quartet; baselines keep kappa = 1 (zeta, zeta_K), 0 "
              "(L(eta), L(chi_-4)L(chi_5), L(chi_-4)); the standard spans (highest frequency 24.6, 18.1, 15.4 at N = 46, 185, 463) cannot reach "
              "DH's first off-line pair (height 85.7), so kappa(Q_DH) = 0 there is no information; a span centred on 85.7 sees it; the box count "
              "gives N_box - N_line = 2 per off-line pair.")
REFUTES    = ("Window form blind: a control has an off-line quartet with gamma inside the span's reach and |beta - 1/2| >= 0.3, the explicit-formula "
              "gate E passes, and kappa(Q_control) (resp. n-(W)) still equals the baseline value on every such span and N. Box count blind: a "
              "strip contains a confirmed off-line zero and N_box = N_line. A failed gate E or a baseline kappa differing from the existing "
              "receipts invalidates the run (convention error), not the instrument.")
NODES      = []   # none: this is an instrument control, it bears on no node of dag/nodes.yaml
REGISTER   = ("LIVE_PROOF.md section 8: the Davenport-Heilbronn controls proposed 2026-10-20 16:34 and 2026-10-22 22:30 and never run "
              "(section 8 preamble 'Never run'; section 7.12 l.2070)")
# -----------------------------------------------------------------------------------------
import os, sys, time, json, subprocess, datetime, platform, shutil, hashlib

NAME = "dh_control"
DATE = datetime.date.today().isoformat()
ROOT = os.getcwd()
PKG = os.path.join(ROOT, "compute", "sage", "dh_control")
OUT = os.path.join(ROOT, "compute", "receipts", f"{DATE}_{NAME}")

# ---- parameters of the run (every one named; precision is fixed inside the scripts: 25 digits for zeros / box counts,
#      60 digits for the cosine-span forms (mp_cos_A.py MPDPS default), float64 for the thesis / HF spans) ----
NS            = [46, 185, 463]          # window levels N, L = log N
OC_DH         = "85.69934849"           # centre of the targeted span: height of DH's first off-line zero
OC_DH2        = "114.16334273"          # DH's second off-line pair
ZERO_RUNS     = [("DH", 100, 2), ("DH", 130, 3), ("B3", 100, 3), ("B0.5", 100, 3), ("ZK", 60, 3)]   # (name, height H, processes)
LOWBOX        = [("DH", 100, 2), ("B3", 100, 3), ("B0.5", 100, 3)]   # |Im| < t1 box and real-axis scan (zeros.py argv: NAME H NPROC)
MP_NPROC      = {46: 12, 185: 14, 463: 14}   # 60-digit A-matrices; N = 46 two quadrature levels, 185 and 463 coarse level only (MPLEVELS=coarse)
MP_LEVELS     = {46: "coarse,fine", 185: "coarse", 463: "coarse"}
PHOTON        = [("DH", 0.3, 20), ("DH", 20, 40), ("DH", 40, 60), ("DH", 60, 80), ("DH", 80, 100), ("DH", 100, 120),
                 ("ZK", 0.5, 20), ("L2", 0.5, 20), ("ZK", 20, 40), ("L2", 20, 40), ("ZK", 40, 60), ("L2", 40, 60),
                 ("B0.5", 0.5, 10), ("B0.5", 10, 20)]           # (function, t1, t2); photon_style.py nl = ne = 400, nh = 60
GATE_E        = [("zeta", 46, 12.0), ("zeta", 46, 25.0), ("DH", 46, 60.0), ("DH", 46, 82.0), ("DH", 46, 85.7), ("DH", 185, 85.7),
                 ("DH", 185, 114.2), ("B0.5", 46, 15.4), ("B0.5", 46, 30.0), ("B0.5", 185, 15.4),
                 ("B3", 46, 3.66), ("B3", 46, 14.0), ("B3", 185, 21.0)]     # (function, N, omega); g = cos(pi w/L)^8 cos(omega w)
ATTRIBUTION   = [("DH_HF", 185, OC_DH), ("B0.5", 46, "cosine")]
params = dict(NS=NS, OC_DH=OC_DH, OC_DH2=OC_DH2, ZERO_RUNS=ZERO_RUNS, LOWBOX=LOWBOX, MP_NPROC=MP_NPROC, MP_LEVELS=MP_LEVELS,
              PHOTON=PHOTON, GATE_E=GATE_E, ATTRIBUTION=ATTRIBUTION, dps_zeros=25, dps_cosine_span=60, float64_spans="thesis,cosine,hf")

def stages():
    """(id, script, args, env, stdout_file) in execution order; scripts run with cwd = the work folder, files read/written there."""
    S = []
    def add(i, script, *args, env=None, out=None): S.append((i, script, [str(a) for a in args], env or {}, out))
    add("fe_quick", "fe_quick.py")
    for (nm, H, npr) in ZERO_RUNS:
        add(f"zeros_{nm}_{H}", "zeros.py", nm, H, npr)
        if nm == "DH" and H == 100:
            add("lowbox_DH", "lowbox.py", "DH", 100, 2)          # needs zeros_DH.json of the H = 100 run
            S.append(("keep_DH_H100", None, ["zeros_DH.json", "zeros_DH_H100.json"], {}, None))   # copy; the H = 130 run overwrites zeros_DH.json
    for (nm, H, npr) in LOWBOX:
        if nm != "DH": add(f"lowbox_{nm}", "lowbox.py", nm, H, npr)
    for N in NS:
        add(f"fl_thesis_cosine_{N}", "fl_windows.py", N, "thesis,cosine", "all")
    for N in (46, 185):
        add(f"fl_hf_{N}", "fl_windows.py", N, "hf", "all", OC_DH)
    for N in NS:
        add(f"hf_scan_{N}", "hf_scan.py", N)
    add("hf_extra", "hf_extra.py")
    for N in NS:
        add(f"mp_A_{N}", "mp_cos_A.py", N, MP_NPROC[N], env={"MPLEVELS": MP_LEVELS[N]})
        add(f"mp_Q_{N}", "mp_cos_Q.py", N)
    for (nm, t1, t2) in PHOTON:
        add(f"photon_{nm}_{t1}_{t2}", "photon_style.py", nm, t1, t2, 2)
    add("l2_check", "l2_check.py")
    for (nm, N, om) in GATE_E:
        add(f"gate_E_{nm}_{N}_{om}", "gate_E.py", nm, N, om)
    for (w, N, x) in ATTRIBUTION:
        add(f"attribution_{w}_{N}", "attribution.py", w, N, x)
    add("table_float64_mp", "make_tables.py", out="tables.md")
    add("table_zeros", "zero_tables.py", out="zero_tables.md")
    add("table_hf", "hf_table.py", out="hf_table.md")
    return S

# ---- the verdict, computed from the measured outputs (pre-registered criteria of the proposal block) ----
def nneg(r):  # n- of W if present else of Q, hf_scan.py record
    return (r.get("inertia_W") or r["inertia_Q"])[2]

def verdict(d):
    """d = folder holding mp_Q_<N>.json, hf_scan_N<N>.json, zeros_DH.json. Returns (VERDICT, list of (check, ok, detail))."""
    chk = []
    blind = False      # "negative": baselines reproduce but the Epstein controls (off-line zeros inside the reach) sit at the baseline value
    def rec(name, ok, detail): chk.append((name, bool(ok), detail))
    try:
        mp_ = {N: json.load(open(os.path.join(d, f"mp_Q_{N}.json"))) for N in NS}
        base_ok = all(mp_[N]["zeta"]["Q"]["inertia"][2] == 1 and mp_[N]["zeta"]["W"]["inertia"][2] == 0 and mp_[N]["zK20"]["Q"]["inertia"][2] == 1
                      and mp_[N]["zK20"]["W"]["inertia"][2] == 0 and all(mp_[N][f]["Q"]["inertia"][2] == 0 for f in ("eta", "L2_20", "chi-4")) for N in NS)
        rec("baselines kappa (60 digits, cosine span): zeta 1, zeta_K 1, L(eta) 0, L(chi_-4)L(chi_5) 0, L(chi_-4) 0, all N", base_ok,
            {N: {f: mp_[N][f]["Q"]["inertia"][2] for f in ("zeta", "eta", "zK20", "L2_20", "chi-4")} for N in NS})
        b05 = {N: (mp_[N]["B0.5"]["Q"]["inertia"][2], mp_[N]["B0.5"]["W"]["inertia"][2]) for N in NS}
        rec("Epstein c = 1/2: kappa(Q) = 2 at every N (baseline zeta_K 1)", all(v[0] == 2 for v in b05.values()), {N: f"Q {v[0]} / W {v[1]}" for N, v in b05.items()})
        b3 = {N: (mp_[N]["B3"]["Q"]["inertia"][2], mp_[N]["B3"]["W"]["inertia"][2]) for N in NS}
        rec("Epstein c = 3: kappa(Q) >= 2 at every N", all(v[0] >= 2 for v in b3.values()), {N: f"Q {v[0]} / W {v[1]}" for N, v in b3.items()})
        blind = base_ok and all(v[0] <= 1 for v in b05.values()) and all(v[0] <= 1 for v in b3.values())
        dh = {N: mp_[N]["DH"]["Q"]["inertia"][2] for N in NS}
        rec("DH on the standard cosine span: kappa = baseline 0 (no information, first off-line zero is above the span's reach)", all(v == 0 for v in dh.values()), dh)
        hf = {N: json.load(open(os.path.join(d, f"hf_scan_N{N}.json"))) for N in NS}
        ocs = {N: sorted(hf[N], key=float) for N in NS}
        k = lambda N: min(hf[N], key=lambda x: abs(float(x) - 85.69934849))
        tgt = {N: (nneg(hf[N][k(N)]["DH"]), round(hf[N][k(N)]["DH"]["low3"][0], 3), nneg(hf[N][k(N)]["chi-4"])) for N in NS}
        rec("DH targeted span at 85.7: one negative square at N = 185, 463 with chi_-4 positive on the identical span", all(tgt[N][0] == 1 and tgt[N][2] == 0 for N in (185, 463)), {N: f"n- {v[0]}, lowest {v[1]}, chi_-4 n- {v[2]}" for N, v in tgt.items()})
        base_hf = all(nneg(hf[N][oc][f]) == 0 for N in NS for oc in hf[N] for f in ("chi-4", "L2_20", "zeta"))
        rec("specificity: baselines chi_-4, L(chi_-4)L(chi_5), zeta have no negative square at any centre 20..110, any N", base_hf, "hf_scan_N*.json")
        low = all(nneg(hf[N][oc]["DH"]) == 0 for N in NS for oc in hf[N] if float(oc) <= 80)
        rec("specificity: DH has no negative square for centres <= 80 (no off-line zero covered)", low, "hf_scan_N*.json")
        Z = json.load(open(os.path.join(d, "zeros_DH.json")))
        npair = len(Z["offline_right_halfplane"]); exc = Z["N_box_total"] - Z["N_line_total"]
        rec("box count: DH has exactly 2 off-line pairs below 130, N_box - N_line = 4", npair == 2 and abs(exc - 4) < 0.1, f"pairs {npair}, excess {exc}")
    except Exception as e:  # missing output or malformed json: no verdict
        rec("outputs readable", False, repr(e))
    ok = all(c[1] for c in chk)
    return ("positive" if ok else ("negative" if blind else "inconclusive")), chk

def sha256(p):
    h = hashlib.sha256()
    with open(p, "rb") as f:
        for b in iter(lambda: f.read(1 << 20), b""): h.update(b)
    return h.hexdigest()

def sage_version():
    try:
        import sage.version
        return "SageMath " + sage.version.version
    except Exception:
        return subprocess.run(["sage", "--version"], capture_output=True, text=True).stdout.strip() or "unknown"

def main():
    if "--verdict-only" in sys.argv:
        v, chk = verdict(sys.argv[sys.argv.index("--verdict-only") + 1])
        print("VERDICT:", v)
        for n, ok, dt in chk: print(("PASS " if ok else "FAIL ") + n + "  " + str(dt))
        return
    if "--dry-run" in sys.argv:
        for i, sc, a, env, out in stages(): print(i, sc, " ".join(a), env or "", ("> " + out) if out else "")
        return
    if os.path.exists(OUT):
        sys.exit(f"{OUT} exists: receipts are append-only; a rerun needs a new date")
    WORK = os.path.join(OUT, "_work"); os.makedirs(os.path.join(WORK, "logs"))
    t0 = time.time(); rows = []; load0 = os.getloadavg()
    env0 = dict(os.environ, PYTHONDONTWRITEBYTECODE="1")
    failed = None
    for (i, sc, args, env, out) in stages():
        t1 = time.time()
        if sc is None:
            shutil.copy(os.path.join(WORK, args[0]), os.path.join(WORK, args[1])); rows.append((i, "cp " + " ".join(args), 0.0, 0)); continue
        cmd = [sys.executable, os.path.join(PKG, sc)] + args
        logp = os.path.join(WORK, "logs", i + ".log")
        with open(logp, "w") as lf:
            r = subprocess.run(cmd, cwd=WORK, env={**env0, **env}, stdout=(open(os.path.join(WORK, out), "w") if out else lf), stderr=lf)
        rows.append((i, " ".join(["python", "dh_control/" + sc] + args) + ((" > " + out) if out else "") + ((" [" + " ".join(f"{k}={v}" for k, v in env.items()) + "]") if env else ""), time.time() - t1, r.returncode))
        print(f"{i}: rc={r.returncode} {time.time()-t1:.0f}s", flush=True)
        if r.returncode != 0: failed = i; break      # a failed stage stops the run; nothing is fixed forward
    v, chk = verdict(WORK) if not failed else ("inconclusive", [(f"stage {failed} failed", False, "see log.txt")])
    # move results out of the work folder; caches (*.pkl) and anything over 2 MB stay out of git, listed with sha256
    excluded = []
    for f in sorted(os.listdir(WORK)):
        p = os.path.join(WORK, f)
        if os.path.isfile(p):
            if f.endswith(".pkl") or os.path.getsize(p) > 2 * 1024 * 1024: excluded.append((f, os.path.getsize(p), sha256(p)))
            else: shutil.copy(p, os.path.join(OUT, f))
    with open(os.path.join(OUT, "log.txt"), "w") as lf:
        for f in sorted(os.listdir(os.path.join(WORK, "logs"))):
            lf.write(f"===== logs/{f} =====\n" + open(os.path.join(WORK, "logs", f)).read() + "\n")
    shutil.rmtree(WORK)
    commit = subprocess.run(["git", "rev-parse", "HEAD"], capture_output=True, text=True).stdout.strip()
    with open(os.path.join(OUT, "RUN.md"), "w") as f:
        f.write(f"# {NAME} -- {DATE}\n\n## Proposal\n- QUESTION: {QUESTION}\n- HYPOTHESIS: {HYPOTHESIS}\n- REFUTES: {REFUTES}\n"
                f"- NODES: {', '.join(NODES) if NODES else '(none)'}\n- REGISTER: {REGISTER}\n\n## Run\n"
                f"- command: `sage -python {sys.argv[0]} {' '.join(sys.argv[1:])}`\n- sage: {sage_version()} ; python {platform.python_version()}\n"
                f"- machine: {platform.platform()}, {os.cpu_count()} cpus, load average at start {load0}\n- repo commit: {commit}\n"
                f"- parameters: `{json.dumps(params)}`\n- wall time: {time.time()-t0:.1f} s\n- log: log.txt\n\n## Stages\n| stage | command | wall s | rc |\n|---|---|---|---|\n"
                + "".join(f"| {a} | `{b}` | {c:.0f} | {d} |\n" for a, b, c, d in rows)
                + "\n## Excluded from git (over 2 MB or cache)\n" + ("".join(f"- {n} ({s} bytes) sha256 {h}\n" for n, s, h in excluded) or "(none)\n"))
    with open(os.path.join(OUT, "results.json"), "w") as f:
        json.dump({"verdict": v, "checks": [{"check": a, "ok": b, "detail": str(c)} for a, b, c in chk]}, f, indent=1)
    with open(os.path.join(OUT, "RESULTS.md"), "w") as f:
        f.write(f"# {NAME} -- results ({DATE})\n\nVERDICT: {v}\n\n(set by verdict() in compute/sage/dh_control.py from the json outputs)\n\n| check | ok | detail |\n|---|---|---|\n")
        for a, b, c in chk: f.write(f"| {a} | {'yes' if b else 'NO'} | {c} |\n")
        for t in ("tables.md", "zero_tables.md", "hf_table.md"):
            if os.path.exists(os.path.join(OUT, t)): f.write(f"\n## {t}\n\n" + open(os.path.join(OUT, t)).read())
    print(f"receipt written to {OUT} (verdict: {v})")

if __name__ == "__main__":
    main()
