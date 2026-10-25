"""Run heavy Sage/PARI/Python jobs under Tom's memory rule (2026-09-26):
at most 2 workers capped at 6 GB each; a job killed at 6 GB reruns alone at 12 GB.

The cap is enforced by summing the physical footprint (top MEM) over each job's whole process tree (sage -> python -> gp)
once a second and SIGKILLing the tree when it crosses the cap. Children stay in this process's
group, so if the runner dies they die with it and nothing runs uncapped.

Usage:  python3 run_capped.py --cwd DIR --record OUT.jsonl --log-prefix PREFIX -- CMD... {}  ARG1 ARG2 ...
The literal `{}` in CMD is replaced by each ARG (one job per ARG). Each job's outcome and peak RSS
is appended to --record as one JSON line.
"""
import argparse, json, os, re, signal, subprocess, sys, time
from pathlib import Path

GB = 1024 ** 3
running = {}


UNIT = {"B": 1, "K": 1024, "M": 1024 ** 2, "G": 1024 ** 3, "T": 1024 ** 4}


def tree_rss(root):
    """Physical footprint (top's MEM, includes compressed pages) summed over the process tree.
    ps RSS undercounts on macOS: gp showed 1.82 GB RSS against a 4.74 GB footprint (2026-09-26)."""
    out = subprocess.run(["top", "-l", "1", "-stats", "pid,ppid,mem"], capture_output=True, text=True).stdout
    kids, rss = {}, {}
    for row in out.splitlines():
        parts = row.split()
        if len(parts) != 3 or not (parts[0].isdigit() and parts[1].isdigit()):
            continue
        m = re.match(r"^([\d.]+)([BKMGT])", parts[2])
        if not m:
            continue
        pid, ppid = int(parts[0]), int(parts[1])
        kids.setdefault(ppid, []).append(pid)
        rss[pid] = float(m.group(1)) * UNIT[m.group(2)]
    stack, pids = [root], []
    while stack:
        p = stack.pop()
        pids.append(p)
        stack.extend(kids.get(p, []))
    return sum(rss.get(p, 0) for p in pids), pids


def kill_tree(root):
    _, pids = tree_rss(root)
    for p in reversed(pids):
        try:
            os.kill(p, signal.SIGKILL)
        except ProcessLookupError:
            pass


def kill_all(*_):
    for job in running.values():
        kill_tree(job["proc"].pid)
    sys.exit(1)


def start(arg, cap_gb, a):
    log = open(Path(a.cwd) / f"{a.log_prefix}{arg}.log", "w")
    cmd = [c.replace("{}", arg) for c in a.cmd]
    proc = subprocess.Popen(cmd, cwd=a.cwd, stdout=log, stderr=subprocess.STDOUT, stdin=subprocess.DEVNULL)
    running[arg] = {"proc": proc, "start": time.time(), "peak": 0, "cap": cap_gb, "killed": False}
    print(f"start {arg} cap={cap_gb}GB pid={proc.pid}", flush=True)


def run(queue, lanes, cap_gb, a):
    retry = []
    while queue or running:
        while queue and len(running) < lanes:
            start(queue.pop(0), cap_gb, a)
        time.sleep(1)
        for arg in list(running):
            job = running[arg]
            rss, _ = tree_rss(job["proc"].pid)
            job["peak"] = max(job["peak"], rss)
            if rss > job["cap"] * GB:
                kill_tree(job["proc"].pid)
                job["killed"] = True
            if job["proc"].poll() is not None or job["killed"]:
                job["proc"].wait()
                row = {"arg": arg, "cap_gb": job["cap"], "status": "killed_at_cap" if job["killed"] else "exited",
                       "returncode": job["proc"].returncode, "peak_rss_gb": round(job["peak"] / GB, 3),
                       "secs": round(time.time() - job["start"], 1)}
                with open(a.record, "a") as fh:
                    fh.write(json.dumps(row) + "\n"); fh.flush()
                print(json.dumps(row), flush=True)
                if job["killed"]:
                    retry.append(arg)
                del running[arg]
    return retry


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("--cwd", required=True)
    p.add_argument("--record", required=True)
    p.add_argument("--log-prefix", default="job_")
    p.add_argument("--lanes", type=int, default=2, choices=(1, 2))
    p.add_argument("--cap-gb", type=int, default=6, choices=(4, 6))
    p.add_argument("rest", nargs=argparse.REMAINDER)
    a = p.parse_args()
    if "--" not in a.rest:
        raise SystemExit("usage: ... -- CMD... {} ARG1 ARG2 ...")
    i = a.rest.index("--")
    tail = a.rest[i + 1:]
    j = max(k for k, c in enumerate(tail) if "{}" in c)
    a.cmd, args = tail[:j + 1], tail[j + 1:]
    for s in (signal.SIGTERM, signal.SIGHUP, signal.SIGINT):
        signal.signal(s, kill_all)
    retry = run(list(args), a.lanes, a.cap_gb, a)
    for arg in retry:
        run([arg], 1, 12, a)
