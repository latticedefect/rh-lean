"""Brute-force Lean bot: for every `sorry` token (outside comments/strings) in the given files, try a tactic
battery in place of that one sorry, compile with `lake env lean`, and keep the first variant Lean accepts with
that sorry gone. Originals are never modified; successes are written to OUT/<file> plus a JSON report."""
import os, re, sys, json, subprocess, concurrent.futures as cf, tempfile, time, pathlib

PROJ, OUT, FILES = (sys.argv[1], sys.argv[2], sys.argv[3:]) if len(sys.argv) > 2 else (".", "out", [])
TIMEOUT = int(os.environ.get("BOT_TIMEOUT", "600")); JOBS = int(os.environ.get("BOT_JOBS", "6"))
BATTERY = ["omega", "decide", "norm_num", "simp", "simp_all", "ring", "field_simp", "positivity",
           "linarith", "nlinarith", "aesop", "grind", "exact?", "apply?; done"]
TAC = "first " + " ".join(f"| ({t}; done)" if not t.endswith("done") else f"| ({t})" for t in BATTERY)

def sorry_spans(src):
    """Byte spans of `sorry` tokens that are code (skip -- comments, /- -/ comments incl. nested, strings)."""
    spans, i, n, depth = [], 0, len(src), 0
    while i < n:
        if depth == 0 and src.startswith("--", i):
            j = src.find("\n", i); i = n if j < 0 else j; continue
        if src.startswith("/-", i): depth += 1; i += 2; continue
        if depth > 0 and src.startswith("-/", i): depth -= 1; i += 2; continue
        if depth > 0: i += 1; continue
        if src[i] == '"':
            j = i + 1
            while j < n and src[j] != '"':
                j += 2 if src[j] == "\\" else 1
            i = j + 1; continue
        m = re.match(r"\bsorry\b", src[i:i+6]) if (i == 0 or not (src[i-1].isalnum() or src[i-1] in "_.'")) else None
        if m and not (i + 5 < n and (src[i+5].isalnum() or src[i+5] in "_'")):
            spans.append(i); i += 5; continue
        i += 1
    return spans

def is_term_position(src, i):
    """`:= sorry` or `(sorry)` etc.: term position -> wrap in `by`."""
    k = i - 1
    while k >= 0 and src[k] in " \t\n": k -= 1
    return src[k-1:k+1] == ":=" or src[k] in "(,⟨"

def compile_variant(path, text):
    d = pathlib.Path(os.environ.get("BOT_TMP", "/tmp")); d.mkdir(parents=True, exist_ok=True)
    tmp = d / (pathlib.Path(path).stem + f"__bot{os.getpid()}_{time.time_ns()}.lean")
    tmp.write_text(text)
    try:
        r = subprocess.run(["lake", "env", "lean", str(tmp)], cwd=PROJ, capture_output=True, text=True, timeout=TIMEOUT)
        out = r.stdout + r.stderr
    except subprocess.TimeoutExpired:
        out = "TIMEOUT"
    finally:
        tmp.unlink(missing_ok=True)
    return out

def errors(out):
    return [l for l in out.splitlines() if ": error" in l or l == "TIMEOUT"]

def attempt(path, src, idx, spans):
    i = spans[idx]
    rep = f"(by {TAC})" if is_term_position(src, i) else TAC
    text = src[:i] + rep + src[i+5:]
    out = compile_variant(path, text)
    errs = errors(out)
    line = src[:i].count("\n") + 1
    return {"file": path, "line": line, "term": is_term_position(src, i), "closed": not errs,
            "errors": errs[:3], "suggestions": [l for l in out.splitlines() if "Try this" in l][:3], "text": text if not errs else None}

def main():
    os.makedirs(OUT, exist_ok=True)
    report, jobs = [], []
    with cf.ThreadPoolExecutor(max_workers=JOBS) as ex:
        for f in FILES:
            src = open(os.path.join(PROJ, f)).read()
            sp = sorry_spans(src)
            for k in range(len(sp)):
                jobs.append(ex.submit(attempt, f, src, k, sp))
        for fut in cf.as_completed(jobs):
            r = fut.result(); report.append({k: v for k, v in r.items() if k != "text"})
            status = "CLOSED" if r["closed"] else "open"
            print(f"{status:6s} {r['file']}:{r['line']}  {(r['errors'] or [''])[0][:160]}", flush=True)
            if r["closed"]:
                outp = os.path.join(OUT, r["file"].replace("/", "__") + f"__L{r['line']}.lean")
                open(outp, "w").write(r["text"])
    json.dump(sorted(report, key=lambda r: (r["file"], r["line"])), open(os.path.join(OUT, "report.json"), "w"), indent=1)
    print(f"\n{sum(r['closed'] for r in report)} closed of {len(report)} sorry sites")

if __name__ == "__main__":
    main()
