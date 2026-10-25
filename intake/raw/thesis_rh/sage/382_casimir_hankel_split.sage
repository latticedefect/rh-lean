"""Casimir resolvent moments m_k at C0 split into pole, Gamma and prime pieces; Hankel determinants (2026-09-26).

R(C) = xi'/xi(s)/(2s-1) = -d/dC log xi(s(C)), s(C) = (1 + sqrt(1 - 4C))/2, and m_k = [t^k] R(C0 + t)
= -(k+1) [t^(k+1)] log xi(s(C0 + t)). log xi = log(1/2) + log(-C) - (s/2) log pi + lgamma(s/2) + log zeta(s).
Pieces: pole = log(-C); gamma = -(s/2) log pi + lgamma(s/2); prime = log zeta(s); nonprime = pole + gamma;
full = all. Ball arithmetic (arb power series). Hankel H_h = (m_{i+j}), h = 1..HMAX.
"""
from sage.all import ComplexBallField, RealBallField, matrix, pi, QQ
from pathlib import Path
import hashlib, json, time

PREC = int(8000)
HMAX = int(20)
NTERMS = 2 * HMAX + 1
C0S = (int(-20), int(-21))
PIECES = ("full", "pole", "gamma", "prime", "nonprime")

source = Path(__file__).resolve()
if source.name.endswith(".sage.py"):
    source = source.with_suffix("")
out = source.parent / "_out" / "382_casimir_hankel_split.jsonl"
out.parent.mkdir(exist_ok=True)
sha = hashlib.sha256(source.read_bytes()).hexdigest()
done = set()
if out.exists():
    for line in out.read_text().splitlines():
        r = json.loads(line)
        done.add((r["C0"], r["piece"], r.get("h")))

CB = ComplexBallField(PREC)
RB = RealBallField(PREC)
Pol = CB["t"]
t = Pol.gen()


def log_series(C0):
    s = (1 + (Pol(1 - 4 * C0) - 4 * t)._sqrt_series(NTERMS + 1)) / 2
    pole = (Pol(-C0) - t)._log_series(NTERMS + 1)
    gamma = -(s / 2) * CB(pi).log() + (s / 2)._lgamma_series(NTERMS + 1)
    prime = s._zeta_series(NTERMS + 1)._log_series(NTERMS + 1)
    pieces = {"pole": pole, "gamma": gamma, "prime": prime}
    pieces["nonprime"] = pole + gamma
    pieces["full"] = pole + gamma + prime
    return pieces


def moments(L):
    return [-(k + 1) * L[k + 1] for k in range(NTERMS - 1)]


def emit(row):
    row["source_sha256"] = sha
    with out.open("a") as fh:
        fh.write(json.dumps(row) + "\n")
        fh.flush()


for C0 in C0S:
    t0 = time.time()
    series = log_series(C0)
    for piece in PIECES:
        m = moments(series[piece])
        if (C0, piece, None) not in done:
            emit({"C0": C0, "piece": piece, "h": None, "prec": PREC,
                  "moments_mid": [x.real().mid().str(digits=40) for x in m[:12]],
                  "moments_rad": [float(x.real().rad()) for x in m[:12]],
                  "max_imag_rad": float(max(x.imag().abs().upper() for x in m))})
        for h in range(1, HMAX + 1):
            if (C0, piece, h) in done:
                continue
            H = matrix(CB, h, h, lambda i, j: m[i + j])
            d = H.det()
            dr = d.real()
            sign = int(1 if dr > 0 else (-1 if dr < 0 else 0))
            log10 = float((dr.abs().mid().log(10))) if dr.mid() != 0 else None
            emit({"C0": C0, "piece": piece, "h": h, "prec": PREC,
                  "det_mid": dr.mid().str(digits=30), "det_rad": dr.rad().str(digits=5),
                  "certified_sign": sign, "log10_abs_det": log10,
                  "imag_abs_upper": d.imag().abs().upper().str(digits=5)})
        print(C0, piece, "done", round(time.time() - t0, 1), "s", flush=True)
