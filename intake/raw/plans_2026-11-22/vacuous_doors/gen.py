"""Write VacuousDoors.lean: one Lean refutation per false hypothesis form, and one `#hyp_refuted` check per door hypothesis.

Input: `intake/raw/plans_2026-11-22/alpo_digest/scratch/doors.json` (every door of dag/ROUTES.md section 2 with its
hypothesis lines) and `doors_vs_digest.tsv` beside it (the graders' notes, used only to find candidates). A candidate is
marked only if Lean checks both that the refuted statement is the door's own binder (`#hyp_refuted`, isDefEq against the
binder's type) and that the refutation holds; nothing here is a status by hand.
Usage, from the repository root: /usr/bin/python3 -I intake/raw/plans_2026-11-22/vacuous_doors/gen.py
"""
import csv, json, os, re

ROOT = os.path.abspath(os.path.join(os.path.dirname(os.path.abspath(__file__)), "../../../.."))
SRC = os.path.join(ROOT, "intake/raw/plans_2026-11-22/alpo_digest/scratch")
OUT = os.path.join(ROOT, "intake/raw/plans_2026-11-22/vacuous_doors/VacuousDoors.lean")

doors = {d["name"]: d for d in json.load(open(os.path.join(SRC, "doors.json")))}
mod = {}
for l in open(os.path.join(ROOT, "dag/routes.jsonl")):
    r = json.loads(l)
    if r["door"]:
        mod[r["name"]] = r["module"]


def ptype(h):
    s = h.strip()
    if not (s.startswith("(") and s.endswith(")")):
        return None
    return s[1:-1].split(" : ", 1)[1]


def norm(t):
    m = re.match(r"^∀ \((\w+) : (ℝ|ℕ|ℂ|ℝ → ℝ)\), (.*)$", t, re.S)
    if not m:
        return t
    v, T, b = m.groups()
    return f"∀ (x : {T}), " + re.sub(r"(?<![\w.])" + re.escape(v) + r"(?![\w₀-₉'])", "x", b)


# candidates: hypotheses that are a bound in one variable over all of R or N, and the graders' false-hypothesis flags
cand = set()
onevar = re.compile(r"^∀ \((\w+) : (ℝ|ℕ)\), (.*)$")
for n, d in doors.items():
    for i, h in enumerate(d["hyps"], 1):
        t = ptype(h)
        m = onevar.match(t) if t else None
        if m:
            rest = re.sub(r"\b" + re.escape(m.group(1)) + r"\b", "", m.group(3)).replace("Real.goldenRatio", "")
            if re.fullmatch(r"[\s\d\./<≤+\-*()↑^]*", rest):
                cand.add((n, i))
with open(os.path.join(SRC, "doors_vs_digest.tsv"), newline="") as f:
    for r in csv.DictReader(f, delimiter="\t", quoting=csv.QUOTE_NONE):
        if (re.search(r"\bfalse\b|vacuous|unsatisfiable|irreflex|D. < D.", r["note"], re.I)
                and not re.search(r"under RH|given RH|not false|Horn|adm", r["note"])
                and r["k"].isdigit() and int(r["k"]) > 0):
            cand.add((r["door"], int(r["k"])))

forms = {}  # normalized form -> (representative statement, [(door, k)])
for n, i in sorted(cand):
    t = ptype(doors[n]["hyps"][i - 1])
    forms.setdefault(norm(t), (t, []))[1].append((n, i))

ZPROOF = "simp only [RH.FoldOrbits.rungM]; norm_num [zeta_neg_two]"
SPECIAL = {  # normalized form -> proof term (Lean), for the forms that are not a plain numeric bound
    "∀ (x : ℝ), 1 < x ^ Real.goldenRatio":
        "fun h => by\n  have := h 0; rw [Real.zero_rpow Real.goldenRatio_pos.ne'] at this; norm_num at this",
    "∀ (x : ℝ), x ^ Real.goldenRatio ≤ x":
        "fun h => by\n  have h1 := h 4\n  have := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1:ℝ) < 4) Real.one_lt_goldenRatio\n"
        "  rw [Real.rpow_one] at this; linarith",
    "∀ (x : ℝ), Real.log x ≤ 0.337":
        "fun h => by\n  have h1 := h 2; have h2 := Real.log_two_gt_d9; norm_num at h1 h2; linarith",
    "∀ (x : ℝ), Real.log (x ^ Real.goldenRatio) ≤ 0.337":
        "fun h => by\n  have h1 := h (Real.exp 1); rw [Real.exp_one_rpow, Real.log_exp] at h1\n"
        "  have := Real.one_lt_goldenRatio; norm_num at h1; linarith",
    "∀ (x : ℕ), Real.log (↑x + 1) - Real.log ↑x < Real.log ↑x":
        "fun h => by\n  have h1 := h 1; norm_num at h1; have := Real.log_pos (by norm_num : (1:ℝ) < 2); linarith",
    "∀ (n : ℕ) (g : ℝ → ℝ), RH.Thesis.IsWindow (↑n + 1) g":
        "fun h => by\n  have := (h 0 (fun _ => 1)).support 1; norm_num at this",
    "∀ (n : ℕ) (g : ℝ → ℝ), RH.Thesis.IsWindow (↑(n - 1) + 1) g":
        "fun h => by\n  have := (h 0 (fun _ => 1)).support 1; norm_num at this",
    "∀ (n : ℕ) (g : ℝ → ℝ), RH.Thesis.IsWindow (↑n) g":
        "fun h => by\n  have := (h 0 (fun _ => 1)).support 1; norm_num at this",
    "∀ (n : ℕ) (g : ℝ → ℝ), RH.Connections.WidenShell.ShellWindow n g":
        "fun h => by\n  have h0 := h 0 (fun _ => 1); unfold RH.Connections.WidenShell.ShellWindow at h0\n"
        "  have := h0.1.support 1; norm_num at this",
    "∀ (n : ℕ) (g : ℝ → ℝ), RH.Connections.WidenShell.ShellWindow (n - 1) g":
        "fun h => by\n  have h0 := h 0 (fun _ => 1); unfold RH.Connections.WidenShell.ShellWindow at h0\n"
        "  have := h0.1.support 1; norm_num at this",
    "∀ (x : ℝ → ℝ), RH.LevinsonStep.IsBump 0 (Real.log 2) x":
        "fun h => by\n  have := (h (fun _ => 1)).support (-1) (Or.inl (by norm_num)); norm_num at this",
    "∀ (x : ℝ → ℝ), RH.OddPrimeTwo.IsOddWindow 2 x":
        "fun h => by\n  have := (h (fun _ => 1)).odd 0; norm_num at this",
    "∀ (D : ℝ) (n : ℕ), D ≠ 8 * ↑n + 12": "fun h => h 12 0 (by norm_num)",
    "∀ (D' : ℝ), D' < D'": "fun h => lt_irrefl _ (h 0)",
    "∀ (D t : ℝ), riemannZeta (↑D / 4 + ↑t * Complex.I) ≠ 0 ∧ riemannZeta (1 - ↑D / 4 + ↑t * Complex.I) ≠ 0":
        "fun h => (h (-8) 0).1 (by norm_num [zeta_neg_two])",
    "∀ (D D' : ℝ), D < D' → D' ≤ 4 + 1 → RH.FoldOrbits.RungDefinite D'":
        "fun h => by\n  have := h (-9) (-8) (by norm_num) (by norm_num)\n  unfold RH.FoldOrbits.RungDefinite at this\n"
        f"  exact this 0 (by {ZPROOF})",
    "∀ (D t : ℝ), RH.FoldOrbits.completedRung D (↑D / 4 + ↑t * Complex.I) ≠ 0":
        "fun h => h (-8) 0 (by simp only [RH.FoldOrbits.completedRung, RH.FoldOrbits.rungM]; norm_num [zeta_neg_two])",
    "∀ (D t : ℝ), RH.EisensteinPoint.eisL (↑D / 4) (1 / 2 + ↑t * Complex.I) ≠ 0":
        "fun h => h (-8) 0 (by simp only [RH.EisensteinPoint.eisL]; norm_num [zeta_neg_two])",
    "∀ (D T : ℝ), RH.FoldStepChase.RungDefiniteUpTo D T":
        "fun h => by\n  have := h (-8) 0\n  unfold RH.FoldStepChase.RungDefiniteUpTo at this\n"
        f"  exact this 0 (by norm_num) (by {ZPROOF})",
}
NOT_MARKED = {  # candidates left unmarked, with the reason (reported, not refuted)
    "∀ (x : ℂ), riemannZeta x = 0 → 1 / 2 < x.re → (x * (1 - x)).im = 0": "true under RH (no zero right of ½), not false",
    "∀ (x : ℝ → ℝ), RH.WeilParity.IsTest (RH.WeilParity.conv x x)": "false but not refuted here (needs a convolution without compact support)",
    "∀ (x : ℝ), RH.FoldOrbits.OrbitDefinite x": "not refuted here (needs zeros of ζ in the strip)",
    "∀ (x : ℂ), (Polynomial.aeval x) (RH.Hammer.JensenClosed.RH.Jensen.jensenPoly 3 0) = 0": "not refuted here (needs the Jensen polynomial nonzero)",
}


def numeric_proof(key, stmt):
    """A bound in one variable with numerals only: refute at 0 (a lower bound on the variable) or at 100 (an upper bound)."""
    m = re.match(r"^∀ \(([\w']+) : (ℝ|ℕ|ℂ)\), (.*)$", stmt)
    if not m:
        return None
    v, T, b = m.groups()
    word = r"(?<![\w'])" + re.escape(v) + r"(?![\w'])"
    if "goldenRatio" in b:
        mm = re.fullmatch(re.escape(v) + r" \^ Real\.goldenRatio ≤ ([\d /]+)", b)
        if mm:  # x ^ φ ≤ c with c < 4: refute at 4, since 4 ≤ 4 ^ φ
            return ("fun h => by\n  have h1 := h 4\n  have : (4:ℝ) ≤ 4 ^ Real.goldenRatio := by\n"
                    "    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 4) Real.one_lt_goldenRatio.le\n"
                    "  linarith")
        return None
    rest = re.sub(word, "", b.replace(f"{v}.re", v))
    if not re.fullmatch(r"[\s\d\./<≤+\-*()↑^]*", rest):
        return None
    lower = re.match(r"^[\s\d\./+\-*()^]*(<|≤) *\(?" + re.escape(v), b.replace(f"{v}.re", v)) is not None
    w = "0" if lower else "100"
    return f"fun h => absurd (h {w}) (by norm_num)"


lemmas, checks, skipped = [], [], []
for idx, (key, (stmt, uses)) in enumerate(sorted(forms.items(), key=lambda kv: (-len(kv[1][1]), kv[0])), 1):
    if key in NOT_MARKED:
        skipped.append((key, NOT_MARKED[key], uses))
        continue
    proof = SPECIAL.get(key) or numeric_proof(key, stmt)
    if proof is None:
        skipped.append((key, "no proof written", uses))
        continue
    name = f"f{idx:02d}"
    lemmas.append(f"/-- `{stmt}` is false, so a door taking it as a hypothesis applies to nothing and is on no route.\n"
                  f"Hypothesis of {len(uses)} door{'s' if len(uses) != 1 else ''}. -/\n"
                  f"theorem {name} : ¬ ({stmt}) := {proof}\n")
    for n, i in uses:
        checks.append((n, i, name))

imports = sorted({mod[n] for n, _, _ in checks})
L = ["import Mathlib"] + [f"import {m}" for m in imports] + ["", '''/-!
# Vacuous doors: door hypotheses that are false

Each `fNN` refutes one false hypothesis form, and each `#hyp_refuted D k fNN` checks in Lean that the `k`-th explicit
binder of the door `D` (counted as in `scripts/routes.lean`) has exactly the refuted type, by `isDefEq`; it logs
`VACUOUS D k fNN`. A door with a false hypothesis proves its conclusion from nothing and is on no route to the root.
`scripts/routes.py` marks these doors in `dag/ROUTES.md` from this file's output, `VacuousDoors.out`.
-/

open Lean Meta Elab Command in
/-- `#hyp_refuted D k T`: the `k`-th explicit binder of `D` has a type `P` with no free variables, and `T : ¬ P`. -/
elab "#hyp_refuted " d:ident k:num t:ident : command => liftTermElabM do
  let dn ← realizeGlobalConstNoOverloadWithInfo d
  let tn ← realizeGlobalConstNoOverloadWithInfo t
  let dc ← getConstInfo dn
  let tc ← getConstInfo tn
  forallTelescope dc.type fun xs _ => do
    let ex ← xs.filterM fun x => return (← x.fvarId!.getDecl).binderInfo.isExplicit
    let some x := ex[k.getNat - 1]? | throwError "{dn} has no explicit binder {k.getNat}"
    let P ← inferType x
    if P.hasFVar then throwError "binder {k.getNat} of {dn} depends on earlier binders: {P}"
    unless ← isDefEq tc.type (mkNot P) do
      throwError "{tn} : {tc.type}, but binder {k.getNat} of {dn} has type {P}"
    logInfo m!"VACUOUS {dn} {k.getNat} {tn}"

namespace RH.VacuousDoors

/-- `ζ(−2) = 0`, the first trivial zero: the point `D = −8`, `t = 0` refutes the rung forms below. -/
theorem zeta_neg_two : riemannZeta (-2) = 0 := by
  simpa using riemannZeta_neg_two_mul_nat_add_one 0
''']
L += lemmas
L += ["end RH.VacuousDoors", ""]
L += [f"#hyp_refuted {n} {i} RH.VacuousDoors.{nm}" for n, i, nm in checks]
L += [""] + [f"#print axioms RH.VacuousDoors.{l.split('theorem ')[1].split(' ')[0]}" for l in lemmas] + [""]
open(OUT, "w").write("\n".join(L))
print(f"forms {len(forms)}, refuted {len(lemmas)}, checks {len(checks)}, doors {len({n for n, _, _ in checks})}")
for key, why, uses in skipped:
    print("not marked:", key[:90], "|", why, "|", ", ".join(f"{n}[{i}]" for n, i in uses))
