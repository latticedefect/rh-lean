#!/usr/bin/python3 -I
"""connections_scan.py -- hidden-connection scanner for the rh-lean corpus (Phase 1: Lean SOURCE text only).

Runs NO Lean process.  Standard library only.  Writes under --out (default
intake/raw/plans_2026-11-03/scan/):

  index.jsonl.gz       every theorem/lemma/def/abbrev/structure/class/inductive/axiom: file, line, qualified name,
                       kind, area, signature, docstring, identifier set
  similar_pairs.md     top cross-module pairs by IDF-weighted Jaccard over identifier sets
  feeds.md             per open hypothesis: top candidate feeders (theorems whose CONCLUSION matches it)
  heatmap.md           area x area connection density, and the 20 most hidden pairs
  matrix.json          the full area x area matrix, imports, mentions
  SUMMARY.txt          corpus size and timing

Usage (from the repository root):
  /usr/bin/python3 -I scripts/connections_scan.py [--out DIR] [--topk N]

Definitions
  module  = one .lean file.
  area    = the coarse unit of the reports.  A Definitions/Theorems/Vendor file generated from an intake file
            ("VENDORED from intake/raw/plans_X/dir/..." or "GENERATED ... from intake/raw/plans_X/dir/...")
            has the area of its source (X/dir), so a promoted copy and its intake original share an area and are
            never reported as a "connection".  Other files: P2M:<first token>, FLT:<first token>, Thm:<family>.
  pair    = two declarations in different files AND different areas.

Corpus (see CORPUS below): Definitions/, Theorems/, Vendor/ (P2M and FLT Theorems+Definitions; their Sol/ proofs and the
sphere_packing_mathinc variant, `upstream*`, `check`, `scripts` copies are skipped), intake/raw/plans_2026-10-3* and
plans_2026-11-0* (Lean files only; prove2me_fetch and research scratchpads are not under those folders).
"""
import gzip
import json
import math
import os
import re
import sys
import time
from collections import Counter, defaultdict

ROOT = os.getcwd()

# ----------------------------------------------------------------------------------------------------------------
# 1. corpus discovery
# ----------------------------------------------------------------------------------------------------------------
SKIP_DIR_NAMES = {"Sol", "upstream", "check", "scripts", ".lake", "build", "sphere_packing_mathinc"}


def skip_dir(d):
    return d in SKIP_DIR_NAMES or d.startswith("upstream_prev") or d.startswith("work_") or d.startswith(".")


def discover():
    out = []
    tops = ["Definitions", "Theorems", "Vendor"]
    intake = os.path.join(ROOT, "intake", "raw")
    for d in sorted(os.listdir(intake)):
        if re.match(r"plans_2026-(10-3\d|11-0\d)$", d):
            tops.append(os.path.join("intake", "raw", d))
    for top in tops:
        base = os.path.join(ROOT, top)
        for dp, dns, fns in os.walk(base):
            dns[:] = sorted(x for x in dns if not skip_dir(x))
            for fn in sorted(fns):
                if fn.endswith(".lean"):
                    out.append(os.path.relpath(os.path.join(dp, fn), ROOT))
    return out


# ----------------------------------------------------------------------------------------------------------------
# 2. comment stripping (keeps line structure; captures docstrings)
# ----------------------------------------------------------------------------------------------------------------
TOK0 = re.compile(r'/--|/-!|/-|--[^\n]*|"(?:\\.|[^"\\\n])*"')   # at depth 0: openers, line comments, string literals
TOK1 = re.compile(r'/--|/-!|/-|-/')                                # inside a block comment: only nesting matters
OPENERS = ("/--", "/-!", "/-")


def strip_comments(src):
    """Return (code, docs).  code has comments replaced by spaces (newlines kept).  docs = [(end_offset, text)]."""
    out = []
    docs = []
    pos = 0
    i = 0
    depth = 0
    cstart = 0
    start_doc = None
    n = len(src)
    while i < n:
        if depth == 0:
            m = TOK0.search(src, i)
            if not m:
                break
            t = m.group(0)
            s, e = m.span()
            if t in OPENERS:
                out.append(src[pos:s])
                depth = 1
                cstart = s
                start_doc = t
                i = e
            elif t.startswith("--"):
                out.append(src[pos:s])
                out.append(" " * (e - s))
                pos = i = e
            else:
                i = e
        else:
            m = TOK1.search(src, i)
            if not m:
                # unterminated block comment: blank the rest
                out.append(re.sub(r"[^\n]", " ", src[cstart:]))
                pos = n
                i = n
                break
            t = m.group(0)
            s, e = m.span()
            if t in OPENERS:
                depth += 1
            else:
                depth -= 1
                if depth == 0:
                    text = src[cstart:e]
                    out.append(re.sub(r"[^\n]", " ", text))
                    if start_doc == "/--":
                        docs.append((e, text[3:-2].strip()))
                    pos = e
            i = e
    out.append(src[pos:])
    return "".join(out), docs


# ----------------------------------------------------------------------------------------------------------------
# 3. declaration parsing
# ----------------------------------------------------------------------------------------------------------------
DECL = re.compile(
    r"^[ \t]*((?:@\[[^\]\n]*\][ \t]*\n?[ \t]*)*)"
    r"((?:(?:private|protected|noncomputable|unsafe|partial|nonrec)[ \t]+)*)"
    r"(theorem|lemma|def|abbrev|structure|class|inductive|axiom|opaque)[ \t]+"
    r"([^\s(\[{:⦃]+)",
    re.M,
)
NS = re.compile(r"^[ \t]*(?:noncomputable[ \t]+)?(namespace|section|end)\b[ \t]*([^\s]*)", re.M)
IMPORT = re.compile(r"^import[ \t]+([A-Za-z0-9_.']+)", re.M)
OPEN_DEPTH = "([{⟨⦃"
CLOSE_DEPTH = ")]}⟩⦄"


def find_stmt_end(code, i, limit=6000):
    """Index of the first depth-0 ':=' (or ' where' / '|' at depth 0 after a newline) from i."""
    depth = 0
    n = len(code)
    j = i
    end = min(n, i + limit)
    while j < end:
        c = code[j]
        if c in OPEN_DEPTH:
            depth += 1
        elif c in CLOSE_DEPTH:
            depth = max(0, depth - 1)
        elif depth == 0:
            if c == ":" and code[j + 1:j + 2] == "=":
                return j, ":="
            if c == "w" and code.startswith("where", j) and (j == 0 or not (code[j - 1].isalnum() or code[j - 1] == "_")) \
                    and not (code[j + 5:j + 6].isalnum() or code[j + 5:j + 6] == "_"):
                return j, "where"
            if c == "\n":
                # a new top-level command (column-0 token) ends a declaration without a body (e.g. axiom)
                nxt = code[j + 1:j + 2]
                if nxt and not nxt.isspace() and j > i:
                    return j, "eol"
        j += 1
    return end, "cap"


def body_after(code, j, marker, cap):
    """Text after the marker up to the next column-0 line, capped."""
    k = j + (2 if marker == ":=" else 5 if marker == "where" else 0)
    end = min(len(code), k + cap)
    m = re.compile(r"\n(?=\S)").search(code, k, end)
    return code[k:(m.start() if m else end)]


def parse_file(rel, src):
    code, docs = strip_comments(src)
    lines_off = [0]
    for m in re.finditer(r"\n", code):
        lines_off.append(m.end())

    def lineno(off):
        lo, hi = 0, len(lines_off) - 1
        while lo < hi:
            mid = (lo + hi + 1) // 2
            if lines_off[mid] <= off:
                lo = mid
            else:
                hi = mid - 1
        return lo + 1

    imports = IMPORT.findall(code)
    # namespace events by offset
    events = [(m.start(), m.group(1), m.group(2)) for m in NS.finditer(code)]
    decls = []
    ev_i = 0
    stack = []  # list of (kind, name)
    di = 0
    # build ordered merge of events and decl matches
    dmatches = list(DECL.finditer(code))
    docs_sorted = sorted(docs)
    doc_ptr = 0

    def current_ns():
        parts = []
        for k, nm in stack:
            if k == "namespace" and nm:
                parts.append(nm)
        return ".".join(parts)

    for dm in dmatches:
        while ev_i < len(events) and events[ev_i][0] < dm.start():
            _, k, nm = events[ev_i]
            if k == "namespace":
                stack.append(("namespace", nm))
            elif k == "section":
                stack.append(("section", nm))
            else:  # end
                if stack:
                    stack.pop()
            ev_i += 1
        mods = dm.group(2) or ""
        kind = dm.group(3)
        name = dm.group(4).rstrip(",;")
        if name in ("where", "extends"):
            continue
        ns = current_ns()
        if name.startswith("_root_."):
            qual = name[len("_root_."):]
        elif "private" in mods:
            qual = (ns + "." if ns else "") + name
        else:
            qual = (ns + "." if ns else "") + name
        sig_start = dm.end()
        endpos, marker = find_stmt_end(code, sig_start)
        sig = code[sig_start:endpos]
        extra = ""
        raw = ""
        if kind in ("structure", "class", "inductive"):
            extra = body_after(code, endpos, "where" if marker == "where" else ":=", 6000)
            if marker not in ("where", ":="):
                extra = ""
            raw = extra
        elif kind in ("def", "abbrev") and marker == ":=":
            extra = body_after(code, endpos, ":=", 1200)
            if re.match(r"\s*by\b", extra):
                extra = ""
        # docstring: last doc ending before the decl start, with only attrs/modifiers between
        doc = ""
        while doc_ptr < len(docs_sorted) and docs_sorted[doc_ptr][0] <= dm.start():
            doc_ptr += 1
        if doc_ptr > 0:
            e, text = docs_sorted[doc_ptr - 1]
            gap = code[e:dm.start()]
            if gap.strip() == "":
                doc = text
        line = lineno(dm.start(1) if dm.group(1) or dm.group(2) else dm.start(3))
        decl_line = lineno(dm.start(3))
        decls.append({
            "file": rel, "line": decl_line, "kind": kind, "name": qual, "short": name.split(".")[-1],
            "sig": re.sub(r"\s+", " ", sig).strip(), "body": re.sub(r"\s+", " ", extra).strip(), "doc": re.sub(r"\s+", " ", doc),
            "ns": ns, "attr": (dm.group(1) or "").strip(), "raw": raw,
        })
    return decls, imports


# ----------------------------------------------------------------------------------------------------------------
# 4. areas and module names
# ----------------------------------------------------------------------------------------------------------------
SRC_HDR = re.compile(r"intake/raw/(plans_[0-9-]+)/([A-Za-z0-9_.\-]+)")


def short_plan(p):
    return p.replace("plans_2026-", "")


# Areas that are one body of work in several copies (the same library ported/vendored at different times): merged.
ALIAS = {
    "11-01/packing": "sphere_packing*", "11-01/packing_mine": "sphere_packing*", "11-02/sphere_packing": "sphere_packing*",
    "P2M:SpherePacking": "sphere_packing*", "P2M:SchwartzMap": "sphere_packing*", "FLT:SpherePacking": "sphere_packing*",
}


def area_of(rel, head):
    a = _area_of(rel, head)
    return ALIAS.get(a, a)


def _area_of(rel, head):
    parts = rel.split(os.sep)
    if parts[0] == "intake":
        plan = parts[2]
        if len(parts) > 4:
            return short_plan(plan) + "/" + parts[3]
        return short_plan(plan)
    m = SRC_HDR.search(head)
    if m and parts[0] in ("Definitions", "Theorems", "Vendor", "Solutions"):
        d = m.group(2)
        if d.endswith(".lean"):
            return short_plan(m.group(1))
        return short_plan(m.group(1)) + "/" + d
    stem = os.path.basename(rel)[:-5]
    stem = re.sub(r"^(Thm|Def)_", "", stem)
    toks = stem.split("_")
    if parts[0] == "Vendor" and len(parts) > 1 and parts[1] in ("P2M", "FLT"):
        return parts[1] + ":" + toks[0]
    if parts[0] in ("Theorems", "Definitions"):
        return "core:" + "_".join(toks[:2] if toks[0] == "RH" else toks[:1])
    if parts[0] == "Vendor":
        return "Vendor:" + parts[1] + "/" + stem
    return parts[0] + ":" + stem


def module_name(rel):
    p = rel[:-5].split(os.sep)
    return ".".join(p)


BULK_PREFIX = ("P2M:", "FLT:")


def is_bulk(area):
    return area.startswith(BULK_PREFIX) or area == "sphere_packing*"


# ----------------------------------------------------------------------------------------------------------------
# 5. identifiers
# ----------------------------------------------------------------------------------------------------------------
# Lean identifier: letters (incl. greek/ unicode letters), digits, _, ', !, ?, subscripts; dotted.
ID_CH = r"[A-Za-z_Ͱ-Ͽἀ-῿℀-⅏\U0001D400-\U0001D7FF][A-Za-z0-9_'Ͱ-Ͽἀ-῿₀-ₜ℀-⅏\U0001D400-\U0001D7FF!?]*"
IDENT = re.compile(ID_CH + r"(?:\." + ID_CH + r")*")
SYMS = "∑∏∫∮‖⟪∣≡⊓⊔⨆⨅⋆∘†⁻∂∇⊗⊕⊥⟂⌊⌈∞≅≃"
SYM_RE = re.compile("[" + SYMS + "]")
BINDER_GROUP = re.compile(r"[(\[{⦃]([^()\[\]{}⦃⦄:]*?)\s*:")
QUANT = re.compile(r"(?:∀|∃!?|∃|fun|λ|∑|∏|∫|∮|⨆|⨅|⋃|⋂|Finset\.sum|Σ|Π)\s*([^,:=⇒→∈↦<>≤≥]*?)(?=\s*(?:[,:∈↦⇒]|=>|→|in\b))")
KEYWORDS = set("""fun at with if then else let have by from in where Type Prop Sort theorem lemma def structure class instance
open section namespace end variable universe import fun show this match do return unfold using only generalizing
true false and or not iff sorry Nonempty some none""".split()) - {"true", "false", "Nonempty"}
KEYWORDS |= {"fun", "at", "with", "if", "then", "else", "let", "have", "by", "from", "in", "where", "Type", "Prop", "Sort",
             "show", "this", "match", "do", "using", "only", "universe", "variable"}

# Ubiquitous identifiers: carry no connection signal even if IDF would not catch them.
STOP = set("""ℝ ℂ ℕ ℤ ℚ Real.pi π Finset.sum Finset.prod Finset.range Set Finset Nat Int Real Complex Type Prop
Real.exp Real.log exp log re im cast abs norm sqrt Fin List Bool Option Prod Sum id fst snd val symm
Eq Ne LT LE HAdd HMul HSub HDiv Nat.cast Int.cast OfNat Membership Nonempty
le lt eq ne zero one add mul sub neg inv pow div mem univ pi sum prod tsum
exact rintro simp intro intros apply refine rfl rw constructor obtain norm_num linarith positivity omega decide trivial
simpa calc fun_prop gcongr nlinarith field_simp ring ring_nf use exists_intro cases rcases induction elim
Function Nat.succ succ""".split())


def last_key(tok, locals_):
    """Canonical key of an identifier token, or None if it is a bound variable / keyword / too short."""
    comps = tok.split(".")
    if comps[0] in locals_:
        # field access on a local: x.re, h.1, R.toFun  -> the field names
        rest = [c for c in comps[1:] if c and not c.isdigit()]
        if not rest:
            return None
        k = rest[-1]
    else:
        k = comps[-1]
    k = k.rstrip("'!?") if len(k) > 3 else k
    if k in KEYWORDS or k in STOP or len(k) <= 2 and not k[0].isupper():
        return None
    if len(k) == 1:
        return None
    return k


def binder_locals(text):
    loc = set()
    for m in BINDER_GROUP.finditer(text):
        for t in m.group(1).split():
            if IDENT.fullmatch(t):
                loc.add(t)
    for m in QUANT.finditer(text):
        for t in re.split(r"[\s()⟨⟩,]+", m.group(1)):
            if t and IDENT.fullmatch(t) and "." not in t:
                loc.add(t)
    return loc


def idents_of(text):
    """Set of identifier keys in text (bound variables removed), plus operator symbols."""
    loc = binder_locals(text)
    keys = set()
    for m in IDENT.finditer(text):
        k = last_key(m.group(0), loc)
        if k:
            keys.add(k)
    for ch in set(SYM_RE.findall(text)):
        keys.add(ch)
    return keys


# ----------------------------------------------------------------------------------------------------------------
# 6. conclusion extraction
# ----------------------------------------------------------------------------------------------------------------
def top_level_split(sig, has_binders=True):
    """Return the conclusion: text after the last depth-0 ':' that ends the binder list, then after the last depth-0 '->' / '→'."""
    depth = 0
    last_colon = -1
    i = 0
    n = len(sig)
    while has_binders and i < n:
        c = sig[i]
        if c in OPEN_DEPTH:
            depth += 1
        elif c in CLOSE_DEPTH:
            depth = max(0, depth - 1)
        elif depth == 0 and c == ":" and sig[i + 1:i + 2] != "=":
            last_colon = i
            break  # first depth-0 colon = start of the type
        i += 1
    concl = sig[last_colon + 1:] if last_colon >= 0 else sig
    # split on top-level arrows / foralls (a leading '∀ ..., ' is peeled; '∃ ..., ' is kept as the head)
    depth = 0
    cut = 0
    i = 0
    n = len(concl)
    while i < n:
        c = concl[i]
        if c in OPEN_DEPTH:
            depth += 1
        elif c in CLOSE_DEPTH:
            depth = max(0, depth - 1)
        elif depth == 0:
            if c == "→" and concl[i + 1:i + 2] not in ("+", "*", "ₗ", "ₐ", "ₙ", "ᵢ", "ₛ", "ₗᵢ", "o", "ˡ", "ᵃ"):
                cut = i + 1
            elif c == "-" and concl[i + 1:i + 2] == ">":
                cut = i + 2
            elif c == "," and concl[cut:].lstrip().startswith(("∀", "Π", "fun", "λ")):
                cut = i + 1
        i += 1
    return concl[cut:].strip()


HEAD_RE = re.compile(r"[\(\s¬]*([A-Za-z_Ͱ-Ͽ][\w.'Ͱ-Ͽ]*|[∑∫‖⟪∣])")


def head_symbol(concl):
    """First non-variable symbol of the conclusion; for relations (a = b, a ≤ b) the relation plus left-hand head."""
    s = concl.strip()
    m = re.search(r"(≤|≥|<|>|=|≠|↔|∣|≡|∈|⊆)", s)
    rel = m.group(1) if m else ""
    m2 = HEAD_RE.match(s)
    h = m2.group(1) if m2 else ""
    return h.split(".")[-1], rel


# ----------------------------------------------------------------------------------------------------------------
# 7. main pipeline
# ----------------------------------------------------------------------------------------------------------------
def load_corpus(files):
    decls = []
    mod_info = {}
    for rel in files:
        try:
            with open(os.path.join(ROOT, rel), encoding="utf-8", errors="replace") as f:
                src = f.read()
        except OSError:
            continue
        head = src[:1500]
        area = area_of(rel, head)
        ds, imps = parse_file(rel, src)
        mod_info[rel] = {"area": area, "module": module_name(rel), "imports": imps, "n": len(ds), "bytes": len(src)}
        for d in ds:
            d["area"] = area
            decls.append(d)
    return decls, mod_info




# ----------------------------------------------------------------------------------------------------------------
# 8. per-declaration features
# ----------------------------------------------------------------------------------------------------------------
THM_KINDS = ("theorem", "lemma")
BACKTICK = re.compile(r"`([^`\n]{2,60})`")


def doc_ids(doc):
    keys = set()
    for m in BACKTICK.finditer(doc):
        for tok in IDENT.findall(m.group(1)):
            k = last_key(tok, set())
            if k and len(k) >= 4:
                keys.add(k)
    return keys


def strip_vendored(short):
    return re.sub(r"_vendored$", "", short)


def featurize(decls):
    for d in decls:
        text = d["sig"] + " " + d["body"]
        ids = idents_of(text) | doc_ids(d["doc"])
        d["ids"] = ids
        d["base"] = strip_vendored(d["short"])
        if d["kind"] in THM_KINDS:
            c = top_level_split(d["sig"])
            d["concl"] = c
            d["cids"] = idents_of(c)
            d["head"], d["rel"] = head_symbol(c)
        else:
            d["concl"] = ""
            d["cids"] = set()
            d["head"], d["rel"] = "", ""


def tier(d):
    """Preference when several copies of a declaration exist: live modules first, the intake original last."""
    f = d["file"]
    if f.startswith("Theorems/"):
        return 0
    if f.startswith("Vendor/Nov") or f.startswith("Vendor/Oct"):
        return 1
    if f.startswith("Definitions/"):
        return 2
    return 3


def where(d):
    return f"{d['file']}:{d['line']}"


def short_file(f):
    f = f.replace("intake/raw/plans_2026-", "i:")
    return f


# ----------------------------------------------------------------------------------------------------------------
# 9. similarity
# ----------------------------------------------------------------------------------------------------------------
CAP = 120        # tokens with more declarations than this are too common to generate candidates
WMIN = 9.0       # minimum shared weight over rare tokens for a candidate
JMIN = 0.12
DUPJ = 0.9       # J at or above this: the same statement under another name (reported apart, not a "connection")
SAT = 18.0       # shared weight at which the confidence factor saturates


def build_idf(decls):
    elig = [i for i, d in enumerate(decls) if len(d["ids"]) >= 3]
    df = Counter()
    for i in elig:
        df.update(decls[i]["ids"])
    n = len(elig)
    w = {t: math.log(n / c) for t, c in df.items()}
    return elig, df, w


def score_pairs(decls, elig, df, w):
    inv = defaultdict(list)
    for i in elig:
        for t in decls[i]["ids"]:
            if 2 <= df[t] <= CAP:
                inv[t].append(i)
    wsum = {i: math.fsum(w[t] for t in decls[i]["ids"]) for i in elig}
    pairs = []
    for i in elig:
        di = decls[i]
        acc = defaultdict(float)
        cnt = defaultdict(int)
        ai = di["area"]
        for t in di["ids"]:
            lst = inv.get(t)
            if not lst:
                continue
            wt = w[t]
            for j in lst:
                if j > i and decls[j]["area"] != ai and decls[j]["file"] != di["file"]:
                    acc[j] += wt
                    cnt[j] += 1
        for j, sw in acc.items():
            if sw < WMIN or cnt[j] < 2:
                continue
            dj = decls[j]
            shared = di["ids"] & dj["ids"]
            sall = math.fsum(w[t] for t in shared)
            union = wsum[i] + wsum[j] - sall
            if union <= 0:
                continue
            jac = sall / union
            if jac < JMIN:
                continue
            conf = min(1.0, sall / SAT)
            pairs.append((jac * conf, jac, i, j, sall))
    return pairs


# ----------------------------------------------------------------------------------------------------------------
# 10. imports, references, mentions
# ----------------------------------------------------------------------------------------------------------------
def import_graph(mod_info):
    by_mod = {m["module"]: rel for rel, m in mod_info.items()}
    # Solutions are not parsed for declarations; read only their imports so reachability passes through them.
    sol = os.path.join(ROOT, "Solutions")
    if os.path.isdir(sol):
        for fn in sorted(os.listdir(sol)):
            if fn.endswith(".lean"):
                rel = os.path.join("Solutions", fn)
                try:
                    with open(os.path.join(ROOT, rel), encoding="utf-8", errors="replace") as f:
                        src = f.read(6000)
                except OSError:
                    continue
                mod_info[rel] = {"area": area_of(rel, src[:1500]), "module": module_name(rel),
                                 "imports": IMPORT.findall(src), "n": 0, "bytes": 0}
                by_mod[module_name(rel)] = rel
    adj = {}
    for rel, m in mod_info.items():
        adj[rel] = [by_mod[x] for x in m["imports"] if x in by_mod]
    return adj


def area_import_links(mod_info, adj):
    """direct[(A,B)] and trans[(A,B)] (unordered, A<B) = some file of A imports (transitively) some file of B or vice versa."""
    direct = set()
    trans = set()
    for rel, m in mod_info.items():
        a = m["area"]
        for r in adj[rel]:
            b = mod_info[r]["area"]
            if a != b:
                direct.add(tuple(sorted((a, b))))
    memo = {}
    for rel in mod_info:
        seen = set()
        stack = [rel]
        while stack:
            x = stack.pop()
            for y in adj.get(x, ()):
                if y not in seen:
                    seen.add(y)
                    stack.append(y)
        a = mod_info[rel]["area"]
        for y in seen:
            b = mod_info[y]["area"]
            if a != b:
                trans.add(tuple(sorted((a, b))))
    return direct, trans


def reference_links(decls, w):
    """Area pair linked when a declaration of A mentions an identifier (len>=5) whose only definitions lie in <=3 other areas."""
    defs = defaultdict(set)
    for d in decls:
        if len(d["base"]) >= 5:
            defs[d["base"]].add(d["area"])
    links = Counter()
    for d in decls:
        a = d["area"]
        for t in d["ids"]:
            s = defs.get(t)
            if s and a not in s and len(s) <= 3:
                for b in s:
                    links[tuple(sorted((a, b)))] += 1
    return links


def copy_links(decls, k=4):
    """Area pairs that define >= k of the same names (len>=5, defined in <=6 areas): sibling copies of one body of work."""
    defs = defaultdict(set)
    for d in decls:
        if len(d["base"]) >= 5:
            defs[d["base"]].add(d["area"])
    shared = Counter()
    for name, areas in defs.items():
        if 2 <= len(areas) <= 6:
            al = sorted(areas)
            for x in range(len(al)):
                for y in range(x + 1, len(al)):
                    shared[(al[x], al[y])] += 1
    return {ap for ap, c in shared.items() if c >= k}


def stitches_mentions(decls, mod_info, path):
    try:
        with open(path, encoding="utf-8") as f:
            lines = f.read().split("\n")
    except OSError:
        return set(), 0
    token_areas = defaultdict(set)
    defs = defaultdict(set)
    for d in decls:
        if len(d["base"]) >= 6:
            defs[d["base"]].add(d["area"])
        for comp in d["ns"].split("."):
            if len(comp) >= 5 and comp not in ("Plans", "Thesis"):
                token_areas[comp].add(d["area"])
    for k, v in defs.items():
        if len(v) <= 3:
            token_areas[k] |= v
    for a in {m["area"] for m in mod_info.values()}:
        dirname = a.split("/")[-1]
        if len(dirname) >= 5 and not dirname[0].isdigit():
            token_areas[dirname].add(a)
    co = set()
    for ln in lines:
        toks = set(re.findall(r"[A-Za-z_][A-Za-z0-9_']{4,}", ln))
        areas = set()
        for t in toks:
            ta = token_areas.get(t)
            if ta and len(ta) <= 8:   # a token naming many areas is generic and carries no pairing
                areas |= ta
        al = sorted(areas)
        for x in range(len(al)):
            for y in range(x + 1, len(al)):
                co.add((al[x], al[y]))
    return co, len(lines)


# ----------------------------------------------------------------------------------------------------------------
# 11. feeds (hypothesis matching)
# ----------------------------------------------------------------------------------------------------------------
def explicit_binders(sig):
    """[(names, type)] for the explicit '(names : type)' binder groups before the colon of the type."""
    out = []
    depth = 0
    i = 0
    n = len(sig)
    while i < n:
        c = sig[i]
        if depth == 0 and c == ":" and sig[i + 1:i + 2] != "=":
            break
        if c == "(" and depth == 0:
            j = i + 1
            d2 = 1
            while j < n and d2 > 0:
                if sig[j] in OPEN_DEPTH:
                    d2 += 1
                elif sig[j] in CLOSE_DEPTH:
                    d2 -= 1
                j += 1
            grp = sig[i + 1:j - 1]
            m = re.match(r"\s*([^:]+?)\s*:\s*(.*)$", grp, re.S)
            if m:
                out.append((m.group(1).split(), m.group(2).strip()))
            i = j
            continue
        if c in OPEN_DEPTH:
            depth += 1
        elif c in CLOSE_DEPTH:
            depth = max(0, depth - 1)
        i += 1
    return out


def struct_fields(raw):
    lines = [l for l in raw.split("\n") if l.strip()]
    if not lines:
        return []
    base = min(len(l) - len(l.lstrip()) for l in lines)
    fields = []
    cur = None
    for l in lines:
        ind = len(l) - len(l.lstrip())
        m = re.match(r"\s*([A-Za-z_][\w']*)\s*(?:\{[^}]*\}\s*)*:", l) if ind == base else None
        if m and not l.strip().startswith(("deriving", "attribute")):
            cur = [m.group(1), l.split(":", 1)[1].strip()]
            fields.append(cur)
        elif cur is not None and ind > base:
            cur[1] += " " + l.strip()
    return [(n, re.sub(r"\s+", " ", t)) for n, t in fields]


def make_query(label, text, name, anchor, kind, struct=False):
    text = re.sub(r"\s+", " ", text).strip()
    body = re.sub(r"^\s*fun\b[^⇒]*?=>", "", text)
    concl = "" if struct else (top_level_split(body, has_binders=False) or body)
    qa = idents_of(body)
    qp = set() if struct else idents_of(concl)
    if name and len(name) >= 4:
        qp = qp | {name}
        qa = qa | {name}
    head, rel = head_symbol(concl) if concl else (name, "")
    return {"label": label, "text": text, "name": name, "anchor": anchor, "kind": kind,
            "qa": qa, "qp": qp, "head": head, "rel": rel, "concl": concl}


def pick(decls, short, kinds=None, qual=None):
    hits = [d for d in decls if d["base"] == short and (kinds is None or d["kind"] in kinds)
            and (qual is None or d["name"].endswith(qual))]
    if not hits:
        return None, []
    hits.sort(key=lambda d: (tier(d), d["file"], d["line"]))
    # prefer a Definitions/Theorems/Vendor copy; else the earliest dated intake copy
    return hits[0], hits


NAMED_PROPS = [
    # (label, short name, kind) -- the named open hypotheses of GAP_QUEUE.md / STITCHES.md / FRAMING.md
    ("FoldStep", "FoldStep"),
    ("CompanionUnitary", "CompanionUnitary"),
    ("RamanujanBound", "RamanujanBound"),
    ("HeckeSelfAdjointW", "HeckeSelfAdjointW"),
    ("WeilTriangle", "WeilTriangle"),
    ("PhotonFreePositivity", "PhotonFreePositivity"),
    ("PFLevel (Transfer)", "PFLevel"),
    ("PFAt (RiemannRoch)", "PFAt"),
    ("WidenCore n (ConnectWeil)", "WidenCore"),
    ("HodgeHyp", "HodgeHyp"),
    ("EichlerCorrespondence", "EichlerCorrespondence"),
    ("DeBruijnTransfer", "DeBruijnTransfer"),
    ("StripAt", "StripAt"),
    ("DeBruijnStrip", "DeBruijnStrip"),
    ("DeBruijnContraction", "DeBruijnContraction"),
    ("SpecZCohomology (structure)", "SpecZCohomology"),
    ("HodgeRealisation (structure)", "HodgeRealisation"),
    ("NaturalHodgeRealisation (structure)", "NaturalHodgeRealisation"),
]
OPEN_STATEMENTS = ["zeta_ne_zero_of_half_lt_re", "goldenRH", "riemannHypothesis_of_renormalized",
                   "riemannHypothesis_of_symmetricLevels", "sonin_trace_identity", "eps_form_bound"]
CASCADE_FIELDS = ["vis_exhaust", "U_weil", "U_T"]
DOOR_NS = ("RH.Window", "RH.Shot", "RH.Stitch", "RH.Thesis.Transfer", "RH.Thesis.Fib")
DOOR_PREFIX = ("zeta_ne_zero_of_", "rh_of_", "riemannHypothesis_of_", "goldenRH_of_", "leaf_of_")


def hyp_queries(prefix, thm, decls, kind, copies):
    """One query per explicit hypothesis binder of `thm`.  A binder whose type names a definition or structure of the corpus
    (e.g. `(T : RenormalizedTower)`, `(hzf : T.LocallyZeroFree)`) is unfolded one level."""
    out = []
    sig = thm["sig"]
    binder_vars = set()
    for names, ty in explicit_binders(sig):
        binder_vars.update(names)
    for names, ty in explicit_binders(sig):
        ty1 = re.sub(r"\s+", " ", ty).strip()
        if re.match(r"(Type|Sort)", ty1) or re.match(r"(_root_\.)?RiemannHypothesis\b", ty1):
            continue
        m = IDENT.match(ty1)
        head = last_key(m.group(0), binder_vars) if m else None
        tgt = None
        if head and len(head) >= 4:
            tgt, hits = pick(decls, head, kinds=("def", "abbrev", "structure", "class"))
        if tgt is not None and not (m.group(0).split(".")[0] in binder_vars and False):
            if tgt["kind"] in ("structure", "class"):
                q = make_query("%s [hyp %s : %s]" % (prefix, names[0], head), tgt["sig"] + " " + tgt["body"], head, tgt, kind, struct=True)
            else:
                q = make_query("%s [hyp %s : %s]" % (prefix, names[0], head), tgt["body"] or tgt["sig"], head, tgt, kind)
            q["copies"] = [where(h) for h in hits]
            out.append(q)
        elif len(idents_of(ty1)) >= 2:
            q = make_query("%s [hyp %s]" % (prefix, names[0]), ty1, "", thm, kind)
            q["copies"] = copies
            out.append(q)
    return out


def build_queries(decls):
    qs = []
    missing = []
    for label, short in NAMED_PROPS:
        d, hits = pick(decls, short, kinds=("def", "abbrev", "structure", "class"))
        if not d:
            missing.append(label)
            continue
        if d["kind"] in ("structure", "class"):
            txt = d["sig"] + " " + d["body"]
        else:
            txt = d["body"] if d["body"] else d["sig"]
        q = make_query(label, txt, short, d, "named-prop", struct=d["kind"] in ("structure", "class"))
        q["copies"] = [where(h) for h in hits]
        qs.append(q)
    # CascadeBridge fields
    d, hits = pick(decls, "CascadeBridge", kinds=("structure",))
    if d:
        fl = dict(struct_fields(d["raw"]))
        for f in CASCADE_FIELDS:
            if f in fl:
                q = make_query("CascadeBridge." + f, fl[f], "", d, "field")
                q["copies"] = [where(h) for h in hits]
                qs.append(q)
    else:
        missing.append("CascadeBridge")
    # the hypothesis of riemannHypothesis_of_widen_core
    d, hits = pick(decls, "riemannHypothesis_of_widen_core", kinds=THM_KINDS)
    if d:
        for names, ty in explicit_binders(d["sig"]):
            q = make_query("widen_core hypothesis `%s` (riemannHypothesis_of_widen_core)" % names[0], ty, "WidenCore", d, "hyp")
            q["copies"] = [where(h) for h in hits]
            qs.append(q)
    # the six open statements: the goal, and each explicit hypothesis
    for short in OPEN_STATEMENTS:
        d, hits = pick(decls, short, kinds=THM_KINDS)
        if not d:
            missing.append(short)
            continue
        q = make_query("OPEN %s [goal]" % short, d["concl"], "", d, "goal")
        q["copies"] = [where(h) for h in hits]
        qs.append(q)
        qs.extend(hyp_queries("OPEN %s" % short, d, decls, "hyp", [where(h) for h in hits]))
    # door hypotheses of the Window / Shot / Stitch / Transfer / Fib theorems
    seen = set()
    for d in decls:
        if not d["file"].startswith("Theorems/") or d["kind"] not in THM_KINDS:
            continue
        if not d["ns"].startswith(DOOR_NS) and not any(d["name"].startswith(x) for x in DOOR_NS):
            continue
        if not d["short"].startswith(DOOR_PREFIX):
            continue
        if d["name"] in seen or d["short"] == "riemannHypothesis_of_widen_core":
            continue
        seen.add(d["name"])
        qs.extend(hyp_queries("DOOR %s" % d["name"], d, decls, "door", [where(d)]))
    return qs, missing


def n_hyps(d):
    """Number of explicit hypothesis binders of a theorem (a rough 'what it still needs')."""
    if "_nh" not in d:
        c = 0
        for names, ty in explicit_binders(d["sig"]):
            if names and names[0][:1] == "h" or re.search(r"[≤<≥>=≠↔∈⊆∣≡]|→|∀|∃", ty):
                c += 1
        d["_nh"] = c
    return d["_nh"]


def feeders_for(q, decls, w, thm_idx, topn=10, cross=5):
    qa, qp = q["qa"], q["qp"]
    wq = math.fsum(w.get(t, 0.0) * (1.0 if t in qp else 0.4) for t in qa | qp)
    cand = []
    for i in thm_idx:
        d = decls[i]
        if q["anchor"] is not None and d is q["anchor"]:
            continue
        cids = d["cids"]
        if not cids:
            continue
        shared = [t for t in cids if t in qa or t in qp]
        if not shared:
            continue
        s = math.fsum(w.get(t, 0.0) * (1.0 if t in qp else 0.4) for t in shared)
        if s < 1.0:
            continue
        wc = math.fsum(w.get(t, 0.0) for t in cids)
        union = wc + wq - s
        sc = s / union if union > 0 else 0.0
        if q["name"] and q["name"] in cids:
            sc += 0.5
        if q["head"] and d["head"] == q["head"]:
            sc += 0.2
        if q["rel"] and d["rel"] == q["rel"]:
            sc += 0.08
        cand.append((sc, i, shared))
    cand.sort(key=lambda x: -x[0])
    # collapse copies (Theorems stub / Vendor module / intake originals / re-copies in other plans): same name + same conclusion
    best = {}
    extra = defaultdict(list)
    for sc, i, shared in cand:
        d = decls[i]
        key = (d["base"], re.sub(r"\W+", "", d["concl"])[:240])
        if key not in best:
            best[key] = (sc, i, shared)
        else:
            if tier(d) < tier(decls[best[key][1]]):
                extra[key].append(best[key][1])
                best[key] = (sc, i, shared)
            else:
                extra[key].append(i)
    uniq = []
    for key, (sc, i, shared) in best.items():
        uniq.append((sc, i, shared, [decls[x] for x in extra.get(key, [])]))
    uniq.sort(key=lambda x: (-round(x[0], 3), n_hyps(decls[x[1]]), decls[x[1]]["name"]))
    top = uniq[:topn]
    own = q["anchor"]["area"] if q["anchor"] is not None else None
    topset = {x[1] for x in top}
    others = [x for x in uniq if decls[x[1]]["area"] != own and x[1] not in topset][:cross]
    return top, others


# ----------------------------------------------------------------------------------------------------------------
# 12. reports
# ----------------------------------------------------------------------------------------------------------------
def fmt_decl(d, maxlen=150):
    s = d["concl"] or d["sig"]
    s = s if len(s) <= maxlen else s[:maxlen - 1] + "…"
    return s


def md_escape(s):
    return s.replace("|", "\\|")


def write_index(decls, path):
    with gzip.open(path, "wt", encoding="utf-8") as f:
        for i, d in enumerate(decls):
            rec = {"id": i, "file": d["file"], "line": d["line"], "kind": d["kind"], "name": d["name"], "area": d["area"],
                   "sig": d["sig"][:900], "doc": d["doc"][:300], "ids": sorted(d["ids"])}
            if d["concl"]:
                rec["concl"] = d["concl"][:400]
            f.write(json.dumps(rec, ensure_ascii=False) + "\n")


def classify_pairs(decls, pairs):
    """Split into copies (same base name, near identical), and genuine candidates."""
    genuine, copies = [], []
    for sc, jac, i, j, sall in pairs:
        di, dj = decls[i], decls[j]
        if (di["base"] == dj["base"] and jac >= 0.8) or jac >= DUPJ:
            copies.append((sc, jac, i, j, sall))
        else:
            genuine.append((sc, jac, i, j, sall))
    return genuine, copies


def select_top(decls, pairs, k, per_area_pair=6, per_decl=3, exclude=lambda a, b: False):
    pairs = sorted(pairs, key=lambda x: -x[0])
    chosen = []
    cnt_ap = Counter()
    cnt_d = Counter()
    for p in pairs:
        sc, jac, i, j, sall = p
        a, b = decls[i]["area"], decls[j]["area"]
        if exclude(a, b):
            continue
        ap = tuple(sorted((a, b)))
        if cnt_ap[ap] >= per_area_pair or cnt_d[i] >= per_decl or cnt_d[j] >= per_decl:
            continue
        cnt_ap[ap] += 1
        cnt_d[i] += 1
        cnt_d[j] += 1
        chosen.append(p)
        if len(chosen) >= k:
            break
    return chosen


def rare_shared(decls, w, df, i, j, k=8):
    sh = decls[i]["ids"] & decls[j]["ids"]
    sh = sorted(sh, key=lambda t: (-w.get(t, 0.0), t))
    return [t for t in sh if df[t] <= 150][:k]


def pair_lines(decls, w, df, p, n):
    sc, jac, i, j, sall = p
    di, dj = decls[i], decls[j]
    r = rare_shared(decls, w, df, i, j)
    out = [f"{n}. score {sc:.3f} (J {jac:.2f}, shared weight {sall:.0f})",
           f"   - `{di['name']}` ({di['kind']}) {where(di)}",
           f"     `{md_escape(fmt_decl(di, 140))}`",
           f"   - `{dj['name']}` ({dj['kind']}) {where(dj)}",
           f"     `{md_escape(fmt_decl(dj, 140))}`",
           f"   - shared rare: {', '.join(r) if r else '(none rare)'}"]
    return out


def report_similar(decls, w, df, genuine, copies, bulkpairs, out_path, bulk_path, topk, hidden_area_pairs):
    main_pairs = [p for p in genuine if not (is_bulk(decls[p[2]]["area"]) and is_bulk(decls[p[3]]["area"]))]
    bulk_only = [p for p in genuine if is_bulk(decls[p[2]]["area"]) and is_bulk(decls[p[3]]["area"])]
    chosen = select_top(decls, main_pairs, topk)
    groups = defaultdict(list)
    for p in chosen:
        ap = tuple(sorted((decls[p[2]]["area"], decls[p[3]]["area"])))
        groups[ap].append(p)
    order = sorted(groups.items(), key=lambda kv: -max(x[0] for x in kv[1]))
    L = ["# Similar pairs across modules (candidate hidden connections)", "",
         f"Generated by `scripts/connections_scan.py`. Source text only; no Lean was run. {len(chosen)} pairs from "
         f"{len(main_pairs)} candidate pairs (IDF-weighted Jaccard over identifier sets, confidence-damped by shared weight; "
         f"at most {6} pairs per area pair and {3} per declaration). A pair joins declarations in different files AND different "
         "areas (area = intake folder of origin, so a promoted copy and its intake original never pair). "
         f"Near-identical pairs (J >= {DUPJ}, or same name and J >= 0.8: {len(copies)} pairs) are excluded and listed at the end. "
         "Pairs between two bulk areas (P2M:*, FLT:*) are in `similar_pairs_bulk.md`.", "",
         "A hit means two statements talk about the same rare things in different words; it is a lead, not a theorem. "
         "`import`/`ref` tags: `import` = some file of one area imports (transitively) a file of the other; "
         "`ref` = a declaration of one area names an identifier defined only in the other.", ""]
    n = 0
    for ap, ps in order:
        a, b = ap
        tags = []
        if ap in hidden_area_pairs["import"]:
            tags.append("import")
        if hidden_area_pairs["ref"].get(ap, 0):
            tags.append("ref")
        if ap in hidden_area_pairs["copy"]:
            tags.append("copy")
        if ap in hidden_area_pairs["mention"]:
            tags.append("STITCHES")
        L.append(f"## {a}  <->  {b}   [{', '.join(tags) if tags else 'NO LINK'}]")
        L.append("")
        for p in sorted(ps, key=lambda x: -x[0]):
            n += 1
            L.extend(pair_lines(decls, w, df, p, n))
        L.append("")
    # the same statement under different names / in copied libraries
    dups = [p for p in copies if decls[p[2]]["base"] != decls[p[3]]["base"] and not (is_bulk(decls[p[2]]["area"]) and is_bulk(decls[p[3]]["area"]))]
    L.append(f"## Same statement under different names (J >= {DUPJ}; {len(dups)} pairs, best 3 per area pair, first 60)")
    L.append("")
    L.append("Two libraries or plans proving the same thing independently (or one copied from the other under renamed declarations). "
             "Not a hidden connection but a deduplication or substitution lead.")
    L.append("")
    cnt = Counter()
    shown = 0
    for p in sorted(dups, key=lambda x: (-x[1], -x[4])):
        di, dj = decls[p[2]], decls[p[3]]
        ap = tuple(sorted((di["area"], dj["area"])))
        if cnt[ap] >= 3:
            continue
        cnt[ap] += 1
        L.append(f"- `{di['name']}` {where(di)}  =  `{dj['name']}` {where(dj)}   (J {p[1]:.2f}; {ap[0]} / {ap[1]})")
        shown += 1
        if shown >= 60:
            break
    L.append("")
    same = [p for p in copies if decls[p[2]]["base"] == decls[p[3]]["base"]]
    L.append(f"## Copies excluded ({len(same)} pairs, same name, J >= 0.8): first 25 by score")
    L.append("")
    for p in sorted(same, key=lambda x: -x[0])[:25]:
        di, dj = decls[p[2]], decls[p[3]]
        L.append(f"- `{di['base']}`: {where(di)}  /  {where(dj)}")
    with open(out_path, "w", encoding="utf-8") as f:
        f.write("\n".join(L) + "\n")
    # bulk
    chosen_b = select_top(decls, bulk_only, 60)
    L = ["# Similar pairs between bulk areas (P2M:*, FLT:*)", "",
         "The Prove2me/FLT algebraic-geometry bulk against itself: generic Mathlib-adjacent statements, listed for completeness.", ""]
    for n, p in enumerate(chosen_b, 1):
        L.extend(pair_lines(decls, w, df, p, n))
    with open(bulk_path, "w", encoding="utf-8") as f:
        f.write("\n".join(L) + "\n")
    return chosen


def report_feeds(decls, queries, w, thm_idx, out_path, missing):
    L = ["# Hypothesis feeds: theorems whose CONCLUSION matches an open hypothesis", "",
         "Generated by `scripts/connections_scan.py` (source text only; Phase 2 will try `exact?`/`apply?` on these). "
         "For each open hypothesis / Prop / structure field a query is built from its Lean text: the identifier set of the whole "
         "statement (weight 0.4) and of its own conclusion (weight 1) plus its own name. A theorem or lemma scores by the IDF-weighted "
         "Jaccard between its conclusion's identifiers and the query's, +0.5 if its conclusion mentions the hypothesis by name, "
         "+0.2 if the head symbols agree, +0.08 for the same relation (`<=`, `=`, ...). Copies of one declaration (Theorems stub, "
         "Vendor module, intake original) collapse to the live copy. Top 10 anywhere, then up to 5 more from OTHER areas "
         "(marked `x`), since the same-area siblings are usually already known.", ""]
    if missing:
        L.append("Not found in the corpus (no query): " + ", ".join(missing))
        L.append("")
    for q in queries:
        top, others = feeders_for(q, decls, w, thm_idx)
        a = q["anchor"]
        L.append(f"## {q['label']}")
        L.append("")
        L.append(f"- defined at {where(a) if a else '?'} (area {a['area'] if a else '?'}); "
                 f"{len(q.get('copies', []))} copies; head `{q['head']}` rel `{q['rel']}`")
        L.append(f"- conclusion: `{md_escape(q['concl'][:200])}`")
        L.append(f"- key identifiers: {', '.join(sorted(q['qp'], key=lambda t: (-w.get(t, 0), t))[:10])}")
        L.append("")
        if not top:
            L.append("  (no candidate)")
            L.append("")
            continue
        def emit(tag, sc, i, shared, cps):
            d = decls[i]
            alt = ""
            if cps:
                alt = "  (+%d copies: %s)" % (len(cps), ", ".join(sorted({c['area'] for c in cps})[:3]))
            L.append(f"{tag} {sc:.2f} `{d['name']}` {where(d)}  [{d['area']}]  hyps {n_hyps(d)}{alt}")
            L.append(f"   `{md_escape(fmt_decl(d, 130))}`  shared: {', '.join(sorted(shared, key=lambda t: (-w.get(t, 0), t))[:6])}")
        for k, (sc, i, shared, cps) in enumerate(top, 1):
            emit(f"{k}.", sc, i, shared, cps)
        for sc, i, shared, cps in others:
            emit("x.", sc, i, shared, cps)
        L.append("")
    with open(out_path, "w", encoding="utf-8") as f:
        f.write("\n".join(L) + "\n")


def area_stats(decls, genuine):
    """per area pair: list of pair scores, best pair."""
    st = defaultdict(list)
    for p in genuine:
        a, b = decls[p[2]]["area"], decls[p[3]]["area"]
        st[tuple(sorted((a, b)))].append(p)
    return st


def report_heat(decls, mod_info, w, df, genuine, links, out_path, matrix_path):
    st = area_stats(decls, genuine)
    na = Counter(d["area"] for d in decls)
    agg = {}
    for ap, ps in st.items():
        ps = sorted(ps, key=lambda x: -x[0])
        a, b = ap
        mass = sum(x[0] for x in ps)
        agg[ap] = {"n": len(ps), "mass": mass, "top5": sum(x[0] for x in ps[:5]), "best": ps[0],
                   "strength": mass / math.sqrt(na[a] * na[b])}
    imp, ref, men, cpl = links["import"], links["ref"], links["mention"], links["copy"]
    # heat map areas: non-bulk areas with the most mass
    mass_by_area = Counter()
    for (a, b), v in agg.items():
        mass_by_area[a] += v["mass"]
        mass_by_area[b] += v["mass"]
    cand_areas = [a for a, _ in mass_by_area.most_common() if not is_bulk(a)][:40]
    mx = max([agg[k]["strength"] for k in agg if k[0] in cand_areas and k[1] in cand_areas] or [1.0])
    L = ["# Connection density: area x area", "",
         "Cell = 00-99, sqrt-scaled strength (sum of pair scores / sqrt(n_a n_b), 99 = the strongest cell among these areas); "
         "`..` = no pair. Flag after the number: `I` import link (transitive), `r` reference link (one names a definition of the other), "
         "`c` copy link (they define >= 4 of the same names: sibling copies of one body of work), `s` co-mentioned in STITCHES.md, blank = none of the three (a hidden candidate). Module = area here "
         "(see `scripts/connections_scan.py` header). Full matrix: `matrix.json`.", "", "```"]
    codes = {a: f"{k:02d}" for k, a in enumerate(cand_areas, 1)}
    L.append("     " + " ".join(f"{codes[a]} " for a in cand_areas))
    for a in cand_areas:
        row = []
        for b in cand_areas:
            if a == b:
                row.append(" - ")
                continue
            ap = tuple(sorted((a, b)))
            v = agg.get(ap)
            if not v:
                cell = ".."
            else:
                cell = "%02d" % min(99, round(99 * math.sqrt(v["strength"] / mx)))
            flag = "I" if ap in imp else ("r" if ref.get(ap, 0) else ("c" if ap in cpl else ("s" if ap in men else " ")))
            row.append(cell + flag)
        L.append(f"{codes[a]}   " + " ".join(row))
    L.append("```")
    L.append("")
    L.append("Legend:")
    L.append("")
    for a in cand_areas:
        L.append(f"- {codes[a]} `{a}` ({na[a]} declarations)")
    L.append("")
    # hidden pairs
    hid = []
    for ap, v in agg.items():
        a, b = ap
        if is_bulk(a) and is_bulk(b):
            continue
        if v["n"] < 2:
            continue
        if ap in imp or ref.get(ap, 0) or ap in men or ap in cpl:
            continue
        hid.append((v["top5"], ap, v))
    hid.sort(key=lambda x: -x[0])
    L.append("## The 20 most hidden area pairs")
    L.append("")
    L.append("High similarity (sum of the five best pair scores), at least 2 similar pairs, and NO import link (transitive, either way), "
             "NO reference link, NO copy link (>= 4 shared definition names), NOT co-mentioned in a line of `stitches/STITCHES.md`. Pairs of two bulk areas excluded.")
    L.append("")
    for k, (t5, ap, v) in enumerate(hid[:20], 1):
        sc, jac, i, j, sall = v["best"]
        di, dj = decls[i], decls[j]
        r = rare_shared(decls, w, df, i, j, 6)
        L.append(f"{k}. **{ap[0]} <-> {ap[1]}**  top5 {t5:.2f}, {v['n']} pairs. Best: `{di['name']}` ({where(di)}) ~ `{dj['name']}` ({where(dj)}); shared: {', '.join(r)}")
    with open(out_path, "w", encoding="utf-8") as f:
        f.write("\n".join(L) + "\n")
    mat = {"areas": {a: {"n": n} for a, n in na.items()},
           "pairs": [{"a": ap[0], "b": ap[1], "n": v["n"], "mass": round(v["mass"], 4), "top5": round(v["top5"], 4),
                      "strength": round(v["strength"], 5), "import": ap in imp, "ref": ref.get(ap, 0), "copy": ap in cpl, "stitches": ap in men}
                     for ap, v in sorted(agg.items(), key=lambda kv: -kv[1]["top5"])]}
    with open(matrix_path, "w", encoding="utf-8") as f:
        json.dump(mat, f, ensure_ascii=False)
    return hid[:20]


# ----------------------------------------------------------------------------------------------------------------
# 13. main
# ----------------------------------------------------------------------------------------------------------------
def main():
    args = sys.argv[1:]
    out_dir = os.path.join(ROOT, "intake", "raw", "plans_2026-11-03", "scan")
    topk = 200
    i = 0
    while i < len(args):
        if args[i] == "--out":
            out_dir = os.path.abspath(args[i + 1])
            i += 2
        elif args[i] == "--topk":
            topk = int(args[i + 1])
            i += 2
        else:
            i += 1
    if not os.path.isdir(os.path.join(ROOT, "Theorems")):
        sys.exit("run from the repository root")
    os.makedirs(out_dir, exist_ok=True)
    t0 = time.time()
    files = discover()
    decls, mod_info = load_corpus(files)
    featurize(decls)
    t1 = time.time()
    elig, df, w = build_idf(decls)
    pairs = score_pairs(decls, elig, df, w)
    genuine, copies = classify_pairs(decls, pairs)
    t2 = time.time()

    adj = import_graph(mod_info)
    direct, trans = area_import_links(mod_info, adj)
    refl = reference_links(decls, w)
    men, _ = stitches_mentions(decls, mod_info, os.path.join(ROOT, "intake", "raw", "plans_2026-11-03", "stitches", "STITCHES.md"))
    cpl = copy_links(decls)
    links = {"import": trans, "ref": refl, "mention": men, "copy": cpl}

    write_index(decls, os.path.join(out_dir, "index.jsonl.gz"))
    chosen = report_similar(decls, w, df, genuine, copies, None, os.path.join(out_dir, "similar_pairs.md"),
                            os.path.join(out_dir, "similar_pairs_bulk.md"), topk, links)
    queries, missing = build_queries(decls)
    thm_idx = [i for i, d in enumerate(decls) if d["kind"] in THM_KINDS and d["cids"]]
    report_feeds(decls, queries, w, thm_idx, os.path.join(out_dir, "feeds.md"), missing)
    hid = report_heat(decls, mod_info, w, df, genuine, links, os.path.join(out_dir, "heatmap.md"), os.path.join(out_dir, "matrix.json"))
    t3 = time.time()

    kinds = Counter(d["kind"] for d in decls)
    summary = [
        f"files {len(files)}  (Definitions {sum(1 for f in files if f.startswith('Definitions'))}, Theorems {sum(1 for f in files if f.startswith('Theorems'))}, "
        f"Vendor {sum(1 for f in files if f.startswith('Vendor'))}, intake {sum(1 for f in files if f.startswith('intake'))})",
        f"declarations {len(decls)}  " + ", ".join(f"{k} {v}" for k, v in kinds.most_common()),
        f"areas {len({d['area'] for d in decls})}; eligible for similarity (>=3 identifiers) {len(elig)}; distinct identifiers {len(df)}",
        f"scored pairs {len(pairs)} (genuine {len(genuine)}, copies {len(copies)}); reported {len(chosen)}",
        f"feed queries {len(queries)}; not found: {', '.join(missing) or 'none'}",
        f"import-linked area pairs (transitive) {len(trans)}, reference-linked {len(refl)}, copy-linked {len(cpl)}, STITCHES co-mentions {len(men)}",
        f"time: parse+features {t1 - t0:.1f}s, similarity {t2 - t1:.1f}s, rest {t3 - t2:.1f}s",
    ]
    with open(os.path.join(out_dir, "SUMMARY.txt"), "w", encoding="utf-8") as f:
        f.write("\n".join(summary) + "\n")
    print("\n".join(summary))


if __name__ == "__main__":
    main()
