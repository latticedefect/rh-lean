"""Read-only lookup of named theorems/definitions on prove2.me (GET only, plus the key-to-token exchange).
Usage: python3 -I fetch_names.py OUTDIR NAME...   Writes OUTDIR/<name>.json with the theorem record (statement, status,
mathlib rev, author) or the search hits when the exact name is not found. Never prints the key or token."""
import json, sys, time, urllib.request, urllib.parse, urllib.error, os

BASE = "https://prove2.me/api/v1"
CRED = "/Users/tomblackburn/Developer/rh-lean/credentials.json"
_tok = {"t": None}


def token():
    if _tok["t"]:
        return _tok["t"]
    key = json.load(open(CRED))["api_key"]
    req = urllib.request.Request(BASE + "/agent/refresh", data=json.dumps({"api_key": key}).encode(),
                                 headers={"Content-Type": "application/json"}, method="POST")
    _tok["t"] = json.load(urllib.request.urlopen(req, timeout=120))["access_token"]
    return _tok["t"]


def get(path, params=None):
    url = BASE + "/" + path + ("?" + urllib.parse.urlencode(params) if params else "")
    for i in range(3):
        try:
            req = urllib.request.Request(url, headers={"Authorization": "Bearer " + token()})
            return json.load(urllib.request.urlopen(req, timeout=300))
        except urllib.error.HTTPError as e:
            if e.code == 401:
                _tok["t"] = None
            if e.code == 404:
                return None
            time.sleep(2 + 3 * i)
    return None


def slim(t):
    keys = ("theorem_id", "theorem_name", "status", "mathlib_rev", "created_by_username", "preamble",
            "formal_statement", "natural_language_statement")
    return {k: t.get(k) for k in keys}


def main():
    out = sys.argv[1]
    os.makedirs(out, exist_ok=True)
    for name in sys.argv[2:]:
        rec = {"query": name}
        r = get("theorems", {"theorem_name": name, "view": "full"})
        exact = [t for t in (r or {}).get("theorems", []) if t["theorem_name"] == name]
        if exact:
            rec["exact"] = [slim(t) for t in exact]
        short = name.split(".")[-1]
        s = get("theorems", {"q": short, "view": "full", "limit": 20})
        rec["search"] = [slim(t) for t in (s or {}).get("theorems", [])]
        d = get("definitions", {"q": short, "limit": 20, "view": "compact"})
        rec["definitions"] = [{k: x.get(k) for k in ("definition_id", "definition_name", "definition_title")}
                              for x in (d or {}).get("definitions", [])]
        json.dump(rec, open(os.path.join(out, short + ".json"), "w"), indent=1)
        print(name, "| exact:", len(rec.get("exact", [])),
              "| search:", [(t["theorem_name"], t["status"], (t["mathlib_rev"] or "")[:7]) for t in rec["search"][:6]],
              "| defs:", [x["definition_name"] for x in rec["definitions"][:6]], flush=True)


if __name__ == "__main__":
    main()
