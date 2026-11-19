"""Crawls the full import closure (statements, definitions, accepted solutions) of the seed theorems from prove2.me,
read-only, with intake/raw/prove2me_fetch/_tools/crawl.py (read end to end 2026-11-19). State goes to STATE (inside the
repository) instead of crawl.py's old scratchpad default.
Usage: python3 -I crawl_closure.py SEEDS STATE"""
import importlib.util, os, sys

os.environ["P2M_STATE"] = os.path.abspath(sys.argv[2])
spec = importlib.util.spec_from_file_location(
    "crawl", "/Users/tomblackburn/Developer/rh-lean/intake/raw/prove2me_fetch/_tools/crawl.py")
c = importlib.util.module_from_spec(spec)
spec.loader.exec_module(c)
c.crawl([l.strip() for l in open(sys.argv[1]) if l.strip() and not l.startswith("#")])
print("DONE", flush=True)
