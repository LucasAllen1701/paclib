"""Write scripts/e1/edits/MODULE.e1.patch: the original file → the final working copy."""
import difflib, os, sys

sys.path.insert(0, os.path.join(os.path.dirname(__file__), "..", "c1"))
import work  # noqa: E402

ROOT = os.environ.get("PACLIB_SOURCE_ROOT", ".lake/e1/src")
mod = sys.argv[1]
a = open(work.orig_path(mod), encoding="utf-8").read()
b = open(os.path.join(ROOT, work.rel(mod)), encoding="utf-8").read()
open(f"scripts/e1/edits/{mod}.e1.patch", "w").writelines(difflib.unified_diff(
    a.splitlines(keepends=True), b.splitlines(keepends=True),
    fromfile=f"a/{work.rel(mod)}", tofile=f"b/{work.rel(mod)}"))
