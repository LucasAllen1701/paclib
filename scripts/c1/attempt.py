"""One C1 suggestion attempt on a working copy: apply text edits and a new lemma,
compile, compare sizes (M1c metric), keep or revert.

Used interactively during the C1 run (see docs/C1.md); not needed to reproduce
the checks, which only replay the committed patches.

    from attempt import attempt
    attempt(mod, before_decl, lemma_text, [(old, new), ...])

`old` strings must each occur exactly once in the working copy.  The lemma is
inserted before the declaration whose source starts with `before_decl`.
Returns (status, before, after): status is "kept", "nopay" or "error".
"""
import os, subprocess, sys

sys.path.insert(0, os.path.join(os.path.dirname(__file__), "..", "m1c"))
sys.path.insert(0, os.path.dirname(__file__))
import compress  # noqa: E402
import work      # noqa: E402


def attempt(mod, before_decl, lemma, edits, keep_if_pays=True):
    path = work.work_path(mod)
    src = open(path).read()
    new = src
    old_size = new_size = 0
    for old, rep in edits:
        assert new.count(old) == 1, (old[:80], new.count(old))
        new = new.replace(old, rep)
        old_size += compress.size(old)
        new_size += compress.size(rep)
    i = new.index(before_decl)
    # keep a doc comment / attribute attached to the following declaration
    j = new.rfind("\n\n", 0, i) + 2
    new = new[:j] + lemma.rstrip() + "\n\n" + new[j:]
    new_size += compress.size(lemma)
    open(path, "w").write(new)
    out = subprocess.run([sys.executable, os.path.join(os.path.dirname(__file__), "work.py"),
                          "compile", mod], capture_output=True, text=True).stdout
    if out.strip() != "ok":
        open(path, "w").write(src)
        print(out[:1500])
        return "error", old_size, new_size
    if keep_if_pays and new_size <= old_size:
        return "kept", old_size, new_size
    open(path, "w").write(src)
    return "nopay", old_size, new_size
