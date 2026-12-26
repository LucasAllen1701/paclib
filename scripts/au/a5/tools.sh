#!/usr/bin/env bash
# A5: build paclib's tools at another project's Lean version.
# The tools import only Lean, so a copy of Main.lean and Paclib/Tactic with the project's
# lean-toolchain builds without Mathlib. The executable must match the project's Lean version,
# because it imports the project's .olean files.
# usage: tools.sh TOOLCHAIN OUTDIR    e.g. tools.sh leanprover/lean4:v4.33.1 /tmp/tools433
set -euo pipefail
TC=$1; OUT=$2
SRC="$(cd "$(dirname "$0")/../../.." && pwd)"
mkdir -p "$OUT/Paclib"
cp "$SRC/Main.lean" "$SRC/Paclib.lean" "$OUT/"
cp "$SRC/Paclib/Basic.lean" "$SRC/Paclib/Tactic.lean" "$OUT/Paclib/"
rm -rf "$OUT/Paclib/Tactic" && cp -r "$SRC/Paclib/Tactic" "$OUT/Paclib/Tactic"
echo "$TC" > "$OUT/lean-toolchain"
cat > "$OUT/lakefile.toml" <<'TOML'
name = "paclibtools"
[leanOptions]
autoImplicit = false
[[lean_lib]]
name = "Paclib"
roots = ["Paclib"]
[[lean_exe]]
name = "paclib"
root = "Main"
supportInterpreter = true
TOML
cd "$OUT" && PATH=$HOME/.elan/bin:$PATH lake build paclib
echo "$OUT/.lake/build/bin/paclib"
