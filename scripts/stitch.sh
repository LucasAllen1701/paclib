#!/usr/bin/env bash
# Build Stitch (SPEC §5.4), pinned, into .lake/stitch. Needs cargo (a Rust toolchain).
set -euo pipefail
cd "$(dirname "$0")/.."
STITCH_REV=350804b7b35807c78bd21c313785ae5152ae2985
dir=.lake/stitch
if [ ! -d "$dir/.git" ]; then
  git clone -q https://github.com/mlb2251/stitch.git "$dir"
fi
git -C "$dir" fetch -q origin
git -C "$dir" checkout -q "$STITCH_REV"
(cd "$dir" && cargo build --release --bin compress)
echo "stitch: $dir/target/release/compress"
