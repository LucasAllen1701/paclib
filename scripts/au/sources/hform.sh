#!/usr/bin/env bash
# Put a copy of a project's files (strip.py) into H-form, file by file, so that a stopped run goes on where it was.
# LEAN_PATH must have the project's own build. Steps keep their names: names do not matter for matching.
# usage: hform.sh COPY LOGS JOBS LIST     (LIST: files relative to COPY; one log for each in LOGS)
set -uo pipefail
export COPY=$1 LOGS=$2; JOBS=$3; LIST=$4
mkdir -p "$LOGS"
one() {
  log=$LOGS/$(echo "${1%.lean}" | tr / .)
  [ -f "$log.done" ] && return
  python3 scripts/hform/run.py --names no --jobs 1 "$COPY/$1" > "$log.part" 2>&1
  mv "$log.part" "$log.done"
}
export -f one
xargs -P"$JOBS" -I{} bash -c 'one {}' < "$LIST"
