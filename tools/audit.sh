#!/usr/bin/env bash
# Fails on sorry/admit/native_decide/added axioms in the sources, then checks every theorem's axioms.
set -euo pipefail
cd "$(dirname "$0")/.."
if grep -rnE '\bsorry\b|\badmit\b|native_decide|^\s*axiom ' --include=*.lean LawLean LawLean.lean | grep -vE '`(sorry|native_decide)`'; then
  echo "forbidden construct found" >&2; exit 1
fi
lake env lean Audit.lean
