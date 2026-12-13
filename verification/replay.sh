#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
(
  cd lean
  lake env lean --version | grep -F 'version 4.33.1'
  lake build PositionFair
  lake env lean -DwarningAsError=true Checks.lean | diff -u ../verification/axioms.txt -
)
for suite in nash selector; do
  python3 -B "verification/$suite.py" | diff -u "verification/$suite.json" -
done
printf '%s\n' 'Verified: 6 Lean modules, 61 axiom probes and two exact Python suites.'
