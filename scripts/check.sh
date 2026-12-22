#!/usr/bin/env bash
# Builds the project and checks that no theorem rests on `sorry` or a custom axiom.
# Usage: bash scripts/check.sh   (with lake on the PATH)
set -euo pipefail
cd "$(dirname "$0")/.."

lake build

if grep -nE '\b(sorry|admit|native_decide)\b|^[[:space:]]*axiom\b' Melitz.lean Melitz/*.lean; then
  echo "FAILED: forbidden keyword found above"; exit 1
fi

out="$(lake env lean scripts/AxiomCheck.lean)"
echo "$out"
expected="$(grep -c '^#print axioms' scripts/AxiomCheck.lean)"
# Lean may wrap long lines, so join them before counting.
clean="$(echo "$out" | tr '\n' ' ' | grep -oE "depends on axioms: \[propext, +Classical\.choice, +Quot\.sound\]" | wc -l | tr -d ' ')"
if [ "$clean" != "$expected" ]; then
  echo "FAILED: $clean of $expected theorems use only the three standard axioms"; exit 1
fi
echo "OK: all $expected theorems use only propext, Classical.choice and Quot.sound"
