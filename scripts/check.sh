#!/usr/bin/env bash
# Checks all the proofs, and that the known attacks (Attacks/) still fail.
set -euo pipefail
cd "$(dirname "$0")/.."

# `lake build` accepts these, but they leave a proof unchecked
if grep -rnE '\b(sorry|admit|native_decide)\b|^\s*axiom\s' --include='*.lean' Portolan Attacks; then
  echo "FAILED: unfinished or unchecked proof, see above"
  exit 1
fi

if ! lake build; then
  echo "FAILED: a proof is broken, or a known attack works again (see Attacks/README.md)"
  exit 1
fi
echo "OK: all proofs pass, and all known attacks fail"
