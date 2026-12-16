#!/usr/bin/env bash
# Fresh local proof build. Install the pinned dependencies first (README.md).
set -euo pipefail
cd "$(dirname "$0")"
if [[ "${1:-}" != "--inside-lake" ]]; then
    exec lake env bash ./verify.sh --inside-lake
fi
lean --version | grep -F "version 4.33.1,"
[[ "$(git -C .lake/packages/mathlib rev-parse HEAD)" = "0df444a360eaa60ab8c11dca51a86af692955474" ]]
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
export LEAN_PATH="$tmp:${LEAN_PATH:-}"
for module in Cover Decoder Weight Game Count Packing Noise Scale Repeat Family Product Budget Lower Branch Frontier Tradeoff Universal Optimum; do
    echo "Checking $module"
    lean -j1 -DwarningAsError=true -o "$tmp/$module.olean" "$module.lean"
done
lean -j1 -DwarningAsError=true Probe.lean | tee "$tmp/probe.log"
python3 ../verification/audit.py "$tmp/probe.log"
