#!/usr/bin/env bash
# Run from any directory with Bash, Git, curl, a C compiler and Python 3 installed.
set -euo pipefail
cd "$(dirname "$0")/.."
unset LEAN_PATH LEAN_SRC_PATH LEAN_SYSROOT ELAN_TOOLCHAIN
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
export PATH="${ELAN_HOME:-$HOME/.elan}/bin:$PATH"
for cmd in python3 git curl; do
  command -v "$cmd" >/dev/null || { echo "Missing prerequisite: $cmd" >&2; exit 1; }
done
if ! command -v elan >/dev/null; then
  curl --proto '=https' --tlsv1.2 -fsSL https://elan.lean-lang.org/elan-init.sh |
    sh -s -- -y --default-toolchain none
fi
toolchain=$(tr -d '\r\n' < lean-toolchain)
test "$toolchain" = leanprover/lean4:v4.32.2
elan toolchain install "$toolchain"
export ELAN_TOOLCHAIN="$toolchain"
lean --version
lake --version
python3 -B -X utf8 scripts/verify.py --fetch-cache
