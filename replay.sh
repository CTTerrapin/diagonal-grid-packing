#!/usr/bin/env bash
# Run with lake env bash replay.sh from the repository root.
set -euo pipefail
export LEAN_PATH="$PWD:${LEAN_PATH:-}"
lean --version
for name in Diagonal Universal Rank Result Bonus Case22 ExactLimit LinearRunLimit RankLimit Sharp Radius Extended Density Factor Main; do
  echo "Checking $name.lean"
  lean -o "$name.olean" "$name.lean"
done
