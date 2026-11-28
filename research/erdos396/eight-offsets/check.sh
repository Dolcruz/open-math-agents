#!/usr/bin/env bash
# Run with 'lake env bash /path/to/check.sh' in the pinned Formal Conjectures checkout.
set -eu
src="$(cd "$(dirname "$0")" && pwd)"
out="$(mktemp -d)"
export LEAN_PATH="$out:${LEAN_PATH:-}"
cd "$out"
while IFS= read -r mod; do
  cp "$src/$mod.lean" "$out/$mod.lean"
  lean -o "$mod.olean" "$mod.lean"
done < "$src/order.txt"
printf 'Checked object files: %s\n' "$out"
