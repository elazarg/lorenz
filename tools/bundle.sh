#!/usr/bin/env bash
# Run from the repository root after building the checker.
set -euo pipefail
archive=${1:?expected an output path ending in .tar.gz}
bundle=$(basename "$archive" .tar.gz)
[[ $bundle == lorenz-* && $archive == *.tar.gz ]]
scratch=$(mktemp -d)
trap 'rm -rf "$scratch"' EXIT
dest=$scratch/$bundle
mkdir -p "$dest/tools" "$dest/licenses"
cp .lake/build/bin/lorenz "$dest/"
cp -R lib examples docs README.md LICENSE "$dest/"
cp tools/{run,plugin,owner}.mjs "$dest/tools/"
# Ship the runnable worker alongside the comparison clients used by the guides.
mkdir -p "$dest/experiments/review/"{owners,request,batch}
cp experiments/review/batch/{README.md,driver.mjs,deploy.mjs,check.mjs,budget.mjs,funded.mjs,retained.mjs,providers.mjs,replacement.mjs,installed.mjs,window.mjs,slots.mjs,supplier.mjs,supplier.lorlib} \
  "$dest/experiments/review/batch/"
# Keep the handoff reproducible without shipping trial prompts or submissions
# other than the three immutable source files for each design/supplier pair.
booking=experiments/review/booking
mkdir -p "$dest/$booking/control"
cp "$booking/fit.py" "$dest/$booking/"
cp "$booking/control/refuse.lorlib" "$dest/$booking/control/"
for pair in "$booking"/attempts/{1..8}; do
  mkdir -p "$dest/$pair/"{design,supply}
  cp "$pair/design/"{client.lor,bins.lorlib} "$dest/$pair/design/"
  cp "$pair/supply/swap.lorlib" "$dest/$pair/supply/"
done
cp experiments/review/owners/cases.lorlib "$dest/experiments/review/owners/"
cp experiments/review/request/packet.lor "$dest/experiments/review/request/"
# The executable statically links the Lean runtime.
cp "$(lean --print-prefix)"/LICENSE* "$dest/licenses/"
git rev-parse HEAD > "$dest/COMMIT"
python3 tools/bundle_links.py "$dest"
tar czf "$archive" -C "$scratch" "$bundle"
