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
cp experiments/review/batch/{README.md,driver.mjs,deploy.mjs,check.mjs,budget.mjs,funded.mjs,retained.mjs,providers.mjs,replacement.mjs,installed.mjs,window.mjs,slots.mjs} \
  "$dest/experiments/review/batch/"
cp experiments/review/owners/cases.lorlib "$dest/experiments/review/owners/"
cp experiments/review/request/packet.lor "$dest/experiments/review/request/"
# The executable statically links the Lean runtime.
cp "$(lean --print-prefix)"/LICENSE* "$dest/licenses/"
git rev-parse HEAD > "$dest/COMMIT"
python3 tools/bundle_links.py "$dest"
tar czf "$archive" -C "$scratch" "$bundle"
