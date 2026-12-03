#!/bin/sh
set -eu
cd "$(dirname "$0")"
project=${RTD_MATHLIB_PROJECT:-../mathlib-project}
bin="$(dirname "$(command -v lean)")"
export PATH="$bin:$PATH"

mkdir -p .build/tmp
export TMPDIR="$PWD/.build/tmp" LEAN_NUM_THREADS=2
LEAN_PATH="$PWD/.build"
for pkg in "$project"/.lake/packages/*; do
    lib="$pkg/.lake/build/lib/lean"
    if [ -d "$lib" ]; then LEAN_PATH="$LEAN_PATH:$lib"; fi
done
export LEAN_PATH
"$bin/lean" --version
if [ "$#" = 0 ]; then set -- RTD LowerBound; fi
for mod do
    "$bin/lean" -j 2 -DwarningAsError=true -o ".build/$mod.olean" "$mod.lean"
done
for mod do "$bin/leanchecker" -v "$mod"; done
