#!/bin/sh
set -eu
cd "$(dirname "$0")"
pkgroot=${LDF_MATHLIB_PROJECT:-../mathlib-project}
toolchain=$(cat "$pkgroot/lean-toolchain")
bin="$(dirname "$(command -v lean)")"
PATH="$bin:$PATH"
export PATH
mkdir -p .build/tmp
export TMPDIR="$PWD/.build/tmp"
LEAN_PATH="$PWD/.build"
for pkg in "$pkgroot"/.lake/packages/*; do
    lib="$pkg/.lake/build/lib/lean"
    if [ -d "$lib" ]; then
        LEAN_PATH="$LEAN_PATH:$(cd "$lib" && pwd)"
    fi
done
export LEAN_PATH
export LEAN_NUM_THREADS=2
if [ "$#" -eq 0 ]; then
    set -- LDF PolynomialBound UpperBound Witnesses
fi
"$bin/lean" --version
for name do
    "$bin/lean" -j 2 -DwarningAsError=true -o ".build/$name.olean" "$name.lean"
done
for name do
    "$bin/leanchecker" -v "$name"
done
