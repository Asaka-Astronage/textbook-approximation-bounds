#!/bin/sh
set -eu
cd "$(dirname "$0")"
pkgroot=${VKH_MATHLIB_PROJECT:-../mathlib-project}
toolchain=$(cat "$pkgroot/lean-toolchain")
bin="$(dirname "$(command -v lean)")"
export PATH="$bin:$PATH"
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
"$bin/lean" --version
"$bin/lean" -j 2 -DwarningAsError=true -o .build/VKH.olean VKH.lean
"$bin/leanchecker" -v VKH
