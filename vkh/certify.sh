#!/bin/sh
set -eu
cd "$(dirname "$0")"
mkdir -p .build/tmp
export TMPDIR="$PWD/.build/tmp"
clang++ -std=c++20 -O3 -ffp-contract=off -fno-fast-math -fno-modules -o .build/certify certify.cpp
if [ "$#" -gt 0 ]; then exec .build/certify "$@"; fi
exec .build/certify verify
