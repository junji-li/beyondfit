#!/bin/bash
# Source from the directory containing lean-toolchain. No package install or update.
export PATH="$HOME/.elan/bin:$PATH"
pkgs="${MATHLIB_PACKAGES:-.lake/packages}"
if [ ! -d "$pkgs/mathlib/.lake/build/lib/lean" ]; then
    echo 'Set MATHLIB_PACKAGES to a compiled Lake packages directory for the pinned Mathlib revision.' >&2
    return 1
fi
export LEAN_PATH="$(pwd -P)/.check"
for dir in "$pkgs"/*/.lake/build/lib/lean; do export LEAN_PATH="$LEAN_PATH:$(cd "$dir" && pwd)"; done
mkdir -p .check/BeyondFit
