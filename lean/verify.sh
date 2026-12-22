#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
source env.sh
python3 -I -B prepare_mathlib.py "$pkgs/mathlib"
python3 -I -B verify.py "$@"
