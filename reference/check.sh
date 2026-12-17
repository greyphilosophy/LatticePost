#!/bin/sh
set -eu
cd "$(dirname "$0")/.."
build=$(mktemp -d)
trap 'rm -rf "$build"' EXIT
set -- -std=c11 -Wall -Wextra -Wpedantic -Werror -Wshadow -Wstrict-prototypes -O2
if [ "${LP_SANITIZE:-0}" = 1 ]; then
    set -- "$@" -fsanitize=address,undefined -fno-sanitize-recover=all -fno-omit-frame-pointer -no-pie
fi
export PYTHONDONTWRITEBYTECODE=1
unset PYTHONOPTIMIZE
for level in 65 44; do
    echo "Checking ML-DSA-$level"
    "${CC:-cc}" "$@" -DLP_ML_DSA="$level" -Wconversion -Wsign-conversion \
        reference/latticepost.c reference/demo.c -lcrypto -o "$build/demo"
    "$build/demo"
    if [ "$level" = 44 ]; then "$build/demo" --413; fi
    "${CC:-cc}" "$@" -DLP_ML_DSA="$level" tests/reference.c -lcrypto -o "$build/check"
    "$build/check"
    python3 tests/reference.py "$build/check" "$level"
done
python3 tests/fixed_checks.py
