#!/bin/sh
set -eu
cd "$(dirname "$0")/.."
build=$(mktemp -d)
trap 'rm -rf "$build"' EXIT
set -- -std=c11 -Wall -Wextra -Wpedantic -Werror -Wshadow -Wstrict-prototypes -O2
if [ "${LP_SANITIZE:-0}" = 1 ]; then
    set -- "$@" -fsanitize=address,undefined -fno-sanitize-recover=all -fno-omit-frame-pointer -no-pie
fi
"${CC:-cc}" "$@" -Wconversion -Wsign-conversion reference/latticepost.c reference/demo.c \
    -lcrypto -o "$build/demo"
"$build/demo"
"${CC:-cc}" "$@" tests/reference.c -lcrypto -o "$build/check"
"$build/check"
export PYTHONDONTWRITEBYTECODE=1
unset PYTHONOPTIMIZE
python3 tests/reference.py "$build/check"
python3 tests/fixed_checks.py
