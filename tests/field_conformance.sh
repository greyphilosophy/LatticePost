#!/bin/sh
set -eu
cd "$(dirname "$0")/.."
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
set -- -O2 -std=c11 -Wall -Wextra -Werror -Wpedantic -Wshadow -Wstrict-prototypes
if [ "${LP_SANITIZE:-0}" = 1 ]; then
    set -- "$@" -fsanitize=address,undefined -fno-sanitize-recover=all -fno-omit-frame-pointer -no-pie
fi
for mode in 44 65; do
    cc "$@" -Wconversion -Wsign-conversion -DLP_ML_DSA="$mode" tests/field_conformance.c \
        -lcrypto -o "$tmp/fields"
    "$tmp/fields"
done
