#!/bin/sh
# Print only aggregate-safe public workload labels and attempt buckets.
set -eu
cd "$(dirname "$0")/.."
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
printf '%s\n' 'mode,session,request,tag,application_bytes,pattern,first_success_cap'
test "$#" -ge 2 || { echo "usage: sh tests/held_recovery.sh SESSION_COUNT MODE [MODE]" >&2; exit 2; }
sessions=$1
case $sessions in ''|0|*[!0-9]*) exit 2;; esac
shift
for mode in "$@"; do
    case $mode in 44|65) ;; *) exit 2;; esac
    cc -O2 -std=c11 -Wall -Wextra -Wshadow -Wconversion -Wsign-conversion -Werror -Wpedantic \
        -DLP_ML_DSA="$mode" tests/held_recovery.c reference/latticepost.c \
        -lcrypto -o "$tmp/sessions"
    i=0
    while [ "$i" -lt "$sessions" ]; do
        "$tmp/sessions" > "$tmp/rows"
        test "$(wc -l < "$tmp/rows")" -eq 64
        sed "s/^$mode,/$mode,$i,/" "$tmp/rows"
        i=$((i+1))
    done
done
