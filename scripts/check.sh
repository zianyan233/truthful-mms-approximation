#!/bin/sh
# Replay all certificates, or solve from scratch, and compare the entire transcript.
set -eu
cd "$(dirname "$0")/.."
export OPENBLAS_NUM_THREADS=1
mkdir -p .build
transcript=$(mktemp .build/mms-verify.XXXXXX)
trap 'rm -f "$transcript"' EXIT
case "${1:-replay}" in
    replay) python3 scripts/verify_probe.py --replay scripts/certificates.json > "$transcript" ;;
    solve)  python3 scripts/verify_probe.py > "$transcript" ;;
    *) echo "usage: $0 [replay|solve]" >&2; exit 2 ;;
esac
diff -u scripts/results.txt "$transcript"
cat "$transcript"
