#!/usr/bin/env bash
# Re-run Algorithm C with the overflow-checked programs for every count reported in the paper
# (Table 7) and record the arithmetic certificate.  Usage: ./scripts/overflow_cert_runs.sh build/hanoi_prune_gpu
set -uo pipefail
BIN=${1:-build/hanoi_prune_gpu}
OUT=${2:-overflow_cert.csv}
echo "p,n,d,N,visited,maxpaths,safe64,headroom_bits,sum128,status,seconds,exit" > "$OUT"
run() { l=$("$BIN" "$1" "$2" --quiet 2>&1 | tail -1); rc=$?
  g(){ echo "$l" | grep -o "$1=[^ ]*" | head -1 | cut -d= -f2; }
  st=$(echo "$l" | grep -o 'MISMATCH\|MATCH' | head -1)
  echo "$1,$2,$(g d),$(g N),$(g visited),$(g maxpaths),$(g safe64),$(g headroom_bits),$(g sum128),$st,$(g time),$rc" | tee -a "$OUT"; }
for n in $(seq 2 21); do run 4 $n; done
for n in $(seq 2 20); do run 5 $n; done
for n in $(seq 2 16); do run 6 $n; done
