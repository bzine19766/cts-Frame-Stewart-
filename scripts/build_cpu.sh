#!/usr/bin/env bash
# CPU builds of all programs (no GPU needed).  Usage, from the project root:
#   THRUST_INC=/path/to/cccl/include ./scripts/build_cpu.sh
# THRUST_INC must contain thrust/, cub/ and cuda/ (CUDA toolkit include dir, or NVIDIA CCCL).
set -euo pipefail
cd "$(dirname "$0")/.."
mkdir -p build
: "${THRUST_INC:=/usr/local/cuda/include}"
gcc -O3 -march=native -fopenmp cpu/hanoi_bfs.c -o build/hanoi_bfs_cpu
for f in hanoi_count hanoi_prune; do
  g++ -O3 -fopenmp -std=c++17 -x c++ -DTHRUST_DEVICE_SYSTEM=THRUST_DEVICE_SYSTEM_OMP \
      -I"$THRUST_INC" cuda/$f.cu -o build/${f}_cpu
done
echo "built: build/hanoi_bfs_cpu build/hanoi_count_cpu build/hanoi_prune_cpu"
