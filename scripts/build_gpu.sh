#!/usr/bin/env bash
# GPU builds (CUDA toolkit with nvcc).  Usage: ./scripts/build_gpu.sh [sm_75]   (T4 = sm_75)
set -euo pipefail
cd "$(dirname "$0")/.."
mkdir -p build
ARCH=${1:-sm_75}
nvcc -O3 -arch=$ARCH cuda/hanoi_bfs.cu -o build/hanoi_bfs_gpu
for f in hanoi_count hanoi_prune; do
  nvcc -O3 -arch=$ARCH -std=c++17 -x cu cuda/$f.cu -o build/${f}_gpu -Wno-deprecated-declarations
done
echo "built: build/hanoi_bfs_gpu build/hanoi_count_gpu build/hanoi_prune_gpu"
