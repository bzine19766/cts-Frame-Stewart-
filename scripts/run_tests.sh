#!/usr/bin/env bash
# Build both verifiers, cross-check GPU against CPU on small cases,
# then run the large GPU cases. Usage:  ./run_tests.sh [sm_80|sm_90|...]
set -euo pipefail
cd "$(dirname "$0")/.."            # project root
mkdir -p build
ARCH=${1:-sm_80}
gcc  -O3 -march=native -fopenmp cpu/hanoi_bfs.c  -o build/hanoi_bfs_cpu
nvcc -O3 -arch=$ARCH             cuda/hanoi_bfs.cu -o build/hanoi_bfs_gpu
python3 python/fs_reference.py > build/reference.log && echo "Python reference: $(tail -1 build/reference.log)"

mkdir -p results
echo "== Stage 0: GPU vs CPU on small cases (d and |G| must agree) =="
for spec in "3 1 12" "4 1 15" "5 1 12" "6 1 10"; do
  set -- $spec; p=$1
  for n in $(seq $2 $3); do
    c=$(./build/hanoi_bfs_cpu $p $n --quiet | grep -o 'd=[0-9-]* .*|G at depth d|=[0-9]*' | sed 's/ time.*//')
    g=$(./build/hanoi_bfs_gpu $p $n --quiet | grep -o 'd=[0-9-]* .*|G at depth d|=[0-9]*' | sed 's/ time.*//')
    if [ "$c" == "$g" ]; then echo "p=$p n=$n agree: $g"; else echo "DISAGREE p=$p n=$n"; echo " cpu: $c"; echo " gpu: $g"; exit 1; fi
  done
done

echo "== Stage 1: 4 pegs (Bousch 2014: answer must be MATCH) =="
for n in $(seq 2 20); do
  ./build/hanoi_bfs_gpu 4 $n --quiet --csv results/run_levels_p4_n$n.csv | tee -a results/run_p4.log || break
done

echo "== Stage 2: 5 pegs (open in general; Hinz et al. 2016 checked n<=20) =="
for n in $(seq 2 18); do
  ./build/hanoi_bfs_gpu 5 $n --quiet --csv results/run_levels_p5_n$n.csv | tee -a results/run_p5.log || break
done
