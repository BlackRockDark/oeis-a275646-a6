#!/bin/bash
# ./run_all.sh controls   ten graphs with a hidden colouring: the search has to find each one   (under a minute)
# ./run_all.sh quick      k = 2, e = 4 and k = 5, e = 8, in full                                (under a minute)
# ./run_all.sh full       every configuration, NPROC processes at a time (default: all cores; about 6 hours on one core)
# Needs g++ and Python 3, and a processor with AVX-512 (BW, VL, VPOPCNTDQ) and BMI2. Output goes to the folder out/.
set -e -o pipefail
cd "$(dirname "$0")"; mkdir -p out
O="g++ -O3 -march=native -std=c++17"
$O -o out/gen2 gen2.cpp; $O -o out/gen5 gen5.cpp; $O -o out/search2 search2.cpp; $O -o out/search5 search5.cpp
$O -DCONTROL -o out/control search2.cpp
cd out
two() { # two E PARTS : k = 2
  ./gen2 $1 > k2e$1.cfg; rm -f k2e$1.done.*
  seq 0 $(($2-1)) | xargs -P "${NPROC:-$(nproc)}" -I{} sh -c "./search2 1 k2e$1.cfg {} $2 k2e$1.done.{} > k2e$1.out.{} 2> k2e$1.log.{}"
  cat k2e$1.done.* | awk -v e=$1 -v want=$(wc -l < k2e$1.cfg) '{n++; a+=$5; b+=$7; c+=$9}
    END {print "k 2 e", e, "configurations", n+0, "nodes", a+0, "leaves", b+0, "solutions", c+0, (n==want ? "complete" : "INCOMPLETE")}'
}
five() { # five E PARTS : k = 5
  rm -f k5e$1.txt.* k5e$1.gen.*
  seq 0 $(($2-1)) | xargs -P "${NPROC:-$(nproc)}" -I{} bash -c "set -o pipefail; ./gen5 $1 {} $2 2> k5e$1.gen.{} | ./search5 1 $1 > k5e$1.txt.{} || echo FAILED part {}"
  want=$(awk '/^E /{n+=$NF} END {print n+0}' k5e$1.gen.*)
  cat k5e$1.txt.* | awk -v e=$1 -v want=$want '/^e /{n+=$4; a+=$10; b+=$12; c+=$14; p++}
    END {print "k 5 e", e, "configurations", n+0, "nodes", a+0, "leaves", b+0, "solutions", c+0, "parts", p, (n==want ? "complete" : "INCOMPLETE")}'
}
case "$1" in
controls)
  while read -r s k e six; do
    python3 ../plant.py $s $k $e pl$s $six > /dev/null; rm -f pl$s.done
    GRAPH=pl$s.graph ./control 1 pl$s.cfg 0 1 pl$s.done > pl$s.out 2> /dev/null; python3 ../plant.py compare pl$s pl$s.out
  done <<< $'1 2 4\n2 2 3\n3 5 8\n4 5 7\n6 2 2\n11 5 6\n12 5 6\n21 2 2 six\n22 5 6 six\n23 5 6 six' ;;
quick) two 4 1; five 8 4 ;;
full) two 1 1; two 2 212; two 3 100; two 4 1; five 6 20; five 7 400; five 8 4 ;;
*) sed -n 2,5p ../run_all.sh ;;
esac
