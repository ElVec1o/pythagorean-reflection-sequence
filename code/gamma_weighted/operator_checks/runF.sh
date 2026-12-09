#!/bin/bash
B=target/release/step4
# (ce cp ct): threshold ct <= ce+2cp
for cfg in "1 0 1" "1 0 2" "1 0 3" "1 1 2" "1 1 3" "1 1 4" "1 1 5" "2 0 2" "2 0 3" "2 0 4" "2 1 3" "2 1 4" "2 1 5" "2 1 6" "1 2 3" "1 2 5" "1 2 6" "1 2 7"; do
 for k in 1 2; do $B F $cfg $k 0.96 | grep FREE; done
done
