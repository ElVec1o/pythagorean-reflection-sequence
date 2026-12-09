#!/bin/bash
B=target/release/step4
for p in "1 1" "2 1" "1 2" "3 2" "1 3"; do $B D $p 0.9; done
