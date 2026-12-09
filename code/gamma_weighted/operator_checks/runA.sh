#!/bin/bash
B=target/release/step4
for p in "1 1" "2 1" "1 2" "3 2" "1 3" "2 3"; do $B A $p 0.93; done
