#!/bin/bash
"$(dirname "$0")/build.sh" "$@" 2>&1 | cut -c1-400 | grep -A7 "error\|warning\|⊢\|peak\|axioms\|FAILED"
