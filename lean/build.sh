#!/usr/bin/env bash
# Compile all files. With REPLAY=1 also send every proof through leanchecker,
# which replays the compiled files in Lean's kernel.
set -euo pipefail
cd "$(dirname "$0")"
lake build
if [[ ${REPLAY:-0} = 1 ]]; then
  for f in Bins/*.lean Bins/Peak/*.lean; do
    m=${f%.lean}; m=${m//\//.}
    echo "Replaying $m"
    lake env leanchecker "$m"
  done
  echo "All modules replayed."
fi
