#!/usr/bin/env bash
# From any directory with Lean 4.36.0 and leanchecker on PATH.
set -euo pipefail
cd "$(dirname "$0")"
mkdir -p .build
export LEAN_PATH="$PWD/.build${LEAN_PATH:+:$LEAN_PATH}"
mod=Operational
lean --version | grep -F 'version 4.36.0,' >/dev/null
sed -n 's/^theorem \([a-z_]*\).*/#print axioms ArchitectureOfWalls.Operational.\1/p' Operational.lean |
  diff -u - <(grep '^#print axioms ' AuditOperational.lean)
if [[ ! -f .build/$mod.olean || ! -f .build/$mod.verified ||
      $mod.lean -nt .build/$mod.olean || $mod.lean -nt .build/$mod.verified ]]; then
  lean -o .build/$mod.olean.tmp "$mod.lean"
  mv .build/$mod.olean.tmp .build/$mod.olean
fi
leanchecker "$mod"
lean AuditOperational.lean | tee .build/operational-axioms.log
test "$(grep -c "^'ArchitectureOfWalls.Operational." .build/operational-axioms.log)" = \
  "$(grep -c '^#print axioms ' AuditOperational.lean)"
if grep -Ev "^'ArchitectureOfWalls\.Operational\.[a-z_]+' (does not depend on any axioms|depends on axioms: \[(propext|Classical\.choice|Quot\.sound)(, (propext|Classical\.choice|Quot\.sound))*\])$" .build/operational-axioms.log; then
  exit 1
fi
touch .build/$mod.verified
