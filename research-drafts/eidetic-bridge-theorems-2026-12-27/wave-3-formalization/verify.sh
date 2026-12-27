#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")"
mkdir -p .build
export LEAN_PATH="$PWD/.build:$(lake env printenv LEAN_PATH)"
for mod in BridgeA BridgeB BridgeC BridgeD BridgeE Wave1Theorems Wave2Theorems BridgeTheorems; do
  lake env lean -R "$PWD" -o "$PWD/.build/$mod.olean" "$PWD/$mod.lean"
  lake env leanchecker "$mod"
done
lake env lean -R "$PWD" "$PWD/AuditAxioms.lean"

lake env bash "$PWD/verify_operational.sh"
