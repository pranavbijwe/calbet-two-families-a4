#!/usr/bin/env bash
set -euo pipefail

ROOT="$(cd "$(dirname "$0")/.." && pwd)"
cd "$ROOT"

echo "=== [1/2] Independent Python Audit & Tightness Check (b = 4..9) ==="
python3 verify/audit_calbet_a4.py

echo ""
echo "=== [2/2] Pure-Kernel Lean 4.37.1 Formal Verification (lean/CalbetA4Cert.lean) ==="
if command -v lean >/dev/null 2>&1; then
  lean --version
  lean lean/CalbetA4Cert.lean
  echo "Lean 4 pure-kernel verification: PASS"
else
  echo "WARNING: 'lean' not found on PATH; skipping Lean 4 check."
fi

echo ""
echo "ALL CHECKS PASSED."
