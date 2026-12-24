#!/usr/bin/env bash
# One-command check: build, axiom audit, SMT queries.
# Needs elan (lean, lake), bash with coreutils, and z3.
# `--no-z3` skips the SMT part and says so; it then does NOT count as a full check.
set -euo pipefail
cd "$(dirname "$0")/.."

SMT=1
case "${1:-}" in
  "") ;;
  --no-z3) SMT=0 ;;
  *) echo "usage: scripts/verify.sh [--no-z3]" >&2; exit 2 ;;
esac

fail() { echo "FAIL: $*" >&2; exit 1; }

echo "=== [1/4] lake build (warnings are errors) ==="
lake build --wfail

echo "=== [2/4] axiom audit of every constant in the main module ==="
AUDIT="$(lake env lean Falsify2411_16777/AxiomAudit.lean 2>&1 | tr -d '\r')" || { echo "$AUDIT"; fail "axiom audit"; }
echo "$AUDIT"
grep -q '^AUDIT OK: .* 34 main theorems$' <<<"$AUDIT" || fail "audit did not report 34 main theorems"
while read -r _ name _; do
  for readme in README.md README.zh-CN.md; do
    grep -qF "\`${name#Falsify2411_16777.}\`" "$readme" || fail "$name is missing from the index in $readme"
  done
done < <(grep '^MAIN ' <<<"$AUDIT")

echo "=== [3/4] SMT query files match smt/SHA256SUMS ==="
(cd smt && sha256sum --check --strict --quiet SHA256SUMS) || fail "query content changed"
diff <(sed 's/^[0-9a-f]* [ *]//' smt/SHA256SUMS | LC_ALL=C sort) <(cd smt && ls -- *.smt2 | LC_ALL=C sort) \
  || fail "query files and smt/SHA256SUMS list different names"

if [ "$SMT" -eq 0 ]; then
  echo "=== [4/4] SMT queries: NOT RUN (--no-z3) ==="
  echo "PARTIAL: Lean part passed. The SMT queries were not run."
  exit 0
fi

echo "=== [4/4] SMT queries, each must answer unsat ==="
command -v z3 >/dev/null || fail "z3 not found (install it, or pass --no-z3 to skip this part explicitly)"
z3 --version
n=0
for f in smt/*.smt2; do
  res="$(z3 -T:120 "$f" | tr -d '\r')" || true
  echo "  $(basename "$f"): $res"
  [ "$res" = unsat ] || fail "$f answered '$res'"
  n=$((n + 1))
done
echo "PASS: build, axiom audit and $n SMT queries."
