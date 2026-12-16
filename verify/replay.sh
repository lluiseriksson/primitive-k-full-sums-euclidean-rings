#!/usr/bin/env bash
# Offline replay. Work only in a fresh temporary directory.
set -euo pipefail
cd "$(dirname "$0")/.."
work=$(mktemp -d)
trap 'python -c "import shutil,sys; shutil.rmtree(sys.argv[1])" "$work"' EXIT
export PYTHONDONTWRITEBYTECODE=1
python -W error -u verify/verify_zero_float.py | tee "$work/results.txt"
diff -u verify/results.txt "$work/results.txt"
pytest -W error -p no:cacheprovider -q verify
cp -R KFull KFull.lean Audit.lean lakefile.toml lake-manifest.json lean-toolchain "$work"
(
  cd "$work"
  lean --version | grep -F 'version 4.36.0,'
  if grep -nE '^[[:space:]]*import ' KFull/*.lean KFull.lean Audit.lean | grep -Ev ':import (Init|KFull(\.[A-Za-z]+)?)$'; then exit 1; fi
  if grep -nE '\b(sorry|admit|native_decide|axiom)\b' KFull/*.lean KFull.lean Audit.lean; then exit 1; fi
  time lake build --wfail
  lake env lean Audit.lean > axioms.txt
  if grep -Ev " (does not depend on any axioms|depends on axioms: \[propext(, Classical.choice, Quot.sound)?\])$" axioms.txt; then exit 1; fi
  grep -h '^theorem ' KFull/*.lean | awk '{print $2}' | sort > names
  awk '/^#print axioms / {print $3}' Audit.lean | awk -F. '{print $NF}' | sort > checked
  diff -u names checked
  test "$(wc -l < axioms.txt)" -eq "$(wc -l < names)"
  wc -l axioms.txt
)
diff -u verify/axioms.txt "$work/axioms.txt"
cp paper/main.tex "$work"
(
  cd "$work"
  for i in 1 2 3; do
    pdflatex -halt-on-error -interaction=nonstopmode main.tex > "pass$i" || { tail -60 "pass$i"; exit 1; }
  done
  pdftotext -layout main.pdf main.txt
  if grep -En 'Warning|Overfull|Underfull|^!|Missing character' main.log || grep -En '[~—–]|--|\?\?' main.tex main.txt; then exit 1; fi
  pdfinfo main.pdf | grep -Ex 'Author:[[:space:]]+Lluis Eriksson'
  grep -F 'Output written' main.log
)
cmp "$work/main.pdf" paper/main.pdf
sha256sum --check SHA256SUMS
