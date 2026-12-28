#!/usr/bin/env bash
# Copyright (C) Dave Goel 2026--now. See LICENSE.
# Version 1.00. Build the solution, verify its axiom reports and compare all statements.
set -euo pipefail
cd -- "$(dirname -- "$0")/.."
if [[ ${1-} == --test ]]; then
  test -s RegistrySolution.lean
  test -s RegistryChallenge.lean
  test -s comparator.json
  test "$(grep -c '^#print axioms ' PrintAxioms.lean)" = 7
  exit 0
fi
python3 - <<'PY'
from pathlib import Path
import re

def main():
    sources = sorted(Path(".").glob("*.lean")) + sorted(Path("BlockMax").rglob("*.lean"))
    for source in sources:
        if source == Path("RegistryChallenge.lean"):
            continue
        if re.search(r"\b(sorry|admit|axiom|native_decide)\b", source.read_text()):
            raise SystemExit(f"Unexpected assumption or unchecked evaluation in {source}")

if __name__ == "__main__":
    main()
PY
lake build RegistrySolution
probe=$(lake env lean PrintAxioms.lean)
printf '%s\n' "$probe"
python3 - "$probe" <<'PY'
import json
from pathlib import Path
import re
import sys

def main():
    expected = json.loads(Path("comparator.json").read_text())["theorem_names"]
    reports = dict(re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", sys.argv[1]))
    if len(expected) != 7 or set(reports) != set(expected):
        raise SystemExit("Incomplete axiom report")
    for name, report in reports.items():
        extra = {key.strip() for key in report.split(",")} - {"propext", "Classical.choice", "Quot.sound"}
        if extra:
            raise SystemExit(f"Unexpected axioms in {name}: {extra}")

if __name__ == "__main__":
    main()
PY
lake --no-cache comparator --config=comparator.json
