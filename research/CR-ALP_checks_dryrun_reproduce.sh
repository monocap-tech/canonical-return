#!/usr/bin/env bash
# Rebuild the certificate data from repository files only, run the dry run, and compare.
# usage: bash research/CR-ALP_checks_dryrun_reproduce.sh WORKDIR     (WORKDIR: new or empty)
set -euo pipefail
repo="$(cd "$(dirname "$0")/.." && pwd)"
mkdir -p "$1"; w="$(cd "$1" && pwd)"
mkdir "$w/pkg" "$w/out"
export PYTHONDONTWRITEBYTECODE=1
python3 -B "$repo/src/audits/cr_alp_058_archive/reassemble.py" "$w/pkg/package.zip"   # checks size and sha256
python3 -I -m zipfile -e "$w/pkg/package.zip" "$w/pkg"
for s in 1 2; do
  python3 -B "$repo/research/CR-ALP_checks_dryrun_export.py" "$s" "$repo" "$w/pkg" "$w/out/data$s.json"
done
( cd "$w/out" && sha256sum -c <<'SUMS'
c92babc07824d677dcf24a4f197a47b73c19ea6b4d07f80ad95a6f7e9b558a48  data1.json
ab36ab03de908f4b873107bc600fc39d0484aab866842bba7fffef1cbd4e5d92  data2.json
SUMS
)
for s in 1 2; do
  python3 -B "$repo/research/CR-ALP_checks_dryrun.py" "$s" "$w/out/data$s.json" \
    "$repo/formalization/cr-alp" "$w/out/sector$s.json" > "$w/out/log$s.txt"
  python3 -B - "$w/out/sector$s.json" "$repo/research/CR-ALP_checks_dryrun_sector$s.json" <<'PY'
import json, sys
a, b = (json.load(open(p)) for p in sys.argv[1:3])
a.pop('seconds'); b.pop('seconds')
assert a == b, 'results differ from the recorded ones'
assert a['all_pass'] and len(a['conditions']) == 11
print('sector', a['sector'], 'matches the record; all 11 conditions pass')
PY
done
