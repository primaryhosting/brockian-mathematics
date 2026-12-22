#!/usr/bin/env bash
# Run the selected project's pinned Lean Comparator and both bundled replay
# kernels, using only a temporary copy of the registry configuration.
set -euo pipefail

usage() {
    printf 'Usage: %s [--trusted-local] PROJECT [CONFIG]
' "$0" >&2
}

sandbox_options=()
if [ "${1:-}" = "--trusted-local" ]; then
    # For source reviewed locally, in environments with an outer sandbox that
    # cannot provide the Comparator bubblewrap network namespace.
    sandbox_options+=(--inadvisably-no-sandbox)
    shift
fi
if [ "$#" -lt 1 ] || [ "$#" -gt 2 ]; then
    usage
    exit 2
fi
project=$1
source_config=${2:-exact-pentagon-recovery.comparator.json}
cd "$project"
toolchain=$(tr -d '[:space:]' < lean-toolchain)
prefix=$(lean --print-prefix)
for tool in lake leanexport leanchecker nanoda_bin con-ron; do
    if [ ! -x "$prefix/bin/$tool" ]; then
        printf 'error: %s does not bundle %s
' "$toolchain" "$tool" >&2
        exit 1
    fi
done
if [ "${#sandbox_options[@]}" -eq 0 ]; then
    command -v bwrap >/dev/null
fi

protected_config=$(mktemp "${TMPDIR:-/tmp}/palomar-local-comparator.XXXXXX")
trap 'rm -f "$protected_config"' EXIT
python3 - "$source_config" "$protected_config" "$prefix" <<'PY'
import json
from pathlib import Path
import sys

source_path, output_path, prefix = map(Path, sys.argv[1:])
config = json.loads(source_path.read_text(encoding="utf-8"))
if not isinstance(config, dict):
    raise SystemExit(f"error: {source_path} must contain a JSON object")
if "external_kernels" in config:
    raise SystemExit(f"error: {source_path}: external_kernels is not a submitter field")
config.pop("enable_nanoda", None)
config["external_kernels"] = {
    "nanoda": [str(prefix / "bin" / "nanoda_bin")],
    "con-ron": [str(prefix / "bin" / "con-ron")],
}
output_path.write_text(json.dumps(config, indent=2) + "\n", encoding="utf-8")
PY
printf 'Lean toolchain %s\n' "$toolchain"
if [ "${#sandbox_options[@]}" -ne 0 ]; then
    printf 'Trusted-local Comparator run in the outer executor sandbox. Palomar CI has a separate isolation boundary.\n' >&2
fi
lake comparator "${sandbox_options[@]}" --config "$protected_config"
