#!/usr/bin/env bash
# Run in a trusted checkout via lake env bash audit/check.sh [--external] [--controls]
set -euo pipefail
cd "$(dirname "$0")/.."
external=0
controls=0
for arg in "$@"; do
  case "$arg" in
    --external) external=1 ;;
    --controls) controls=1 ;;
    *) echo "Unknown option $arg" >&2; exit 2 ;;
  esac
done
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
export LEAN_PATH="$tmp${LEAN_PATH:+:$LEAN_PATH}"
lean --version
python3 - <<'PY'
from hashlib import sha256
from pathlib import Path
from unicodedata import category

paths = [Path(p) for p in ("lean-toolchain", "lakefile.toml", "lake-manifest.json",
         "third_party/check_statement.py", "audit/check.sh", "audit/nanoda.json")]
for path in paths + sorted(Path().glob("*.lean")) + sorted(Path("audit").glob("*.lean")):
    data = path.read_bytes()
    for i, c in enumerate(data.decode("utf-8")):
        if c not in " \t\r\n" and category(c) in {"Cf", "Cc", "Zl", "Zp", "Zs"}:
            raise SystemExit(f"{path}: unexpected U+{ord(c):04X} at offset {i}")
    print(sha256(data).hexdigest(), path)
PY
python3 third_party/check_statement.py
flags=(-t0 -DwarningAsError=true)
# The comparison statement elaborates in a fresh process before the proof.
compile_audit () {
  lean "${flags[@]}" --root=audit -o "$tmp/$1.olean" "audit/$1.lean"
}
compile_audit Specification
for name in SymmetricConjecture2 DeepMindStatement DeepMindBridge; do
  lean "${flags[@]}" -o "$tmp/$name.olean" "$name.lean"
done
for name in CheckPaper AllTime Witness; do
  compile_audit "$name"
done
inspect () {
  lean "${flags[@]}" --run audit/InspectModules.lean "$1"
}
inspect "$tmp"

if ((controls)); then
  # Temporary copies only. Both variants should compile with the same axiom
  # report for the target. Rejection must then occur for the expected reason.
  bad="$tmp/control"
  mkdir "$bad"
  cp "$tmp/SymmetricConjecture2.olean" "$tmp/DeepMindStatement.olean" "$bad/"
  bridge=Papers.arxiv_2411_04990.symmetric_multi_top
  test_variant () {
    lean "${flags[@]}" --root="$bad" -o "$bad/DeepMindBridge.olean" \
      "$bad/DeepMindBridge.lean" >"$bad/compile.log"
    grep -Fqx "'$bridge' depends on axioms: [propext, Classical.choice, Quot.sound]" "$bad/compile.log"
  }
  expect_rejection () {
    if inspect "$bad" >"$bad/replay.log" 2>&1; then
      echo "Unexpected acceptance" >&2
      exit 1
    fi
    grep -Fq "$1" "$bad/replay.log" || { cat "$bad/replay.log" >&2; exit 1; }
    echo "Expected rejection by InspectModules.lean — $1"
  }
  sed 's/theorem symmetric_multi_top (d n/theorem symmetric_multi_top (_extra : False) (d n/' \
    DeepMindBridge.lean >"$bad/DeepMindBridge.lean"
  test_variant
  lean "${flags[@]}" --run ReplayProof.lean "$bad/DeepMindBridge.olean" bridge >"$bad/legacy.log"
  grep -Fqx "Kernel replay passed for $bridge." "$bad/legacy.log"
  echo "Control with an extra False premise passed compilation, target axiom check and original replay."
  expect_rejection "Wrong type for $bridge"
  cp DeepMindBridge.lean "$bad/"
  printf '\naxiom unusedControl : True\n' >>"$bad/DeepMindBridge.lean"
  test_variant
  expect_rejection "Local axiom unusedControl"
  cp DeepMindBridge.lean "$bad/"
  printf '\ntheorem unusedHole : True := by sorry\n' >>"$bad/DeepMindBridge.lean"
  # Only this deliberately incomplete copy is allowed to compile with a warning.
  lean -t0 --root="$bad" -o "$bad/DeepMindBridge.olean" "$bad/DeepMindBridge.lean" \
    >"$bad/compile.log" 2>&1
  grep -Fqx "'$bridge' depends on axioms: [propext, Classical.choice, Quot.sound]" "$bad/compile.log"
  expect_rejection "Unapproved transitive axiom sorryAx"
fi

if ((external)); then
  exporter="${LEAN4EXPORT:-lean4export}"
  checker="${NANODA_BIN:-nanoda_bin}"
  core=CSA.symmetric_conjecture_two
  bridge=Papers.arxiv_2411_04990.symmetric_multi_top
  check_export () {
    local module="$1"
    shift
    echo "Exporting from $module — $*"
    "$exporter" "$module" -- "$@" >"$tmp/export.ndjson"
    # Ask the checker to look up every root as well as check the entire export.
    python3 - "$@" >"$tmp/config.json" <<'PY'
import json, sys
with open("audit/nanoda.json", encoding="utf-8") as f:
    config = json.load(f)
config["pp_declars"] = sys.argv[1:]
json.dump(config, sys.stdout)
PY
    "$checker" "$tmp/config.json" <"$tmp/export.ndjson" >"$tmp/result"
    for goal in "$@"; do
      grep -Fq "theorem $goal " "$tmp/result" || { echo "Missing $goal" >&2; exit 1; }
    done
    grep -A1 '^axiom ' "$tmp/result" | sed '/^--$/d; /^$/d'
    grep -Ex 'Checked [0-9]+ declarations with no errors' "$tmp/result" || {
      tail -10 "$tmp/result" >&2
      exit 1
    }
  }
  check_export DeepMindBridge "$core" "$bridge"
  if ((controls)); then
    # In a disposable copy replace the last theorem's proof with its type.
    ulimit -c 0
    python3 - "$tmp/export.ndjson" <<'PY'
import json, sys
with open(sys.argv[1], "r+b") as f:
    f.seek(-4096, 2)
    start = f.tell()
    data = f.read().rstrip(b"\n")
    pos = data.rindex(b"\n") + 1
    obj = json.loads(data[pos:])
    obj["thm"]["value"] = obj["thm"]["type"]
    f.seek(start + pos)
    f.write(json.dumps(obj).encode() + b"\n")
    f.truncate()
PY
    if "$checker" "$tmp/config.json" <"$tmp/export.ndjson" >"$tmp/invalid.log" 2>&1; then
      echo "Unexpected acceptance of an ill-typed proof" >&2
      exit 1
    fi
    grep -Fq 'assertion failed: self.def_eq(u, v)' "$tmp/invalid.log" || {
      tail -10 "$tmp/invalid.log" >&2
      exit 1
    }
    echo "Expected rejection by Nanoda — type mismatch in altered proof term."
  fi
  check_export Witness "$core" "$bridge" AttentionAudit.core_checked \
    AttentionAudit.mass_one AttentionAudit.positive_denominator AttentionAudit.paper \
    AttentionAudit.all_time AttentionAudit.Example.specialized AttentionAudit.Example.positive_measure_without_half_space
fi
echo "All requested checks passed (external=$external, controls=$controls)."
