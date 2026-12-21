#!/usr/bin/env bash
# Run from the project root using lake env bash verify.sh
set -euo pipefail
tmpdir="$(mktemp -d)"
trap 'rm -rf "$tmpdir"' EXIT
base="SymmetricConjecture2"
lean --version
files=("$base.lean" ReplayProof.lean DeepMindStatement.lean DeepMindBridge.lean)
if command -v sha256sum >/dev/null 2>&1; then
  sha256sum "${files[@]}"
else
  shasum -a 256 "${files[@]}"
fi
python3 third_party/check_statement.py
# Always import the freshly built modules first, even after a previous lake build.
export LEAN_PATH="$tmpdir${LEAN_PATH:+:$LEAN_PATH}"
check_module () {
  local name="$1" goal="$2" mode="$3"
  echo "Checking $name.lean with warnings treated as errors."
  lean -DwarningAsError=true -o "$tmpdir/$name.olean" "$name.lean" | tee "$tmpdir/$name.log"
  if [[ -n "$goal" ]]; then
    grep -Fqx "'$goal' depends on axioms: [propext, Classical.choice, Quot.sound]" "$tmpdir/$name.log"
  fi
  if [[ -n "$mode" ]]; then
    lean -DwarningAsError=true --run ReplayProof.lean "$tmpdir/$name.olean" "$mode"
  else
    lean -DwarningAsError=true --run ReplayProof.lean "$tmpdir/$name.olean"
  fi
}
check_module "$base" CSA.symmetric_conjecture_two ""
check_module DeepMindStatement "" statement
check_module DeepMindBridge Papers.arxiv_2411_04990.symmetric_multi_top bridge
echo "Verification passed."
