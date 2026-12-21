#!/usr/bin/env bash
# Run from the project root using lake env bash verify.sh
set -euo pipefail
tmpdir="$(mktemp -d)"
trap 'rm -rf "$tmpdir"' EXIT
base="SymmetricConjecture2"
lean --version
if command -v sha256sum >/dev/null 2>&1; then
  sha256sum "$base.lean" ReplayProof.lean
else
  shasum -a 256 "$base.lean" ReplayProof.lean
fi
echo "Checking the complete source, treating warnings as errors."
lean -DwarningAsError=true -o "$tmpdir/$base.olean" "$base.lean" | tee "$tmpdir/lean.log"
grep -Fqx "'CSA.symmetric_conjecture_two' depends on axioms: [propext, Classical.choice, Quot.sound]" "$tmpdir/lean.log"
echo "Replaying the new declarations over the imported environment."
lean -DwarningAsError=true --run ReplayProof.lean "$tmpdir/$base.olean"
echo "Verification passed."
