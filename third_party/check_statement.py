"""Verify the port, with optional byte comparison against two upstream files."""
from hashlib import sha256
from pathlib import Path
import sys
import urllib.request

ROOT = Path(__file__).resolve().parents[1]
UPSTREAM = {
    "Defs": ("https://raw.githubusercontent.com/google-deepmind/formal-papers-2024/"
             "386f845dce130a8604f86e8df99303918c544a9f/arxiv/2411.04990/"
             "Papers/arxiv_2411_04990/Defs.lean"),
    "Tau": ("https://raw.githubusercontent.com/TauCetiProject/TauCeti/"
            "d91980bdc255e6e50506be147ad9bcb88eb9fcc0/"
            "TauCeti/Probability/Distributions/Uniform/Sphere/Basic.lean")
}
# First and last upstream line, first local line, SHA-256 of exact declaration.
PARTS = [
    ("Tau", 72, 80, 26, "880d7c5ca09fdde69c7aa7ea6e3ce765ad292ac6a40ff6e196123debd712f535"),
    ("Defs", 101, 103, 40, "15bdf941f0b444d6fa060cbebf59469416f0a0dc6f75991eb14686eb4c75a7ba"),
    ("Defs", 155, 157, 44, "493bab3dc50760bacb4e9f0d043dcf0d24a12f4117a3d861a43456d9eb09e7a3"),
    ("Defs", 231, 233, 48, "63c2abdb2c06600b79acde9b58aa4de423c789517aec5c6f6d8b2890325c4bdc"),
    ("Defs", 248, 254, 52, "4cbee9afa5e0b2918b51373dc2f4e6564001e4a9646e8d6de31ab9b428c87c06"),
    ("Defs", 269, 273, 60, "4f554480ffa811f8efe60bf1f308a65270b19be95e2584e3bf6c4248f4f80652"),
    ("Defs", 691, 711, 66, "d58305d6290cc02821e4d8e3012822c46ac71e6012c8c5e7c68920cd621a8b77"),
]


def check(upstream):
    local = (ROOT / "DeepMindStatement.lean").read_text(encoding="utf-8").splitlines()
    for name, a, b, start, digest in PARTS:
        part = "\n".join(local[start-1:start+b-a])
        if sha256(part.encode()).hexdigest() != digest:
            raise SystemExit(f"Definition drift at line {start} ({name} {a}-{b})")
        if upstream and part != "\n".join(upstream[name].splitlines()[a-1:b]):
            raise SystemExit(f"Different source at {name} {a}-{b}")
        print(f"{name} {a}-{b} matches local lines {start}-{start+b-a}")
    original = local[65:86]
    expected = original.copy()
    expected[0] = expected[0].replace("def Conjecture", "def SymmetricConjecture")
    expected.insert(4, "    (matrixToCLM V).toLinearMap.IsSymmetric →")
    if local[88:110] != expected:
        raise SystemExit("Unexpected change to the symmetric statement")
    print("Only the name and one symmetry premise differ.")


if __name__ == "__main__":
    files = {}
    if sys.argv[1:] == ["--online"]:
        for name, url in UPSTREAM.items():
            with urllib.request.urlopen(url, timeout=60) as response:
                files[name] = response.read().decode("utf-8")
    elif len(sys.argv) == 3:
        files = {k: Path(p).read_text(encoding="utf-8") for k, p in zip(UPSTREAM, sys.argv[1:])}
    elif len(sys.argv) > 1:
        raise SystemExit("Use no arguments, --online, or paths to Defs.lean and TauCeti Basic.lean")
    check(files)
