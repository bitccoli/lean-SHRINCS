"""Check pinned Python base_2b source and compare its exact loop with Lean."""
import argparse
import ast
import hashlib
from pathlib import Path
import random
import subprocess

from generate_vectors import BIP, BIP_SOURCE, git_file, load_bip


EXPECTED_SOURCE_SHA256 = {
    "ceildiv": "47aabe6d651b2803a4cdeeb30c9b6732977e5156d8a2f05355dfd428742e2398",
    "base_2b": "d5e49d40393e9b5d71eabc6dac1554e0ee2c35b7b6185213e9efbf9cad3d2341",
}
ROOT = Path(__file__).resolve().parents[1]


def check_source(source):
    source = source.decode()
    functions = {
        node.name: node
        for node in ast.parse(source).body
        if isinstance(node, ast.FunctionDef) and node.name in EXPECTED_SOURCE_SHA256
    }
    assert functions.keys() == EXPECTED_SOURCE_SHA256.keys()
    for name, expected in EXPECTED_SOURCE_SHA256.items():
        fragment = ast.get_source_segment(source, functions[name])
        actual = hashlib.sha256(fragment.encode()).hexdigest()
        assert actual == expected, f"pinned Python {name} source changed"


def cases():
    rng = random.Random(0xB2B)
    for width, count in ((4, 32), (4, 3), (13, 10), (13, 2), (1, 17), (17, 5)):
        for length in (0, 1, 2, (width * count + 7) // 8):
            yield bytes(rng.getrandbits(8) for _ in range(length)), width, count
    for byte in (0, 1, 127, 255):
        for width in (4, 13):
            yield bytes([byte]), width, 3


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--bips", type=Path, required=True)
    args = parser.parse_args()
    source = git_file(args.bips, BIP, BIP_SOURCE)
    check_source(source)
    reference = load_bip(args.bips)
    subprocess.run(["lake", "build", "pythonBase2b"], cwd=ROOT, check=True)
    binary = ROOT / ".lake/build/bin/pythonBase2b"
    count = 0
    for data, width, output_count in cases():
        command = [str(binary), str(width), str(output_count), *(str(b) for b in data)]
        actual = subprocess.check_output(command, text=True).strip()
        expected = ",".join(map(str, reference.base_2b(data, width, output_count)))
        assert actual == expected, (data, width, output_count, actual, expected)
        count += 1
    print(f"Pinned source matched. {count} exact-loop Lean and Python cases matched.")


if __name__ == "__main__":
    main()
