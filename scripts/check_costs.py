"""Compare Lean against the committed BIP table and meter each Python SHA-256 call."""
import argparse
from pathlib import Path
import re
import subprocess
import sys
import tempfile
from unittest.mock import patch

from generate_vectors import BIP, git_file, load_bip

ROOT = Path(__file__).resolve().parents[1]


def measure(bip, message, sig, ctx, pk):
    cold = cached = 0
    original = bip.sha256

    def counted(data):
        nonlocal cold, cached
        caller = sys._getframe(1).f_code.co_name
        blocks = (len(data) + 72) // 64
        if caller in {"F", "H", "H_grind", "T_sf", "T_sl", "T_k"}:
            assert data.startswith(pk[:16] + bytes(48))
            cached += blocks - 1
        elif caller in {"H_msg_sf", "H_msg_sl"}:
            cached += blocks
        else:
            raise ValueError(f"unclassified SHA-256 call from {caller}")
        cold += blocks
        return original(data)

    with patch.object(bip, "sha256", counted):
        accepted = bip.shrincs_verify(message, sig, ctx, pk)
    return accepted, cached, cold


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--bips", required=True, type=Path)
    args = parser.parse_args()
    draft = git_file(args.bips, BIP, "bip-XXXX.md").decode()
    limits = [re.search(fr"CONST START {path}_VERIFY_COMPRESSIONS_{bound} -->([0-9]+)", draft)[1]
              for path in ("STATEFUL", "STATELESS") for bound in ("MIN", "MAX")]
    bip = load_bip(args.bips)
    message, ctx = bytes(range(32)), b""
    sk, pk = bip.shrincs_keygen(bytes(range(48)), bytes([0, 255]))
    shallow = bip.shrincs_sign(message, ctx, sk, 0, None)
    deep = bip.shrincs_sign(message, ctx, sk, 255, None)
    slh = bip.shrincs_sign(message, ctx, sk, None, None)
    cases = [("shallow", shallow, True), ("deep", deep, True), ("stateless", slh, True),
             ("truncated", slh[:-1], False), ("root", shallow[:-1] + bytes([shallow[-1] ^ 1]), False)]
    # For a depth-one signature the two-byte grinding counter starts at offset 18.
    for counter in range(65536):
        edited = shallow[:18] + counter.to_bytes(2, "big") + shallow[20:]
        if measure(bip, message, edited, ctx, pk)[:2] == (False, 5):
            cases.append(("grind", edited, False))
            break
    else:
        raise ValueError("no failing grinding counter in the reference fixture")
    with tempfile.TemporaryDirectory() as temp:
        out = Path(temp)
        (out / "message").write_bytes(message)
        (out / "pk").write_bytes(pk)
        (out / "limits").write_text(" ".join(limits))
        rows = []
        for name, sig, expected in cases:
            ok, cached, cold = measure(bip, message, sig, ctx, pk)
            if ok != expected:
                raise ValueError(f"unexpected Python verdict for {name}")
            (out / name).write_bytes(sig)
            rows.append(f"{name} {str(ok).lower()} {cached} {cold}")
        (out / "cases").write_text("\n".join(rows))
        subprocess.run(["lake", "exe", "phase5Costs", temp], cwd=ROOT, check=True)


if __name__ == "__main__":
    main()
