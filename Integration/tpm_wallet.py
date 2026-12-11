"""Stateful Bitcoin SHRINCS external signer using a provisioned TPM NV counter."""
import argparse
import subprocess
import sys
from pathlib import Path


class Counter:
    """The caller binds this counter and TPM transport to the key at provisioning."""

    def __init__(self, index, transport):
        self.index = hex(int(index, 0))
        self.transport = transport

    def _command(self, name, *args):
        return subprocess.check_output(
            [name, "-T", self.transport, "-C", self.index, *args, self.index]
        )

    def read(self):
        raw = self._command("tpm2_nvread", "-s", "8")
        if len(raw) != 8:
            raise ValueError("TPM counter must contain eight bytes")
        return int.from_bytes(raw, "big")

    def increment(self):
        self._command("tpm2_nvincrement")


def reserve_and_sign(counter, sign):
    """One invocation owns exactly one acknowledged increment. Never retry signing
    with a cached ticket. After a crash a new invocation increments again."""
    before = counter.read()
    if before == (1 << 64) - 1:
        raise ValueError("hardware counter exhausted")
    counter.increment()
    after = counter.read()
    if after != before + 1:
        raise ValueError("overlapping increment or inconsistent hardware response")
    return sign(before, after)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--tcti", required=True, help="provisioned TPM transport")
    parser.add_argument("--index", required=True, help="provisioned NV counter handle")
    parser.add_argument("--binary", type=Path, required=True)
    for field in ("message", "context", "key"):
        parser.add_argument(field, type=Path)
    args = parser.parse_args()

    def sign(before, after):
        return subprocess.check_output(
            [args.binary.resolve(), "sign-committed", args.message, args.context,
             args.key, str(before), str(after)]
        )

    sys.stdout.buffer.write(reserve_and_sign(Counter(args.index, args.tcti), sign))


if __name__ == "__main__":
    main()
