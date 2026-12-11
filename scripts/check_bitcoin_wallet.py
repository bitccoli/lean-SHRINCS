"""Exercise the binary Bitcoin adapter against the pinned BIP and model device failures."""
import argparse
from pathlib import Path
import subprocess
import sys
import tempfile

from generate_vectors import load_bip

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "Integration"))
from tpm_wallet import reserve_and_sign


class Device:
    def __init__(self, value=0):
        self.value = value

    def read(self):
        return self.value

    def increment(self):
        self.value += 1


def failure(callback, error):
    try:
        callback()
    except error:
        return
    raise AssertionError("expected failure")


def device_tests():
    device = Device()
    receipts = []
    def record(before, after):
        receipts.append((before, after))
    def crash(*_):
        raise OSError("simulated power loss")
    failure(lambda: reserve_and_sign(device, crash), OSError)
    reserve_and_sign(device, record)

    class Interleaved:
        read = device.read

        def increment(self):
            device.increment()
            reserve_and_sign(device, record)
    failure(lambda: reserve_and_sign(Interleaved(), record), ValueError)
    reserve_and_sign(device, record)
    assert receipts == [(1, 2), (3, 4), (4, 5)]

    class LostAck(Device):
        def increment(self):
            super().increment()
            crash()
    lost = LostAck()
    failure(lambda: reserve_and_sign(lost, record), OSError)
    assert lost.value == 1
    failure(lambda: reserve_and_sign(Device(2**64 - 1), record), ValueError)


def compare(bip, binary, folder):
    msg = b"\x00bitcoin wire\xff"
    def file(name, data):
        path = folder / name
        path.write_bytes(data)
        return path
    message = file("msg", msg)
    entropy = bytes(range(48))
    seed_file = file("entropy", entropy)
    for shape in (0, 1):
        ctx = b"\x00\xffSHRINCS" if shape == 0 else bytes(range(255))
        context = file("ctx", ctx)
        layout = bytes([shape, 2])
        sk, pk = bip.shrincs_keygen(entropy, layout)
        native = subprocess.run([binary, "keygen", seed_file, file("layout", layout)],
                                capture_output=True, check=True).stdout
        assert native == sk
        private = file("key", native)
        exported = subprocess.run([binary, "import-key", private],
                                  capture_output=True, check=True).stdout
        assert exported == pk
        def sign(before, after):
            return subprocess.run([binary, "sign-committed", message, context, private,
                                   str(before), str(after)], capture_output=True, check=True).stdout
        def verify(content, message_bytes=msg, context_bytes=ctx, public_key=pk):
            code = subprocess.run([binary, "verify", file("verify-msg", message_bytes),
                                   file("sig", content), file("verify-ctx", context_bytes),
                                   file("verify-pk", public_key)]).returncode
            expected = bip.shrincs_verify(message_bytes, content, context_bytes, public_key)
            assert code == (0 if expected else 1)
            return expected
        device = Device()
        for q in range(2):
            actual = reserve_and_sign(device, sign)
            assert actual == bip.shrincs_sign(msg, ctx, sk, q, None)
            assert verify(actual)
        def sign_stateless(context_file, key_file, *args):
            return subprocess.run([binary, "sign-stateless", message, context_file, key_file, *args],
                                  capture_output=True)

        def compare_stateless(randomness, *args):
            result = sign_stateless(context, private, *args)
            result.check_returncode()
            assert len(result.stdout) == 5777 and result.stdout[0] == 255
            assert result.stdout == bip.shrincs_sign(msg, ctx, sk, None, randomness)
            assert verify(result.stdout)
            return result.stdout

        stateless = compare_stateless(None)
        randomness = bytes(reversed(range(16)))
        compare_stateless(randomness, file("randomness", randomness))
        for result in (
            sign_stateless(context, private, file("short-randomness", bytes(15))),
            sign_stateless(context, private, file("long-randomness", bytes(17))),
            sign_stateless(file("long-context", bytes(256)), private),
            sign_stateless(context, file("short-key", sk[:-1])),
            subprocess.run([binary, "import-key", file("corrupt-key", sk[:-1] + bytes([sk[-1] ^ 1]))],
                           capture_output=True),
        ):
            assert result.returncode != 0 and result.stdout == b""
        for sig in (actual, stateless):
            assert not verify(sig[:-1])
            assert not verify(sig[:-1] + bytes([sig[-1] ^ 1]))
            assert not verify(sig, message_bytes=msg + b"x")
            assert not verify(sig, context_bytes=b"other")
            assert not verify(sig, context_bytes=bytes(256))
            assert not verify(sig, public_key=pk[:-1])
        failure(lambda: sign(0, 2), subprocess.CalledProcessError)
        failure(lambda: sign(10_000, 10_001), subprocess.CalledProcessError)

    for invalid_seed, invalid_layout in (
        (entropy[:-1], bytes([0, 2])),
        (entropy, bytes([2, 2])),
        (entropy, bytes([1, 65])),
    ):
        result = subprocess.run([binary, "keygen", file("bad-entropy", invalid_seed),
                                 file("bad-layout", invalid_layout)], capture_output=True)
        assert result.returncode != 0 and result.stdout == b""


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--bips", required=True, type=Path)
    args = parser.parse_args()
    device_tests()
    bip = load_bip(args.bips)
    subprocess.run(["lake", "build", "bitcoinShrincs"], cwd=ROOT, check=True)
    with tempfile.TemporaryDirectory() as tmp:
        compare(bip, ROOT / ".lake/build/bin/bitcoinShrincs", Path(tmp))
    print("Both layouts matched pinned Python for key generation, import and all signing modes.")
    print("Malformed inputs, interleaving and crash cases passed.")


if __name__ == "__main__":
    main()
