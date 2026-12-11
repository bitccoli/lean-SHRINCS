"""Integration check on a temporary software TPM. Requires swtpm and tpm2-tools."""
from contextlib import contextmanager
from pathlib import Path
import subprocess
import sys
import tempfile
import time

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "Integration"))
from tpm_wallet import Counter, reserve_and_sign


@contextmanager
def software_tpm(folder):
    socket = folder / "tpm.sock"
    transport = f"swtpm:path={socket}"
    args = ["swtpm", "socket", "--tpm2", "--tpmstate", f"dir={folder}",
            "--server", f"type=unixio,path={socket}",
            "--ctrl", f"type=unixio,path={socket}.ctrl", "--flags", "not-need-init,startup-clear"]
    process = subprocess.Popen(args)
    try:
        for _ in range(100):
            if process.poll() is not None:
                raise RuntimeError("software TPM exited during startup")
            if socket.exists() and subprocess.run(
                ["tpm2_getcap", "-T", transport, "properties-fixed"], capture_output=True
            ).returncode == 0:
                break
            time.sleep(0.05)
        else:
            raise RuntimeError("software TPM did not become ready")
        yield transport
    finally:
        process.terminate()
        process.wait(timeout=10)


def main():
    index = "0x1500016"
    with tempfile.TemporaryDirectory() as tmp:
        folder = Path(tmp)
        with software_tpm(folder) as transport:
            subprocess.run(["tpm2_nvdefine", "-T", transport, "-C", "o", "-s", "8",
                            "-a", "authread|authwrite|nt=counter", index], check=True)
            device = Counter(index, transport)
            device.increment()  # Initialize the newly defined emulator NV index.
            start = device.read()
            assert reserve_and_sign(device, lambda before, after: (before, after)) == (start, start+1)
            def crash(*_):
                raise OSError("simulated signer crash")
            try:
                reserve_and_sign(device, crash)
            except OSError:
                pass
            assert device.read() == start+2
        with software_tpm(folder) as transport:
            device = Counter(index, transport)
            assert device.read() == start+2
            assert reserve_and_sign(device, lambda before, after: before) == start+2
    print("Software TPM retained both increments after restart and issued a new ticket.")


if __name__ == "__main__":
    main()
