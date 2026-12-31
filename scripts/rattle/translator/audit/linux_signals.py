"""Check Linux signal support in the stock standard library and its syscall contracts."""
from hashlib import sha256
import json
from pathlib import Path
import re
import subprocess
import tempfile

from linux_fd import WORKSPACE, prove

HERE = Path(__file__).parent
SUPPORTED = [1, 2, 3, 10, 12, 15, 28]


def mask(number):
    return list((1 << (number - 1)).to_bytes(8, "little"))


def check_subscription(output, trace):
    expected = "".join(f"signal {n}\n" for n in SUPPORTED) + "subscription checked\n"
    calls = [re.sub(r"\s+", " ", line) for line in trace.splitlines()]
    # The runtime probes the kernel with an invalid mask operation at startup.
    probe = "rt_sigprocmask(0x3 /* SIG_??? */, [], NULL, 8) = -1 EINVAL (Invalid argument)"
    if calls and calls[0] == probe:
        calls.pop(0)
    if len(calls) != 4 or output != expected:
        raise ValueError("unexpected signal subscription")
    opened = re.fullmatch(r"signalfd4\(-1, \[USR1\], 8, SFD_CLOEXEC\) = (\d+)", calls[0])
    if (not opened or calls[1] != "rt_sigprocmask(SIG_BLOCK, [USR1], NULL, 8) = 0"
            or calls[2] != f"close({opened[1]}) = 0"
            or not re.fullmatch(r"clone\(.*\bCLONE_THREAD\b.*\) = [1-9]\d*", calls[3])):
        raise ValueError("expected one subscription before starting a thread")


def run(folder, name, source, calls):
    program = prove(folder, name, source)
    log = folder / f"{name}.trace"
    invoked = subprocess.run(["strace", "-qq", "-o", log, "-e", f"trace={calls}", program],
                             check=True, timeout=20, capture_output=True, text=True, env={"LC_ALL": "C"})
    if invoked.stderr:
        raise ValueError(f"unexpected signal output: {invoked.stderr[:400]}")
    return sha256(program.read_bytes()).hexdigest(), invoked.stdout, log.read_text()

def check_descriptor(output, trace, name):
    opened = re.fullmatch(rf"signalfd4\(-1, \[{re.escape(name)}\], 8, SFD_CLOEXEC\)\s+= \d+\n", trace)
    if not opened or output != "open\n":
        raise ValueError("unexpected signalfd creation")


def compare():
    subscriber = (HERE / "linux_signals.rs").read_text()
    fd = (HERE / "linux_signalfd.rs").read_text()
    if fd.count(str(mask(10))) != 1:
        raise ValueError("review signal descriptor template")
    digests = {}
    with tempfile.TemporaryDirectory(prefix="linux_signals_", dir=WORKSPACE) as folder:
        root = Path(folder)
        digests["subscription"], output, calls = run(
            root, "subscription", subscriber, "rt_sigprocmask,signalfd4,close,clone,clone3")
        check_subscription(output, calls)
        for number, name in [(10, "USR1"), (40, "RT_8")]:
            source = fd.replace(str(mask(10)), str(mask(number)))
            digests[name], output, calls = run(root, f"descriptor{number}", source, "signalfd4")
            check_descriptor(output, calls, name)
        for number in (7, 29):
            source = fd.replace(str(mask(10)), str(mask(number)))
            # These mutations preserve the type, command, length and flags.
            cells = " ∷ (".join(map(str, mask(number))) + " ∷ []" + ")" * 7
            witness = "bytes_2 = { now = " + cells + "; }"
            prove(root, f"rejected{number}", source, ("signalfd4-fd-requires-clause-may_start", witness))
    return dict(verdict_sha256=digests, signal_numbers=SUPPORTED, new_subscription_after_worker="Unsupported",
                descriptor_masks_accepted=[10, 40], descriptor_masks_rejected=[7, 29])


if __name__ == "__main__":
    print(json.dumps(compare(), sort_keys=True))
