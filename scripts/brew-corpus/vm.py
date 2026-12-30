#!/usr/bin/env -S python3 -I
"""Run disposable macOS guests that have no network.

  vm.py clone BASE NAME       copy-on-write clone
  vm.py memory NAME GB        how much memory it gets, before it runs
  vm.py run NAME [--share DIR] [--proxy --allow FILE --log FILE]
                              boot in the foreground until the guest stops
  vm.py wait NAME             until the guest agent answers
  vm.py exec NAME CMD...      run a command in the guest
  vm.py stop NAME / delete NAME

The guest's Ethernet device is one end of a socketpair and this process
discards whatever arrives on the other, so the guest can reach neither the
host nor the LAN. `exec` goes over virtio-vsock, which only the host can open.
With --proxy the guest gets the filtered HTTP proxy in proxy.py, over vsock
too. --share is attached read-only; there is no writable share.

Tart runs with an empty environment, so no host variable (tokens, telemetry
endpoints) reaches it. TART and BREW_CORPUS override the locations.
"""
import argparse, os, socket, subprocess, sys, threading, time
from pathlib import Path

ROOT = Path(os.environ.get("BREW_CORPUS", Path.home() / "brew-corpus"))
TART = os.environ.get("TART", str(ROOT / "dl/tart/x/tart.app/Contents/MacOS/tart"))
ENV = {"HOME": str(ROOT / "tart-user"), "PATH": "/usr/bin:/bin:/usr/sbin:/sbin",
       "TART_HOME": str(ROOT / "tart-home"), "TART_NO_AUTO_PRUNE": "1"}
VSOCK_PORT = 5000


def tart(*args, **kwargs):
    return subprocess.run([TART, *args], env=ENV, **kwargs)


def vsock_path(name):
    return ROOT / "tart-home/vms" / name / f"vsock-{VSOCK_PORT}.sock"


def drain(sock):
    while True:
        try:
            if not sock.recv(65536):
                return
        except OSError:
            return


def run(args):
    ours, guest = socket.socketpair(socket.AF_UNIX, socket.SOCK_DGRAM)
    for end in (ours, guest):
        end.setsockopt(socket.SOL_SOCKET, socket.SO_SNDBUF, 1 << 20)
        end.setsockopt(socket.SOL_SOCKET, socket.SO_RCVBUF, 1 << 21)
    command = [TART, "run", args.name, "--no-graphics", "--no-audio", "--no-clipboard",
               "--no-usb-accessories", f"--net-fd={guest.fileno()}"]
    if args.share:
        share = Path(args.share).resolve(strict=True)
        command.append(f"--dir=input:{share}:ro")
    if args.proxy:
        command.append(f"--vsock-socket={VSOCK_PORT}")
    child = subprocess.Popen(command, env=ENV, pass_fds=[guest.fileno()], stdin=subprocess.DEVNULL)
    guest.close()
    threading.Thread(target=drain, args=(ours,), daemon=True).start()
    proxy = None
    if args.proxy:
        proxy = subprocess.Popen(
            [sys.executable, "-I", str(Path(__file__).with_name("proxy.py")), str(vsock_path(args.name)),
             "--allow", args.allow, "--log", args.log],
            env={"PATH": ENV["PATH"]}, stdin=subprocess.DEVNULL)
    try:
        return child.wait()
    except KeyboardInterrupt:
        child.terminate()
        return child.wait()
    finally:
        if proxy:
            proxy.kill()


def wait(name, limit=240):
    end = time.monotonic() + limit
    while time.monotonic() < end:
        try:
            if tart("exec", name, "/usr/bin/true", capture_output=True, timeout=15).returncode == 0:
                return 0
        except subprocess.TimeoutExpired:
            pass
        time.sleep(1)
    print(f"{name}: no answer from the guest agent in {limit} s", file=sys.stderr)
    return 1


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = parser.add_subparsers(dest="action", required=True)
    clone = sub.add_parser("clone"); clone.add_argument("base"); clone.add_argument("name")
    memory = sub.add_parser("memory"); memory.add_argument("name"); memory.add_argument("gb", type=int)
    boot = sub.add_parser("run"); boot.add_argument("name"); boot.add_argument("--share")
    boot.add_argument("--proxy", action="store_true"); boot.add_argument("--allow"); boot.add_argument("--log")
    for action in ("wait", "stop", "delete"):
        sub.add_parser(action).add_argument("name")
    execute = sub.add_parser("exec"); execute.add_argument("name")
    execute.add_argument("command", nargs=argparse.REMAINDER)
    args = parser.parse_args()
    os.makedirs(ENV["HOME"], exist_ok=True)
    if args.action == "run":
        if args.proxy and not (args.allow and args.log):
            parser.error("--proxy needs --allow and --log")
        return run(args)
    if args.action == "wait":
        return wait(args.name)
    if args.action == "clone":
        return tart("clone", args.base, args.name).returncode
    if args.action == "memory":
        return tart("set", args.name, "--memory", str(args.gb << 10)).returncode
    if args.action == "exec":
        return tart("exec", "-i", args.name, *args.command).returncode
    return tart(args.action, args.name).returncode


if __name__ == "__main__":
    sys.exit(main())
