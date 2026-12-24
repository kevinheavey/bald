#!/usr/bin/env -S python3 -I
"""Filtered HTTP proxy for a guest that has no network.

  proxy.py VSOCK_SOCKET --allow FILE --log FILE

The guest cannot open connections to the host. This process keeps idle
connections to guest/bridge.c, which pairs each with a TCP connection to
127.0.0.1:3128 in the guest and copies bytes. Each then carries one HTTP
proxy request.

FILE lists allowed host names, one per line (`.example.org` also allows
subdomains), and is reread when it changes. Only ports 80 and 443 are allowed.
Every address the name resolves to must be public, and the connection goes to
the address that was checked, so a name cannot lead to the host or the LAN.
"""
import argparse, ipaddress, json, os, socket, threading, time
from urllib.parse import urlsplit

IDLE = 16
MAX_ACTIVE = 256
MAX_HEADER = 64 * 1024


class Refused(Exception):
    pass


class Policy:
    def __init__(self, path):
        self.path, self.stamp, self.names = path, None, set()
        self.lock = threading.Lock()

    def allows(self, host):
        with self.lock:
            stamp = os.stat(self.path).st_mtime_ns
            if stamp != self.stamp:
                with open(self.path) as f:
                    lines = [line.split("#")[0].strip().lower() for line in f]
                self.names, self.stamp = {line for line in lines if line}, stamp
            labels = host.split(".")
            return host in self.names or any("." + ".".join(labels[i:]) in self.names for i in range(len(labels)))


def public_addresses(host, port):
    found = socket.getaddrinfo(host, port, type=socket.SOCK_STREAM)
    for *_, address in found:
        ip = ipaddress.ip_address(address[0].split("%")[0])
        if getattr(ip, "ipv4_mapped", None):
            ip = ip.ipv4_mapped
        if not ip.is_global or ip.is_multicast:
            raise Refused(f"{host} resolves to non-public {ip}")
    return found


def connect(policy, host, port):
    host = host.lower().rstrip(".")
    if port not in (80, 443):
        raise Refused(f"port {port}")
    if not policy.allows(host):
        raise Refused("host not allowed")
    error = None
    for family, kind, proto, _, address in public_addresses(host, port):
        s = socket.socket(family, kind, proto)
        s.settimeout(30)
        try:
            s.connect(address)
            s.settimeout(None)
            return s
        except OSError as e:
            s.close()
            error = e
    raise error or OSError("no address")


def read_header(guest):
    data = b""
    while b"\r\n\r\n" not in data:
        chunk = guest.recv(8192)
        if not chunk:
            return None, b""
        data += chunk
        if len(data) > MAX_HEADER:
            raise Refused("header too long")
    head, _, rest = data.partition(b"\r\n\r\n")
    return head, rest


def pump(source, target, total):
    try:
        while chunk := source.recv(262144):
            target.sendall(chunk)
            total[0] += len(chunk)
    except OSError:
        pass
    try:
        target.shutdown(socket.SHUT_WR)
    except OSError:
        pass


def serve(guest, head, rest, policy, log):
    record = {"time": round(time.time(), 1)}
    remote = None
    try:
        lines = head.decode("latin-1").split("\r\n")
        method, target, version = lines[0].split(" ")
        if method == "CONNECT":
            host, _, port = target.rpartition(":")
            host, port, first = host.strip("[]"), int(port), rest
        else:
            url = urlsplit(target)
            if url.scheme != "http" or not url.hostname:
                raise Refused("not a proxy request")
            host, port = url.hostname, url.port or 80
            # One request per connection, so a second cannot name another host.
            kept = [l for l in lines[1:] if l.split(":")[0].lower() not in
                    ("proxy-connection", "connection", "proxy-authorization", "host")]
            path = (url.path or "/") + (f"?{url.query}" if url.query else "")
            first = "\r\n".join([f"{method} {path} {version}", f"Host: {url.netloc}", *kept,
                                 "Connection: close", "", ""]).encode("latin-1") + rest
        record.update(method=method, host=host, port=port)
        remote = connect(policy, host, port)
        if method == "CONNECT":
            guest.sendall(b"HTTP/1.1 200 Connection established\r\n\r\n")
        if first:
            remote.sendall(first)
        sent, received = [0], [0]
        up = threading.Thread(target=pump, args=(guest, remote, sent), daemon=True)
        up.start()
        pump(remote, guest, received)
        up.join(5)
        record.update(status="ok", sent=sent[0], received=received[0])
    except (Refused, ValueError) as e:
        record.update(status="refused", reason=str(e))
        reply(guest, 403, f"brew-corpus proxy: {e}")
    except OSError as e:
        record.update(status="error", reason=str(e))
        reply(guest, 502, f"brew-corpus proxy: {e}")
    finally:
        for s in (guest, remote):
            if s:
                s.close()
        log(record)


def reply(guest, code, text):
    body = (text + "\n").encode()
    try:
        guest.sendall(f"HTTP/1.1 {code} Refused\r\nContent-Length: {len(body)}\r\nConnection: close\r\n\r\n".encode() + body)
    except OSError:
        pass


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("socket"); parser.add_argument("--allow", required=True); parser.add_argument("--log", required=True)
    args = parser.parse_args()
    policy, lock, active = Policy(args.allow), threading.Lock(), threading.Semaphore(MAX_ACTIVE)
    out = open(args.log, "a", buffering=1)

    def log(record):
        with lock:
            out.write(json.dumps(record) + "\n")

    def worker():
        while True:
            guest = socket.socket(socket.AF_UNIX, socket.SOCK_STREAM)
            try:
                # The bridge confirms each connection. One made while the guest boots may never be.
                guest.settimeout(10)
                guest.connect(args.socket)
                if guest.recv(1) != b"+":
                    raise OSError("not confirmed")
                guest.settimeout(None)
                head, rest = read_header(guest)
            except (OSError, Refused):
                head = None
            if head is None:  # guest not up yet, or the bridge restarted
                guest.close()
                time.sleep(0.5)
                continue
            active.acquire()

            def job(guest=guest, head=head, rest=rest):
                try:
                    serve(guest, head, rest, policy, log)
                finally:
                    active.release()
            threading.Thread(target=job, daemon=True).start()

    threads = [threading.Thread(target=worker, daemon=True) for _ in range(IDLE)]
    for t in threads:
        t.start()
    for t in threads:
        t.join()


if __name__ == "__main__":
    main()
