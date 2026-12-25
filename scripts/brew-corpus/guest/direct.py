"""direct.py HOST...: let tools that cannot use a proxy connect to these hosts.

Runs as root in the guest. The hosts resolve to this process through
/etc/hosts. It reads the name from each TLS ClientHello and opens a tunnel
through the proxy on port 3128, which still decides what is allowed.
"""
import socket, sys, threading

HOSTS = set(sys.argv[1:])


def exactly(sock, count):
    data = b""
    while len(data) < count:
        chunk = sock.recv(count - len(data))
        if not chunk:
            raise ValueError("closed early")
        data += chunk
    return data


def server_name(hello):
    """The SNI of a ClientHello without its record header."""
    at = 4 + 2 + 32
    at += 1 + hello[at]
    at += 2 + int.from_bytes(hello[at:at + 2], "big")
    at += 1 + hello[at]
    end = at + 2 + int.from_bytes(hello[at:at + 2], "big")
    at += 2
    while at + 4 <= end:
        kind, size = int.from_bytes(hello[at:at + 2], "big"), int.from_bytes(hello[at + 2:at + 4], "big")
        if kind == 0:
            length = int.from_bytes(hello[at + 7:at + 9], "big")
            return hello[at + 9:at + 9 + length].decode("ascii")
        at += 4 + size
    raise ValueError("no server name")


def pump(source, target):
    try:
        while data := source.recv(65536):
            target.sendall(data)
        target.shutdown(socket.SHUT_WR)
    except OSError:
        pass


def serve(client):
    with client:
        try:
            first, message, needed = b"", b"", 4
            while len(message) < needed:
                header = exactly(client, 5)
                body = exactly(client, int.from_bytes(header[3:5], "big"))
                if header[0] != 22:
                    raise ValueError("not a TLS handshake")
                first, message = first + header + body, message + body
                needed = 4 + int.from_bytes(message[1:4], "big") if len(message) >= 4 else 4
            name = server_name(message)
            if name not in HOSTS:
                raise ValueError(f"unexpected host {name!r}")
            with socket.create_connection(("127.0.0.1", 3128)) as proxy:
                proxy.sendall(f"CONNECT {name}:443 HTTP/1.1\r\nHost: {name}:443\r\n\r\n".encode())
                reply = b""
                while not reply.endswith(b"\r\n\r\n"):
                    reply += exactly(proxy, 1)
                if reply.split()[1] != b"200":
                    raise ValueError(f"proxy refused {name}")
                proxy.sendall(first)
                back = threading.Thread(target=pump, args=(proxy, client), daemon=True)
                back.start()
                pump(client, proxy)
                back.join()
        except (OSError, ValueError, IndexError) as error:
            print(error, file=sys.stderr, flush=True)


def main():
    listener = socket.create_server(("127.0.0.1", 443), backlog=64)
    with open("/etc/hosts", "a") as hosts:
        hosts.writelines(f"127.0.0.1 {host}\n" for host in sorted(HOSTS))
    while True:
        threading.Thread(target=serve, args=(listener.accept()[0],), daemon=True).start()


main()
