"""Read each independent glibc link map without acquiring observation handles."""

import ctypes as c
import json
import os
from pathlib import Path
import sys

from dyn_namespace_native import PROCESS, lookup


class LinkMap(c.Structure):
    pass


PTR = c.POINTER(LinkMap)
LinkMap._fields_ = [("addr", c.c_size_t), ("name", c.c_char_p), ("dynamic", c.c_void_p),
                    ("next", PTR), ("prev", PTR)]
PROCESS.dlmopen.argtypes = [c.c_long, c.c_char_p, c.c_int]
PROCESS.dlmopen.restype = c.c_void_p
PROCESS.dlinfo.argtypes = [c.c_void_p, c.c_int, c.c_void_p]
LM_ID_NEWLM = -1
RTLD_DI_LMID = 1
RTLD_DI_LINKMAP = 2


def namespace(handle):
    number = c.c_long()
    if PROCESS.dlinfo(handle, RTLD_DI_LMID, c.byref(number)):
        raise ValueError("missing namespace id")
    return number.value


def mappings(handle, images):
    link = PTR()
    if PROCESS.dlinfo(handle, RTLD_DI_LINKMAP, c.byref(link)):
        raise ValueError("missing link map")
    while link.contents.prev:
        link = link.contents.prev
    result = {}
    while link:
        name = os.path.basename(os.fsdecode(link.contents.name))
        if name in images:
            result[name] = link.contents.addr
        link = link.contents.next
    return result


def retained(bases):
    # A namespace without handles can still own NODELETE mappings. Its
    # previous biases identify the right copies even when another namespace
    # loaded the same files. All fixtures map file offset zero at the bias.
    mapped = {}
    for row in Path("/proc/self/maps").read_text().splitlines():
        span, _, offset, device, inode, *_ = row.split()
        if int(offset, 16) == 0 and inode != "0":
            base = int(span.split("-")[0], 16)
            major, minor = (int(v, 16) for v in device.split(":"))
            mapped[base] = (os.makedev(major, minor), int(inode))
    result = {}
    for name, base in bases.items():
        info = os.stat(name)
        if mapped.get(base) == (info.st_dev, info.st_ino):
            result[name] = base
    return result


def main():
    manifest = json.loads(Path(sys.argv[1]).read_text())
    images = manifest["images"]
    handles = {}
    spaces = {}
    for cmd in manifest["operations"]:
        if cmd[0] == "in":
            ns = int(cmd[1])
            op, name, *args = cmd[2:]
        else:
            op, name, *args = cmd
            ns = LM_ID_NEWLM if op == "new" else 0
        result = None
        if op in ("new", "load"):
            flags = os.RTLD_NOW if "now" in args else os.RTLD_LAZY
            for arg, flag in (("global", os.RTLD_GLOBAL), ("no-load", os.RTLD_NOLOAD),
                              ("no-delete", os.RTLD_NODELETE)):
                if arg in args:
                    flags |= flag
            handle = PROCESS.dlmopen(ns, os.fsencode(Path(name).resolve()), flags)
            if handle:
                ns = namespace(handle)
                event = "opened"
                handles.setdefault(ns, {}).setdefault(name, []).append(handle)
            else:
                event = "failed"
        elif op == "close":
            if PROCESS.dlclose(handles[ns][name].pop()):
                raise ValueError("close failed")
            event = "closed"
        elif op == "call":
            addr = spaces[ns]["bases"][name]+images[name]["calls"][args[1]]
            result = c.CFUNCTYPE(c.c_int)(addr)()
            event = "called"
        elif op in ("dlsym", "dlvsym"):
            event, result = lookup(images, handles[ns], spaces[ns]["bases"], name, *args)
        else:
            raise ValueError(op)

        # Avoid reopening objects for observation. Even RTLD_NOLOAD can
        # change the scopes under test, and closed handles are invalid.
        previous, spaces = spaces, {}
        for number, roots in handles.items():
            live = [h for group in roots.values() for h in group]
            if live:
                bases = mappings(live[0], images)
            elif number in previous:
                bases = retained(previous[number]["bases"])
            else:
                continue
            if not bases:
                continue
            words = {name: {p: c.c_uint64.from_address(base+int(p)).value
                            for p in images[name]["sites"]} for name, base in bases.items()}
            spaces[number] = dict(bases=bases, words=words)
        print(json.dumps(dict(event=event, ns=ns, result=result, spaces=spaces)), flush=True)


if __name__ == "__main__":
    main()
