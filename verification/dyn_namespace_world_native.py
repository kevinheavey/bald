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

        # These histories keep a direct observation handle while any
        # NODELETE or unique object is live. A fully released group is
        # checked separately by reusing its now-free namespace number.
        spaces = {}
        for number, roots in handles.items():
            live = [h for group in roots.values() for h in group]
            if not live:
                continue
            bases = mappings(live[0], images)
            words = {name: {p: c.c_uint64.from_address(base+int(p)).value
                            for p in images[name]["sites"]} for name, base in bases.items()}
            spaces[number] = dict(bases=bases, words=words)
        print(json.dumps(dict(event=event, ns=ns, result=result, spaces=spaces)), flush=True)


if __name__ == "__main__":
    main()
