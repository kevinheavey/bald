"""Corrupt inputs, callbacks and proposed repairs independently of one another."""
from contextlib import chdir
from pathlib import Path
import shutil

from link_client_capture import execute
from link_dynamic import sections
from link_reference_tools import at, rela_entries, require, run


def exchanged(data, section):
    sec = sections(data)
    base, length = sec[section]
    relocations = [(at(data, addr), p+16) for p, addr, k, _, _ in rela_entries(data, sec, ".rela.dyn")
                   if k == 8 and base <= at(data, addr) < base+length]
    require(length == 16 and len(relocations) == 2, (section, relocations))
    (_, a), (_, b) = sorted(relocations)
    bad = bytearray(data)
    bad[a:a+8], bad[b:b+8] = bad[b:b+8], bad[a:a+8]
    return bad


def flipped(data, index=0):
    bad = bytearray(data)
    bad[index] ^= 1
    return bad


def controls(root, records, tool, leaf, library, pie, patch, refusal):
    count = 0

    def tamper(step, entry, data, error):
        nonlocal count
        path = step / entry
        require(not path.is_symlink(), "cannot corrupt a system input")
        clean = path.read_bytes()
        require(clean != data, entry)
        try:
            path.write_bytes(data)
            run(tool, source="\n".join(records[:int(step.name)+1])+"\n", failure=error, timeout=120)
            count += 1
        finally:
            path.write_bytes(clean)

    def corrupt(step, entry, error):
        tamper(step, entry, flipped((step / entry).read_bytes()), error)

    corrupt(pie, "obs-unit-0", "dynamic input bytes differ from driver snapshots")
    last = len(list(pie.glob("obs-unit-*"))) - 1
    corrupt(pie, f"obs-unit-{last}", "different glibc inputs")
    corrupt(pie, "inputs/lib3.so", "stale input DSO or runtime snapshot")
    corrupt(library, "inputs/lib3.so", "stale input DSO or runtime snapshot")
    trace = (pie / "observed").read_bytes()
    tamper(pie, "observed", trace.replace(b"selected main.o", b"selected lost.o"),
           "unrecognized dynamic call sequence")

    original = (library / "warm").read_bytes()
    trial = root / "wrong-order"
    trial.mkdir()
    shutil.copyfile(leaf / "warm", trial / "lib3.so")
    app = trial / "app"
    shutil.copyfile(pie / "warm", app)
    app.chmod(0o700)
    for section, status, data in [(".init_array", 29, [6]), (".fini_array", 59, [5])]:
        changed = exchanged(original, section)
        (trial / "lib1.so").write_bytes(changed)
        execute(app, status, data)
        tamper(library, "warm", changed, "changed caller instructions")
    offset = sections(original)[".tdata"][0]
    tamper(library, "warm", flipped(original, offset), "changed contents")
    corrupt(patch, "obs-patch-before", "wrong in-place predecessor")
    corrupt(patch, "warm", "different native publication")
    corrupt(refusal, "before", "inconsistent dynamic refusal or rollback")
    print(f"Rejected {count} stale, reordered or corrupt client records.")


def descriptor(ref, directory, image):
    # A linker that keeps the descriptor also keeps the register that the input loads it into.
    data = bytearray(image.objects[0])
    sec = sections(data)
    table = next(s for s in sec if s.startswith(".rela.text.") and s.endswith(".add"))
    off = next(off for _, off, k, _, _ in rela_entries(data, sec, table) if k == 34)
    field = sec[table.removeprefix(".rela")][0]+off
    require(data[field-3:field] == b"\x48\x8d\x05", "expected TLSDESC LEA")
    data[field-1] = 0x35
    with chdir(directory):
        Path("other.o").write_bytes(data)
        for link in (ref, "ld.bfd"):
            run(link, "-o", "other", *image.options.argv(1), "other.o", "lib3.so")
            require(Path("other").read_bytes().count(b"\x48\x8d\x35") == 1, (link, "changed register"))
