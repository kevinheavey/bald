"""Declared TLS, compact frame and LOAD views of one packed executable."""

from pathlib import Path
import shutil
import struct

from link_reference_frame_audit import audit, without_sections
from link_reference_tls import START, inspect, tls_header
from link_reference_tools import assemble, at, execute, named_sections, require, run
from link_reference_script_frames import verify as verify_frames


SOURCE = """
PHDRS {
  ph PT_PHDR PHDRS FLAGS(4);
  code PT_LOAD FILEHDR PHDRS FLAGS(5);
  ro PT_LOAD FLAGS(4);
  ram PT_LOAD FLAGS(6);
  zero PT_LOAD FLAGS(6);
  tls PT_TLS FLAGS(4);
  idx PT_GNU_EH_FRAME FLAGS(4);
  stack PT_GNU_STACK FLAGS(6);
}
SECTIONS {
  . = 0x400000 + SIZEOF_HEADERS;
  .boot : { *(.text*) } :code
  .eh_frame_hdr 0x420000 : { *(.eh_frame_hdr) } :ro :idx
  .eh_frame 0x424008 : { KEEP(*(.eh_frame)) } :ro
  .data 0x430000 : {
    KEEP(*(.data*)) LONG(SIZEOF_HEADERS)
    LONG(SIZEOF(.eh_frame)) QUAD(ADDR(.tdata))
  } :ram
  .tdata 0x431004 : { *(.tdata*) } :ram :tls
  .tbss 0x431020 : { *(.tbss*) } :ram :tls
  .bss 0x440000 : { *(.bss*) } :zero
}
"""

WORKER = """
.text
.globl test
test:
  .cfi_startproc
  mov %fs:x@tpoff,%eax
  add %fs:y@tpoff,%eax
  incl %fs:y@tpoff
  ret
  .cfi_endproc
.section .data,"aw"
.long 17
.section .tbss,"awT",@nobits
.balign 32
.globl y
.type y,@tls_object
y: .zero 4
.size y,4
.section .tdata,"awT",@progbits
.balign 4
.globl x
.type x,@tls_object
x: .long 42
.size x,4
"""


def verify(path, combined):
    data = path.read_bytes()
    count, = struct.unpack_from("<H", data, 56)
    end = 64+56*count
    programs = list(struct.iter_unpack("<II6Q", data[64:end]))
    kinds = [6, 1, 1, 1, 1, 7, 0x6474e550, 0x6474e551] if combined else [6, 1, 1, 1, 7, 0x6474e551]
    require([p[0] for p in programs] == kinds, (path, programs))
    require(struct.unpack_from("<Q", data, 24)[0] == 0x400000+end, "entry ignored PHDRS count")
    pos = at(data, 0x430000)
    require(struct.unpack_from("<II", data, pos) == (17, end), "wrong generated header size")
    [tls] = [p for p in programs if p[0] == 7]
    if combined:
        inspect(data, {"x": (42, 4), "y": (0, 32)}, reference=False)
        verify_frames(path, ["test"], base=0x400000)
        [frame] = named_sections(data, ".eh_frame")
        size, = struct.unpack_from("<Q", data, frame+32)
        require(struct.unpack_from("<IQ", data, pos+8) == (size, 0x431004), "stale frame size")
        require(tls[2:] == (at(data, 0x431004), 0x431004, 0x431004, 4, 32, 32), (path, tls))
    else:
        inspect(data, {"y": (0, 32)}, reference=False)
        require(tls[3:] == (0x431020, 0x431020, 0, 4, 32), (path, tls))


def mutations(ref, path, args):
    data = path.read_bytes()
    for row in [5, 6]:
        for field in [0, 4, 8, 16, 24, 32, 40, 48]:
            bad = bytearray(data)
            bad[64+56*row+field] ^= 1
            Path("bad-runtime").write_bytes(bad)
            run(ref, "--check", "bad-runtime", *args, failure="does not satisfy")
            Path("bad-runtime").write_bytes(without_sections(bad))
            run(ref, "--audit-stripped", "bad-runtime", *args, failure="uncaught exception")
    # The runtime is otherwise identical. Only the order in the declared
    # table disagrees, so a type-based search alone would miss this.
    bad = bytearray(without_sections(data))
    pos = 64+56*5
    bad[pos:pos+112] = bad[pos+56:pos+112] + bad[pos:pos+56]
    Path("bad-runtime").write_bytes(bad)
    run(ref, "--audit-stripped", "bad-runtime", *args, failure="declared runtime program header")


def zero_after_data(path):
    data = path.read_bytes()
    pos, *_ = tls_header(data, reference=False)
    return struct.unpack_from("<Q", data, pos+16)[0] == 0x430020


def moved_template(ref, path, earlier, args, image):
    # The whole template moved by a page. TP-relative offsets and the
    # return value survive, but only the earlier script describes it.
    require(zero_after_data(path), "expected earlier zero-only template")
    execute(path, 42)
    audit(ref, path, earlier)
    run(ref, "--audit", path, *args, failure="inconsistent input placement")
    stripped = path.with_suffix(".stripped")
    stripped.write_bytes(without_sections(path.read_bytes()))
    run(ref, "--audit-stripped", stripped, *args,
        failure="TLS template does not cover the selected contributions")
    fixed = path.with_suffix(".repaired")
    run(ref, "--repair", path, "-o", fixed, *args)
    require(fixed.read_bytes() == image.read_bytes(), "repair kept the earlier TLS placement")


def check_declared_runtime(ref, bald):
    start = assemble("declared-start", START)
    script = Path("declared-runtime.ld")
    tools = [["ld.bfd"]]
    if bald:
        tools += [[bald, "--flavor", "ld.bfd"], [bald]]
    if lld := shutil.which("ld.lld"):
        tools.append([lld])
    previous = None
    for combined in (False, True):
        source, asm = SOURCE, WORKER
        if not combined:
            source = "\n".join(line for line in SOURCE.splitlines()
                               if not any(tag in line for tag in ["  ro PT", "idx PT", ".eh_frame", ".tdata"]))
            asm = WORKER.split(".section .tdata")[0].replace("%fs:x@tpoff", "$42")
            asm = "\n".join(line for line in asm.splitlines() if ".cfi_" not in line)
        obj = assemble(f"declared-worker-{combined}", asm)
        script.write_text(source)
        args = ["--gc-sections", "-e", "_start", "-T", script, start, obj]
        if combined:
            args.insert(0, "--eh-frame-hdr")
        image = Path(f"declared-rt-{combined}")
        run(ref, "-o", image, *args)
        run(ref, "--check", image, *args)
        if not combined:
            near = Path("near.ld")
            near.write_text(source.replace("0x431020", "0x430020"))
            earlier = [near if x == script else x for x in args]
            moved = Path("near")
            run("ld.bfd", "-static", "--build-id=none", "-o", moved, *earlier)
            moved_template(ref, moved, earlier, args, image)
        for i, tool in enumerate([None, *tools]):
            path = image
            if tool:
                path = Path(f"external-rt-{combined}-{i}")
                run(*tool, "-static", "--build-id=none", "-o", path, *args)
                if not combined and tool == [lld] and zero_after_data(path):
                    # LLD 22 can ignore the address of a lone .tbss. Check
                    # that image against both scripts before relinking with
                    # an explicit location counter for the positive case.
                    moved_template(ref, path, earlier, args, image)
                    dot = Path("dot.ld")
                    dot.write_text(source.replace(".tbss 0x431020", ". = 0x431020;\n  .tbss"))
                    run(*tool, "-static", "--build-id=none", "-o", path,
                        *(dot if x == script else x for x in args))
            execute(path, 42)
            verify(path, combined)
            audit(ref, path, args)
            if not combined:
                # The only accepted file ends are the actual data end
                # and the exact start of the unbacked TLS range.
                for n in [0x101f, 0x1021]:
                    bad = bytearray(without_sections(path.read_bytes()))
                    struct.pack_into("<Q", bad, 64+56*2+32, n)
                    Path("bad-extent").write_bytes(bad)
                    run(ref, "--audit-stripped", "bad-extent", *args, failure="uncaught exception")
            out = Path(f"patched-rt-{combined}-{i}")
            run(ref, "--repair", previous or path, "-o", out, *args)
            require(out.read_bytes() == image.read_bytes(), "different repaired runtime layout")
            previous = path
    mutations(ref, image, args)
    for before, after in [
        (":ro :idx", ":ro"), (":ram :tls", ":ram"), (":ro :idx", ":ro :tls"),
        ("} :ram\n", "} :ram :tls\n"), ("} :ro\n", "}\n"), (":zero", ":zero :tls"),
        ("tls PT_TLS FLAGS(4)", "tls PT_TLS FLAGS(6)"),
        ("tls PT_TLS FLAGS(4)", "tls PT_TLS FLAGS(4); dup PT_TLS FLAGS(4)"),
    ]:
        script.write_text(SOURCE.replace(before, after))
        run(ref, "--repair", image, "-o", "invalid-runtime", *args, failure="uncaught exception")
        require(not Path("invalid-runtime").exists(), "published inconsistent runtime tags")
        run(ref, "--audit", image, *args, failure="uncaught exception")
