"""Audit GOT, TLS and unwind tables together in images from other linkers."""

import argparse
from concurrent.futures import ThreadPoolExecutor
from contextlib import chdir
from itertools import product
from pathlib import Path
import shutil
import struct
import tempfile

from link_pic import at_bias, decode_relr, section, without_tables
from link_pic_runtime import FUNCTIONS
from link_pic_tls import ACCESSES, CALLER, DEFINITIONS, GCC, VARIANTS, compile_c
from link_reference_tls import START, tls_header
from link_reference_tools import (assemble, at, execute, named_sections, require, run,
                                  static_producers, symbols)

PIE = ["-static", "-pie", "--no-dynamic-linker"]


def loaded(data, bias):
    """Do the work of the startup code: apply each relative relocation."""
    out = bytearray(data)
    if list(named_sections(data, ".relr.dyn")):
        for site in decode_relr(data):
            pos = at(data, site)
            value, = struct.unpack_from("<Q", data, pos)
            struct.pack_into("<Q", out, pos, (value+bias) % 2**64)
    if list(named_sections(data, ".rela.dyn")):
        _, pos, size = section(data, ".rela.dyn")
        for site, code, addend in struct.iter_unpack("<QQQ", data[pos:pos+size]):
            require(code == 8, ("unexpected relocation", code))
            struct.pack_into("<Q", out, at(data, site), (addend+bias) % 2**64)
    return out


def accept(ref, name, data, opts):
    """Audit with labels, and again with only the program headers."""
    Path(name).write_bytes(data)
    run(ref, "--audit", name, *opts)
    bare = without_tables(data)
    Path(name + "-bare").write_bytes(bare)
    run(ref, "--audit-stripped", name + "-bare", *opts)
    return bare


def reject(ref, name, data, bare, opts, changes):
    """No audit may accept the image after any of these bytes changes."""
    for pos in changes:
        for mode, original in (("--audit", data), ("--audit-stripped", bare)):
            broken = bytearray(original)
            broken[pos] ^= 1
            Path(name).write_bytes(broken)
            run(ref, mode, name, *opts, failure="uncaught exception")


def produce(linker, name, mode, args):
    run(*linker, *mode, "-o", name, *args)
    return Path(name).read_bytes()


def tables(ref, producers):
    """A pointer in .tdata, TPOFF64 in data, both GOT kinds and a dead FDE."""
    objs = [assemble("functions", FUNCTIONS), assemble("target", ".data; .globl target; target: .long 42")]
    # at_bias moves the TLS header too, so START works at every bias.
    start = assemble("start", START)
    cases = list(product(producers.items(), (False, True), ("--relax", "--no-relax"),
                         ("pack-relative-relocs", "nopack-relative-relocs")))

    def one(case):
        (label, linker), pie, relax, pack = case
        if not pie and pack.startswith("no"):
            return None
        name = "-".join(("tables", label, "pie" if pie else "fixed", relax.strip("-"), pack[:2]))
        inputs = ["--gc-sections", "--eh-frame-hdr", relax, "-z", pack, start, *objs]
        if label == "lld" and pie:
            # Without this LLD leaves the words that RELA overwrites at zero.
            linker = [*linker, "--apply-dynamic-relocs"]
        data = produce(linker, name, PIE if pie else ["-static"], inputs)
        opts = (["-static-pie"] if pie else []) + inputs
        bare = accept(ref, name, data, opts)
        header, template, *_ = tls_header(data)
        syms = symbols(name)
        changes = [24, header+40, template,  # entry, template size, initializer
                   at(data, syms["offsets"][0]), at(data, syms["test"][0])+3,
                   section(data, ".eh_frame")[1]+32, section(data, ".eh_frame_hdr")[1]+12]
        if pie:
            table = ".relr.dyn" if pack.startswith("pack") else ".rela.dyn"
            changes.append(section(data, table)[1])
        reject(ref, name + "-bad", data, bare, opts, changes)
        # The inputs are part of the claim, so a different one must fail.
        run(ref, "--audit", name, *opts[:-1], "other.o", failure="uncaught exception")
        return name, data, pie

    assemble("other", ".data; .globl target; target: .long 41")
    with ThreadPoolExecutor(4) as pool:
        images = [image for image in pool.map(one, cases) if image]
    # A process started by another thread can inherit the descriptor that
    # writes a file, which then cannot run. Execute after the threads end.
    for name, data, pie in images:
        if pie:
            for bias in (0x10000000, 0x2000000000):
                at_bias(loaded(data, bias), bias)
        else:
            execute(Path(name).resolve(), 42)


def models(ref, producers):
    """Code that GCC and Clang emit for each TLS access model."""
    start = assemble("start", START)
    rest = [compile_c("gcc", "caller", CALLER), compile_c("gcc", "definitions", DEFINITIONS)]
    jobs = []
    for cc in ("gcc", "clang"):
        if shutil.which(cc):
            for model, (flags, _) in (VARIANTS | (GCC if cc == "gcc" else {})).items():
                obj = compile_c(cc, cc + "-" + model, ACCESSES, *flags)
                jobs += [(cc + "-" + model, obj, label, linker, pie)
                         for (label, linker), pie in product(producers.items(), (False, True))
                         # LLD does not relax the large code model.
                         if (model, label) != ("large", "lld")]

    def one(job):
        model, obj, label, linker, pie = job
        inputs = ["-z", "pack-relative-relocs", start, obj, *rest]
        name = f"{model}-{label}-{'pie' if pie else 'fixed'}"
        data = produce(linker, name, PIE if pie else ["-static"], inputs)
        opts = (["-static-pie"] if pie else []) + inputs
        if model == "gcc-large":
            # Offsets from the GOT base need its symbol.
            run(ref, "--audit", name, *opts)
            Path(name + "-bare").write_bytes(without_tables(data))
            run(ref, "--audit-stripped", name + "-bare", *opts,
                failure="stripped GOT audit requires PC-relative uses")
        else:
            accept(ref, name, data, opts)
        # A different offset in an instruction names another variable.
        broken = bytearray(data)
        code = at(data, symbols(name)["bump"][0])
        pos = next(p for p in range(code, code+160) if data[p:p+4] == b"\xb4\xff\xff\xff"
                   or data[p:p+3] == b"\x48\x8d\x80")
        broken[pos if data[pos] == 0xb4 else pos+3] ^= 4
        Path(name + "-bad").write_bytes(broken)
        run(ref, "--audit", name + "-bad", *opts, failure="uncaught exception")

    with ThreadPoolExecutor(4) as pool:
        list(pool.map(one, jobs))


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("reference", type=Path)
    parser.add_argument("--bald", type=Path, required=True)
    options = parser.parse_args()
    ref = options.reference.resolve()
    producers = static_producers(options.bald.resolve())
    lld = shutil.which("ld.lld")
    if lld:
        producers["lld"] = [lld]
    with tempfile.TemporaryDirectory(prefix="link-pic-audit-") as tmp, chdir(tmp):
        models(ref, producers)
        tables(ref, producers)
    print("PASS: external GOT, TLS and unwind audits")


if __name__ == "__main__":
    main()
