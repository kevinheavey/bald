"""Shared ELF64 fixture and inspection helpers for reference linker tests."""

from contextlib import chdir
import itertools
from pathlib import Path
import re
import shlex
import shutil
import struct
import subprocess
import tempfile


# The directory and command that made each linked file, and the file compared last.
LINKS = {}


def require(ok, reason):
    if not ok:
        raise AssertionError(reason)


def check_linkers():
    """Stop if `ld.bfd` or `ld.lld` is another linker under that name.

    Bald in the place of GNU ld makes each comparison of the two pass. Its version starts like that of the linker it replaces."""
    for name, version in {"ld.bfd": r"GNU ld ", "ld.lld": r"(.* )?LLD \d"}.items():
        if path := shutil.which(name):
            p = subprocess.run([path, "--version"], text=True, capture_output=True, timeout=60)
            line = (p.stdout.splitlines() or [""])[0]
            require(re.match(version, line) and "bald" not in line.lower(), f"{path} is not what its name says: {line or p.stderr.strip()}")


check_linkers()


def run(*args, source=None, failure=None, timeout=60):
    # Keep shared fixtures reproducible across distribution GCC defaults,
    # including the expected program header counts. Property tests pass
    # explicit protection flags, which take precedence over these defaults.
    if source is not None and args[0] in ("gcc", "g++") and ("-c" in args or "-S" in args):
        args = (args[0], "-fcf-protection=none", "-fno-stack-protector", "-U_FORTIFY_SOURCE", *args[1:])
    p = subprocess.run(args, input=source, text=True, capture_output=True, timeout=timeout)
    if failure is not None:
        require(p.returncode > 0 and failure in p.stderr, (args, p.returncode, p.stdout, p.stderr))
    else:
        require(p.returncode == 0, (args, p.returncode, p.stdout, p.stderr))
        if "-o" in args[1:-1]:
            LINKS[Path(args[args.index("-o")+1]).resolve()] = Path.cwd(), args
    return p.stdout


def same_run(ref, app, status, args, files, *options, failure=None):
    """Interpret a program from another linker beside the Lean linker's own link of `args`. Its libraries
    are the shared objects of `args` and of its -rpath-link directories, and the program's own are `files`."""
    command = [str(a) for a in args]
    own = [a for a in command if a.endswith(".so")]
    for option, folder in zip(command, command[1:]):
        if option == "-rpath-link":
            own += [p for p in map(str, sorted(Path(folder).glob("*.so"))) if p not in own]
    now = "NOW" in subprocess.run(["readelf", "-dW", app], text=True, capture_output=True, check=True).stdout
    paths = [f"-rpath-link={Path(p).parent}" for p in own]
    return run(Path(ref).with_name("SystemLinkRunMain"), str(status), app, *(f"--with={p}" for p in own), *(f"--against={p}" for p in files),
               *options, *paths, *command, "-z", "now" if now else "lazy", failure=failure)


def static_link(ref):
    """The linker command for a static file. Its layout is that of the stages for all kinds of output if the file is for x86-64. `LinkReferenceMain --audit`
    takes any layout, but `--check` only that of the freestanding stages, which `strict` writes."""
    return Path(ref).with_name("LinkReferenceLinker"), "-static"


def driver_arguments(*driver, cwd=None):
    """The arguments that a compiler driver passes to its linker."""
    p = subprocess.run([*driver, "-###"], cwd=cwd, text=True, capture_output=True)
    require(p.returncode == 0, (driver, p.stderr))
    # GCC escapes characters such as $ and ? even inside its quotes.
    rows = [shlex.split(re.sub(r'\\([^\\"])', r"\1", row)) for row in p.stderr.splitlines() if row.startswith((" ", '"', "/"))]
    rows = [row for row in rows if row and re.fullmatch(r"(.*/)?(collect2|([\w-]+-)?ld(\.\w+)?)", row[0])]
    require(len(rows) == 1, (driver, p.stderr))
    # GCC's own wrapper takes this one.
    return [a for a in rows[0][1:] if not a.startswith("-fuse-ld=")]


def hosted(*args):
    """The arguments for linking a program with glibc, as a compiler driver passes them.

    `args` keep their order. They start with lazy binding and end before the driver's libraries, which
    only become dependencies if something needs them."""
    given = ["-z", "lazy", "--no-as-needed", *args, "--as-needed"]
    full = driver_arguments("g++", "-pie", *(x for a in given for x in ("-Xlinker", str(a))))
    if "-plugin" in full:
        del full[full.index("-plugin")+1]
    return [a for a in full if not a.startswith("-plugin")]


def versioned(name):
    """The option that gives each export without a version of its own this one."""
    script = Path.cwd()/f"{name}.map"
    script.write_text(f"{name} {{ global: *; }};\n")
    return f"--version-script={script}"


def original(path):
    copy = path.read_bytes()
    changes = {}
    for other in LINKS:
        if other.exists() and other.stat().st_size == len(copy):
            changes[other] = sum(a != b for a, b in zip(copy, other.read_bytes()))
    require(changes and 8*min(changes.values()) < len(copy), (path, "is not a copy of any output"))
    return min(changes, key=changes.get)


def linked_by(path):
    """The directory and command of the link that made a file, or the file that it is a copy of."""
    path = Path(path).resolve()
    return LINKS.get(path) or LINKS[original(path)]


def linker_arguments(command):
    """The arguments of the linker in a command, which can be that of a compiler."""
    driver = re.search(r"(gcc|g\+\+|clang)[^/]*$", str(command[0]))
    return driver_arguments(*command) if driver else command[1:]


def unwind_linked(reference, path, *options, failure=None):
    """Find the unwind information of the inputs in a file and in our own link of the same command."""
    folder, command = linked_by(path)
    path = Path(path).resolve()
    args = [str(a) for a in linker_arguments(command)]
    # `run` takes a command with an output for the link that made it.
    i = args.index("-o")
    with chdir(folder):
        return run(Path(reference).with_name("SystemLinkUnwindMain"), path, *options, *args[:i], *args[i+2:],
                   failure=failure, timeout=300)


def compare_linked(reference, path, refuse=False):
    """Compare a file with the plan for the command that made it.

    If no command made it, it is a changed copy of the closest file that has one."""
    path = Path(path).resolve()
    folder, command = linked_by(path)
    args = linker_arguments(command)
    tool = Path(reference).with_name("LinkReferenceCompare")
    p = subprocess.run([tool, path, *args], cwd=folder, text=True, capture_output=True, timeout=300)
    if refuse:
        # A file that the tool cannot handle, or a wrong command, proves nothing.
        require(p.returncode == 1 and p.stderr.startswith("link-reference: ") and
                not re.search("unsupported|unknown option|no such file|cannot find|undefined reference", p.stderr),
                (path, command, p.returncode, p.stdout, p.stderr))
    else:
        require(p.returncode == 0, (path, command, p.returncode, p.stdout, p.stderr))


def refuse_linked(reference, path):
    """Check that `compare_linked` finds a difference."""
    compare_linked(reference, path, refuse=True)


def verdicts(tool, path, good, copies, args, timeout=300):
    """What `LinkReferenceCompare` finds wrong with each changed copy of a file, or None if it accepts one.

    It plans the link once for all of them, which takes much longer than a comparison. It also has to
    accept the good data: a wrong command or a changed input would otherwise refuse every copy."""
    path = Path(path)
    with tempfile.TemporaryDirectory(prefix=path.name+"-", dir=path.parent) as folder:
        names = []
        for n, data in enumerate(itertools.chain([good], copies)):
            names.append(Path(folder)/str(n))
            names[-1].write_bytes(data)
        out = run(tool, "--each", *names, "--", *args, timeout=timeout)
    rows = [row.partition(" ") for row in out.splitlines()]
    require(len(rows) == len(names) and all(word in ("same", "refused") for word, _, _ in rows), (path, args, out))
    require(rows[0][0] == "same", (path, args, "the good file", rows[0]))
    return [text if word == "refused" else None for word, _, text in rows[1:]]


def refuse_copies(tool, path, good, copies, args, reasons=None):
    """Check that the comparison refuses every changed copy, and for the given reasons."""
    copies = list(copies)
    found = verdicts(tool, path, good, copies, args)
    accepted = [n for n, text in enumerate(found) if text is None]
    require(not accepted, (path, "accepted changed copies", accepted, args))
    for n, (text, reason) in enumerate(zip(found, reasons or [""]*len(copies), strict=True)):
        require(reason in text, (path, n, reason, text, args))


def refuse_flips(reference, path, args, positions, reasons=None):
    """Check that `LinkReferenceCompare` refuses a file after a change to the lowest bit of any of these bytes."""
    data = Path(path).read_bytes()
    copies = []
    for p in positions:
        copies.append(bytearray(data))
        copies[-1][p] ^= 1
    refuse_copies(Path(reference).with_name("LinkReferenceCompare"), path, data, copies, args, reasons)


def compare_file(reference, path, *args, failure=None):
    """Compare a file with the plan of the linker command for the same arguments."""
    return run(Path(reference).with_name("LinkReferenceCompare"), path, *args, failure=failure)


def check_link(reference, path, *args, failure=None):
    """Check a file with the comparison, or with the audit of LinkReferenceMain if that links here."""
    if Path(reference).name == "LinkReferenceLinker":
        return compare_file(reference, path, *args, failure=failure)
    return run(reference, "--check", path, *args, failure=failure)


def assemble(name, source):
    path = name + ".o"
    run("as", "--64", "-o", path, source=source + '\n.section .note.GNU-stack,"",@progbits\n')
    return path


def symbols(path):
    result = {}
    for row in run("nm", "-n", path).splitlines():
        columns = row.split()
        if len(columns) == 2 and columns[0] in {"U", "v", "w"}:
            continue
        value, kind, name = columns
        result[name] = (int(value, 16), kind)
    return result


def execute(path, expected):
    p = subprocess.run([path.absolute()], capture_output=True, timeout=5)
    require((p.returncode, p.stdout, p.stderr) == (expected, b"", b""), (path, p))


def at(data, addr):
    def unpack(p):
        return struct.unpack_from("<Q", data, p)[0]

    for i in range(struct.unpack_from("<H", data, 56)[0]):
        p = unpack(32) + 56*i
        base = unpack(p+16)
        if struct.unpack_from("<I", data, p)[0] == 1 and base <= addr < base + unpack(p+32):
            return unpack(p+8) + addr - base
    raise AssertionError(f"address {addr:#x} has no load")


def named_sections(data, name):
    shoff = struct.unpack_from("<Q", data, 40)[0]
    count, strings = struct.unpack_from("<HH", data, 60)
    names = struct.unpack_from("<Q", data, shoff+64*strings+24)[0]
    for i in range(count):
        header = shoff + 64*i
        start = names + struct.unpack_from("<I", data, header)[0]
        if data[start:data.index(0, start)] == name.encode():
            yield header


def rela_entries(image, sec, name):
    off, size = sec[name]
    require(size % 24 == 0, "bad relocation extent")
    for p in range(off, off+size, 24):
        site, kind, idx, addend = struct.unpack_from("<QIIq", image, p)
        yield p, site, kind, idx, addend


def symbol_name(image, sec, idx, dynamic):
    syms, names = (".dynsym", ".dynstr") if dynamic else (".symtab", ".strtab")
    off, = struct.unpack_from("<I", image, sec[syms][0]+24*idx)
    return image[sec[names][0]+off:].split(b"\0", 1)[0]


def symbol_table_header(data):
    table = struct.unpack_from("<Q", data, 40)[0]
    count = struct.unpack_from("<H", data, 60)[0]
    rows = [table+64*i for i in range(count)]
    [symtab] = [r for r in rows if struct.unpack_from("<I", data, r+4)[0] == 2]
    return symtab, rows


def symbol_table(data):
    symtab, rows = symbol_table_header(data)
    offset, length, link = struct.unpack_from("<QQI", data, symtab+24)
    names = struct.unpack_from("<Q", data, rows[link]+24)[0]
    return offset, length, names


def check_failure(data, pos):
    """What `--check` says about a changed byte. The output stage compares the
    symbol table if it wrote one, and the layout check does so otherwise."""
    offset, length, _ = symbol_table(data)
    return "the reference " if offset <= pos < offset+length else "does not satisfy"


def sym64(path):
    """Widen a real GNU archive index and shift each member header by the growth."""
    src = Path(path).read_bytes()
    require(src[8:24] == b"/".ljust(16), "expected a 32-bit GNU archive map")
    size = int(src[56:66])
    count, = struct.unpack_from(">I", src, 68)
    delta = 4*(count+1)
    out = bytearray(src[:68])
    out[8:24] = b"/SYM64/".ljust(16)
    out[56:66] = str(size+delta).encode().ljust(10)
    out.extend(struct.pack(">Q", count))
    for offset, in struct.iter_unpack(">I", src[72:68+delta]):
        out.extend(struct.pack(">Q", offset+delta))
    out.extend(src[68+delta:])
    return out


def static_producers(bald):
    """Compare both native policies and worker counts to GNU ld."""
    producers = {"gnu": ["ld.bfd"]}
    if bald:
        for flavor in ("ld.lld", "ld.bfd"):
            for workers in (1, 4):
                producers[f"{flavor}-{workers}"] = [
                    bald, "--flavor", flavor, "--no-incremental", "--no-fork", f"--threads={workers}",
                ]
    return producers


def check_static(reference, path, *args):
    """Check a file that `static_link` made.

    LinkReferenceMain plans every link with the freestanding stages. The linker uses them for relocatable output, scripts and other
    machines. For the rest, only the comparison has its plan.
    """
    p = subprocess.run([reference, "--check", path, *args], text=True, capture_output=True)
    if p.returncode:
        compare_file(reference, path, *args)


def strict(reference, path, *args):
    """Write a static file with the freestanding stages, and check that it has exactly their layout."""
    Path(path).unlink(missing_ok=True)
    run(reference, "-o", path, *args)
    run(reference, "--check", path, *args)
