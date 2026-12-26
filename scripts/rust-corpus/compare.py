"""What can differ between two linkers' files for the same inputs and matters when they are loaded or debugged."""

import ast
from collections import Counter
import hashlib
import importlib.util
from pathlib import Path
import struct
import sys

SCRIPTS = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(SCRIPTS))

from elf_facts import Elf, NotElf  # noqa: E402
from elf_verify import check  # noqa: E402
from incremental_elf_oracle import loader_view  # noqa: E402

spec = importlib.util.spec_from_file_location("replay_git_history", SCRIPTS/"replay-git-history.py")
history = importlib.util.module_from_spec(spec)
spec.loader.exec_module(history)

# Raise this when a change here can change a verdict: earlier results then count as missing.
VERSION = 8

# What GNU ld has more of than Bald and LLD: functions and imports that nothing uses, and calls that could be relaxed.
LOOSE_IN_GNU = {"global", "import", "note", "relocation", "relro", "segment", "unwinding", "version"}


def view(path):
    """The facts of a file, by kind, without those in which Bald differs from LLD on purpose or harmlessly."""
    elf = Elf(Path(path).read_bytes())
    if elf.osabi == 3:
        # Bald, like GNU ld, says ELFOSABI_GNU for a file with indirect functions.
        elf.osabi = 0
    facts = {}
    for fact in loader_view(elf):
        kind = ("export" if fact[5] else "import") if fact[0] == "dynamic symbol" else fact[0]
        facts.setdefault(kind, Counter())[repr(fact[1:])] += 1
    facts["global"] = Counter(repr((s["name"], s["type"], s["bind"], s["vis"], s["size"])) for s in history.symbols(elf)
                              if s["bind"] and s["shndx"] and s["type"] in (1, 2, 6, 10)
                              # glibc's name for one of its mergeable strings, which LLD drops as unused.
                              and s["name"] != "__nptl_version")
    if elf.machine == 62:
        facts["unwinding"] = Counter(repr(row) for row in history.unwinding(elf).elements())
    return facts


def discarded(path):
    """The size of the largest discarded piece of code that `.debug_aranges` puts at address 0."""
    elf = Elf(Path(path).read_bytes())
    data = next((elf.data[s["offset"]:s["offset"]+s["size"]] for s in elf.sections if s["name"] == ".debug_aranges" and not s["flags"] & 0x800), b"")
    largest = at = 0
    while at+12 <= len(data):
        length = struct.unpack_from("<I", data, at)[0]
        # Pairs of 8-byte numbers follow a header of 12 bytes, at a multiple of 16.
        for start, size in struct.iter_unpack("<QQ", data[at+16:at+4+length]):
            if start == 0:
                largest = max(largest, size)
        at += 4+length
    return largest


def functions(path, count):
    """Some functions of a file, with an address in the middle of each: mostly the same ones for each linker.

    Debug information puts discarded functions at address 0, so an address below the largest one's size seems to be in it.
    Bald and GNU ld have code at such addresses, and LLD has read-only data there. These functions are left out.
    """
    found = Counter()
    places = {}
    for symbol in history.symbols(Elf(Path(path).read_bytes())):
        if symbol["type"] == 2 and symbol["shndx"] and symbol["size"] and symbol["value"] >= 1 << 17:
            found[symbol["name"]] += 1
            places[symbol["name"]] = symbol["value"]+symbol["size"]//2
    names = sorted((name for name, times in found.items() if times == 1), key=lambda name: hashlib.sha256(name.encode()).digest())
    return [(name, places[name]) for name in sorted(names[:count])]


def digest(facts):
    """A short form of the facts, which is all that is kept of the reference's file."""
    return {kind: hashlib.sha256(repr(sorted(rows.items())).encode()).hexdigest()[:16] for kind, rows in sorted(facts.items())}


def broken(path):
    """The kinds of what is wrong with a file by itself."""
    try:
        return sorted({rule: text for rule, text in check(path) or []}.items())
    except (NotElf, struct.error, IndexError, KeyError, ZeroDivisionError) as error:
        return [("unreadable", repr(error))]


def examine(path):
    """The facts of one file, for a worker process: its digest and what is wrong with it."""
    try:
        return dict(facts=digest(view(path)), broken=broken(path))
    except (NotElf, struct.error, IndexError, KeyError, StopIteration, ZeroDivisionError, ValueError) as error:
        return dict(facts={}, broken=[("unreadable", repr(error))])


def references(path):
    """The personality routines and types that exception tables refer to."""
    return {symbol["name"] for symbol in history.symbols(Elf(Path(path).read_bytes())) if symbol["name"].startswith("DW.ref.")}


def shared(path):
    """The names of functions that have an address in common with another one."""
    places = {}
    for symbol in history.symbols(Elf(Path(path).read_bytes())):
        if symbol["type"] == 2 and symbol["shndx"]:
            places.setdefault(symbol["value"], set()).add(symbol["name"])
    return set().union(*(names for names in places.values() if len(names) > 1))


def difference(ours, theirs, folded=False):
    """For each kind of fact that differs in a way that matters, what our file lacks and what it adds."""
    # With --icf, LLD folds functions with the same code but other unwind records, and keeps one of these. Bald does not fold them.
    several = shared(ours) | shared(theirs) if folded else ()
    # LLD also keeps the exception tables of functions that it drops, with the imports of the types that these would catch.
    types = references(theirs)-references(ours)
    elf = Elf(Path(theirs).read_bytes())
    library = elf.type == 3 and not elf.entry
    ours, theirs = view(ours), view(theirs)
    if folded:
        for facts in (ours, theirs):
            facts["unwinding"] = Counter({row: count for row, count in facts.get("unwinding", {}).items() if ast.literal_eval(row)[0] not in several})
    # LLD keeps the personality routine that unwind records name, and all that it calls, also where no kept function has such
    # a record. In a Rust library that exports nothing this is most of the file, with its imports and thread-locals.
    unused = any("'rust_eh_personality'" in row for row in theirs.get("unwinding", ())) and not any("'rust_eh_personality'" in row for row in ours.get("unwinding", ()))
    # Without a symbol table the routine has no name.
    unused = unused or library and not any(facts.get(kind) for facts in (ours, theirs) for kind in ("export", "global"))
    for kind in sorted(ours.keys() | theirs.keys()):
        lacks, adds = theirs.get(kind, Counter())-ours.get(kind, Counter()), ours.get(kind, Counter())-theirs.get(kind, Counter())
        if not lacks and kind in ("global", "unwinding"):
            # Bald kept a function that nothing uses.
            continue
        if unused and kind in ("TLS", "global", "import", "relocation", "relro", "unwinding", "version"):
            continue
        if types and kind in ("import", "relocation", "version"):
            continue
        if (unused or types) and kind == "dynamic":
            # Fewer libraries, and then no table of their versions.
            lacks = Counter({row: count for row, count in lacks.items() if not row.startswith(("(1, ", "(1879048176,", "(1879048190,", "(1879048191,"))})
        if lacks or adds:
            yield kind, f"lacks {sum(lacks.values())}: {sorted(lacks)[:6]}; adds {sum(adds.values())}: {sorted(adds)[:6]}"
