"""Select on declarations and decode RELA payloads only upon extraction."""

from pathlib import Path
import struct

from link_reference_sections import stripped
from link_reference_static import images
from link_reference_tools import assemble, named_sections, require, run, symbols


def check_lazy(ref, producers):
    start = assemble("lazy-start", """
        .global _start
        _start: call answer; mov %eax,%edi; mov $60,%eax; syscall
    """)
    good = assemble("lazy-good", ".global answer; answer: call helper; ret")
    helper = assemble("lazy-helper", ".global helper; helper: mov $42,%eax; ret")
    tail = assemble("lazy-tail", ".global last; last: ret")
    dormant = assemble("lazy-dormant", ".global unused; unused: call absent; ret")
    data = bytearray(Path(dormant).read_bytes())
    row, = named_sections(data, ".rela.text")
    pos, = struct.unpack_from("<Q", data, row+24)
    # Preserve all declarations, header extents and symbol indices.
    # Only the relocation type is outside the supported profile.
    struct.pack_into("<I", data, pos+8, 0x7fffffff)
    Path(dormant).write_bytes(data)
    for name, mode in (("ordinary", "rcs"), ("thin", "rcsT")):
        library = "lazy-" + name + ".a"
        run("ar", mode, library, dormant, helper, good)
        for case, inputs in [
            ("last", [start, library]),
            ("earlier", [start, "--start-group", library, "--end-group", tail]),
            ("gc", ["--gc-sections", start, library]),
        ]:
            for _, path in images(ref, producers, f"lazy-{name}-{case}", inputs, 42):
                table = symbols(path)
                require("unused" not in table and "absent" not in table, (name, case))
                require("answer" in table and "helper" in table, (name, case))
                if case != "earlier":
                    stripped(ref, path, inputs)
        for inputs in [
            ["-u", "unused", start, library],
            ["--gc-sections", start, "--whole-archive", library, "--no-whole-archive"],
            [start, dormant, library],
        ]:
            run(ref, "-o", "invalid-live", *inputs, failure="unsupported x86-64 relocation")
            require(not Path("invalid-live").exists(), "selected member escaped payload checks")

        # A stale entry for the unused member is still an error.
        index = bytearray(Path(library).read_bytes())
        size = int(index[56:66])
        index[index.index(b"unused\0", 68, 68+size)] ^= 1
        corrupt = Path("lazy-stale-" + name + ".a")
        corrupt.write_bytes(index)
        run(ref, "-o", "stale-index", start, corrupt, failure="index mismatch")
        require(not Path("stale-index").exists(), "stale archive index")
    print("Lazy relocation decoding, physical selection and complete archive index checks passed")
