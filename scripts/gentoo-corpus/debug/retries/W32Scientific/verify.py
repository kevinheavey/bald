"""Check the final GCC settings recorded by each native compilation unit."""
import subprocess
import sys


def verify(lines):
    producers = set()
    units = 0
    for line in lines:
        units += line.count("(DW_TAG_compile_unit)")
        if "DW_AT_producer" in line:
            units -= 1
            producers.add(line.split("DW_AT_producer", 1)[1].strip())
    if not producers or units:
        raise ValueError("missing DWARF producers")
    for producer in sorted(producers):
        print(producer)
        options = producer.split()
        if ([s for s in options if s.startswith("-O")][-1:] != ["-O0"]
                or [s for s in options if s.startswith("-g") and not s.startswith("-gnat")][-1:] != ["-g"]):
            raise ValueError(producer)


if __name__ == "__main__":
    for target in sys.argv[1:]:
        with subprocess.Popen(["readelf", "-wi", "-wN", target], stdout=subprocess.PIPE,
                              text=True, errors="replace") as process:
            verify(process.stdout)
            if process.wait():
                raise SystemExit("readelf failed")
