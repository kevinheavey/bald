"""An unchanged PIE reading edited scalar data through two functions."""
from link_dynamic_capture import Options
from link_dynamic_chain import START, WRAP
from link_reference_tools import require, run


def compile_c(source, *flags):
    return run("gcc", "-O2", "-fPIC", *flags, "-S", "-x", "c", "-o", "-", "-", source=source)


def data(value):
    return compile_c(f"long cells[] = {{42, {value}}};")


def reader(index):
    return compile_c(f"extern long cells[]; long answer(void){{return cells[{index}];}}")


def controls(p, tool, replay, provider, access, wrapper, app):
    def change(paths, before, after, records, reason):
        original = paths[0].read_bytes()
        require(original.count(before) == 1, "ambiguous scalar control")
        require(all(path.read_bytes() == original for path in paths), "inconsistent DSO snapshots")
        try:
            for path in paths:
                path.write_bytes(original.replace(before, after))
            replay(tool, records, reason)
        finally:
            for path in paths:
                path.write_bytes(original)

    records = p.records[:int(app.name)+1]
    code = [access / "warm", wrapper / "inputs/lib2.so", wrapper / "obs-unit-1",
            app / "inputs/lib2.so"]
    # Neither the result of the load nor the return value changes here.
    for offset, failure in [(0, "different scalar read"), (16, "read outside mapped object")]:
        change(code, bytes.fromhex("48 8b 40 08 c3"), bytes((0x48, 0x8b, 0x40, offset, 0xc3)),
               records, f"{app}: {failure}")

    files = [provider / "warm", access / "inputs/lib1.so", access / "obs-unit-1",
             wrapper / "inputs/lib1.so", app / "inputs/lib1.so"]
    original = (42).to_bytes(8, "little") * 2
    changed = original[:8] + (42 + 2**56).to_bytes(8, "little")
    change(files, original, changed, records, f"{provider}: different data payload")
    # Compare only the provider's scope. Its changed high byte must still
    # fail when the call executes, even with an identical Linux status.
    records[0] = records[0].replace("scalars ", "scope ")
    change(files, original, changed, records, f"{app}: different scalar read")


def history(p, tool, replay, repaired):
    options = Options(path="$ORIGIN")
    args = dict(libs=(3,), runtime=(2, 1), options=options)
    provider = p.step(1, "scalars", data(42))
    access = p.step(2, "scope", reader(1), libs=(1,), options=options)
    wrapper = p.step(3, "scope", WRAP, libs=(2,), runtime=(1,), options=options)
    app = p.step(0, "read-42", START, **args, expect=42)
    for value in (42 + 2**56, 71, 99, 42):
        p.step(1, "scalars", data(value), routes=("patch",))
        status = value % 256
        current = p.step(0, f"read-{status}", START, **args, expect=status, routes=("null",))
        for name in ("warm", "fresh"):
            require((app / name).read_bytes() == (current / name).read_bytes(),
                    "transitive scalar edit changed executable bytes")
    # Retarget a load in the leaf and replace a PLT call by a GOT tail jump.
    p.step(2, "scope", reader(0), libs=(1,), options=options)
    p.step(1, "scalars", data(67), routes=("patch",))
    p.step(0, "read-42", START, **args, expect=42, routes=("null",))
    tail = compile_c("extern long answer(void); long wrapper(void){return answer();}", "-fno-plt")
    p.step(3, "scope", tail, libs=(2,), runtime=(1,), options=options)
    p.step(0, "read-42", START, **args, expect=42)
    p.step(2, "scope", reader(1), libs=(1,), options=options)
    p.step(0, "read-67", START, **args, expect=67, routes=("null",))
    controls(p, tool, replay, provider, access, wrapper, app)
    replay(tool, p.records)
    repaired(p)
    print(f"Checked {len(p.records)} scalar edits and four negative controls, routes {dict(p.routes)}.")
