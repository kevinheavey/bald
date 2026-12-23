"""Keep the same process status while corrupting a different startup event."""
import shutil
import struct

from link_client_capture import execute
from link_client_controls import exchanged
from link_dynamic_tls_compare import evidence
from link_reference_tools import require, run


def controls(c, tool, first, bridge, app, patch, finish, pair, indirect, packed):
    def reject(step, entry, data, reason):
        path = step / entry
        clean = path.read_bytes()
        require(data != clean, ("unchanged control", path))
        try:
            path.write_bytes(data)
            prefix = c.records[:int(step.name)+1]
            run(tool, source="\n".join(prefix)+"\n", failure=reason, timeout=180)
        finally:
            path.write_bytes(clean)

    def mutated(step, entry, src, dst):
        data = (step / entry).read_bytes()
        require(data.count(src) == 1, ("missing unique instruction", step, entry))
        return data.replace(src, dst)

    trial = c.root / "same-status"
    trial.mkdir()
    exe = trial / "app"

    def check(pie, leaf, client, status):
        shutil.copyfile(pie / "warm", exe)
        exe.chmod(0o700)
        (trial / "lib3.so").write_bytes(leaf)
        (trial / "lib1.so").write_bytes(client)
        execute(exe, status, [])

    # Flip the sign of the imm8 addition. Doubling changes the
    # pre-entry value by 256, invisible in the process exit code.
    plan = "obs-patch-plan"
    add = bytes.fromhex("48 83 01 05 c3")
    minus = bytes.fromhex("48 83 01 85 c3")
    check(app, mutated(patch, "warm", add, minus), (bridge / "warm").read_bytes(), 12)
    reject(patch, plan, mutated(patch, plan, add, minus), "main.o:(.text): changed caller instructions")

    # The imported function writes after loading the return value.
    store = bytes.fromhex("48 c7 01 2d 00 00 00")
    other = bytes.fromhex("48 c7 01 2e 00 00 00")
    leaf = (patch / "warm").read_bytes()
    check(app, leaf, mutated(finish, "warm", store, other), 12)
    reject(finish, plan, mutated(finish, plan, store, other), "main.o:(.text): changed caller instructions")

    # Both constructor orders add four. Their intermediate stores differ.
    changed = exchanged((pair / "warm").read_bytes(), ".init_array")
    check(app, leaf, changed, 10)
    reject(pair, "warm", changed, "main.o:(.text): relocated field is not in the file")

    # Move only a partial alias. Every instruction, scalar and relocation
    # is unchanged, including the pointer to the real state object.
    image = (packed / "warm").read_bytes()
    at = evidence(image)[0][b"overlap"][1] + 8
    shifted = bytearray(image)
    struct.pack_into("<Q", shifted, at, struct.unpack_from("<Q", image, at)[0]+1)
    check(indirect, shifted, (pair / "warm").read_bytes(), 13)
    reject(packed, "warm", shifted, "main.o:(.data): misaligned section")

    reject(app, "inputs/lib3.so", image, "stale input DSO or runtime snapshot")
    reject(patch, "obs-unit-0", (first / "obs-unit-0").read_bytes(),
           "dynamic input bytes differ from driver snapshots")
    print("Rejected four equal-status startup mutations and two stale inputs.")
