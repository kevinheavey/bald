"""Capture both production replacement write queues before their first store."""
from pathlib import Path
import struct
import subprocess

HERE = Path(__file__).resolve().parent
SITES = {
    "bald-elf-replace-relink": ("        patched.writes.store_in(par, &mut map)?;", "patched.writes.bytes", 0),
    "bald-elf-replace-again": ("            for &(at, bytes) in &self.writes {", "self.writes", 1),
}


def instrument(crate, source):
    anchor, rows, mode = SITES[crate]
    if source.count(anchor) != 1:
        raise ValueError(f"unexpected mapped writer in {crate}")
    block = """
        {
            let mut record = Vec::new();
            record.extend_from_slice(&MODEu64.to_le_bytes());
            record.extend_from_slice(&(map.len() as u64).to_le_bytes());
            record.extend_from_slice(&(ROWS.len() as u64).to_le_bytes());
            for (offset, data) in &ROWS {
                record.extend_from_slice(&(*offset as u64).to_le_bytes());
                record.extend_from_slice(&(data.len() as u64).to_le_bytes());
                record.extend_from_slice(data);
            }
            std::fs::write("obs-stores-before", &map[..]).unwrap();
            std::fs::write("obs-stores-queue", record).unwrap();
            eprintln!("BALD_QUEUE MODE");
        }
"""
    return source.replace(anchor, block.replace("MODE", str(mode)).replace("ROWS", rows) + anchor)


def validate(folder, output, prior):
    data = (folder / "obs-stores-queue").read_bytes()
    before = bytearray((folder / "obs-stores-before").read_bytes())
    mode, size, count = struct.unpack_from("<QQQ", data)
    if mode > 1 or len(before) != size:
        raise ValueError("inconsistent mapping")
    if before != prior.read_bytes()[:size].ljust(size, b"\0"):
        raise ValueError(f"pre-store mapping differs from resized predecessor for {output}")
    cursor = 24
    for _ in range(count):
        at, length = struct.unpack_from("<QQ", data, cursor)
        cursor += 16
        if at + length > size or cursor + length > len(data):
            raise ValueError("invalid mapped write")
        before[at:at+length] = data[cursor:cursor+length]
        cursor += length
    if cursor != len(data) or before != output.read_bytes():
        raise ValueError(f"mapped reconstruction disagrees with {output}")


def check(links):
    commands = []
    prior = None
    for row in links:
        route, output, _, folder, *_ = row.split()
        root = Path(folder)
        if (root / "obs-stores-queue").exists():
            if route != "replace" or prior is None:
                raise ValueError(f"unexpected mapped attempt on {route}")
            validate(root, Path(output), prior)
            commands.append(f"{folder} {output} {prior}")
        elif route == "replace":
            raise ValueError(f"missing mapped capture on {output}")
        if route != "rejected":
            prior = Path(output)
    subprocess.run(["lean", "-DwarningAsError=true", "--run", HERE / "LinkStoresReplay.lean"],
                   input="\n".join(commands) + "\n", text=True, check=True)
