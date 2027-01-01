"""Apply the Rust 1.100 append policy to the selected StreamingDecoder calls."""
from pathlib import Path

from section_source import once


TEMPLATE = Path(__file__).resolve().parents[1] / "src/compression/read.rs.in"
LIMIT = "size + 1 - out.len() as u64"


def use(source, limit):
    call = f"dec.take({limit})"
    return once(source, f"{call}.read_to_end(&mut out)", f"{call}.__zstd_read(&mut out)")


def project(source):
    # Raw and observed calls are selected on the digest-checked public
    # reader. Don't change any other Read implementation in these clients.
    if any(token in source for token in ("__codec_append", "__zstd_read", "__ZstdAppend", "__ZstdTail")):
        raise ValueError("unexpected Zstd helper")
    source = use(source, LIMIT)
    if "fn observed_zstd(" in source:
        source = use(source, "limit")
    return source + "\n" + TEMPLATE.read_text()
