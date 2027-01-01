"""Optional call-count evidence on actual release executables, outside timings."""
from collections import Counter
import json
import os
from pathlib import Path
import subprocess
import tempfile
import zlib

from shard_cases import Case, MINIMUM, SHARD, encoded, flip, sample
from shard_encoding import encoding


def observe(work, gdb, name, program, case, counts):
    # Ordinary GDB symbol breakpoints, without changing input code, CPU
    # answers or build options. Disable auto-loading external debug helpers.
    lines = ["set print thread-events off", "set breakpoint pending off"]
    for symbol in counts:
        command = "tbreak" if case.op == 5 else "break"
        lines.extend([f"{command} '{symbol}'", "commands", "silent",
                      f'printf "HIT {symbol}\\n"', "continue", "end"])
    lines.append("run")
    with tempfile.TemporaryDirectory(dir=work) as directory:
        folder = Path(directory)
        (folder / "commands").write_text("\n".join(lines) + "\n")
        request = case.request()
        (folder / "case.bin").write_bytes(request)
        run = subprocess.run([gdb, "-nx", "-q", "-batch", "-iex", "set auto-load off",
                              "-ex", "set disable-randomization off", "-x", "commands", program],
                             cwd=folder, capture_output=True, timeout=120, env=dict(os.environ, DEBUGINFOD_URLS=""))
        observed = Counter(line[4:] for line in run.stdout.decode().splitlines() if line.startswith("HIT "))
        if (run.returncode or b"exited normally" not in run.stdout or (folder / "case.bin").read_bytes() != request
                or observed != Counter(counts) or b"not defined" in run.stderr):
            raise ValueError((name, case.name, "wrong path", counts, observed, run.stdout[-512:], run.stderr[:512]))
        case.validate((folder / "reply.bin").read_bytes(), (folder / "bytes.bin").read_bytes())
    print(json.dumps(dict(program=name, trace=case.name, hits=counts), sort_keys=True), flush=True)


def trace(work, gdb, programs, encoder, frames, module="shards"):
    size = MINIMUM + 9389
    count = (size + SHARD - 1) // SHARD
    plain = sample(size)
    z, stored, parts = encoded(encoder, work, plain, frames)
    fast = Case("fast-member", 5, 1, size, z, plain, first=len(z), second=size, threads=1)
    packed = "zlib_rs::adler32::avx2::adler32_avx2"
    inflate = "zlib_rs::inflate::inflate_fast_help_avx2"
    # The number of calls inside an inflate can vary with buffering. Check
    # that the active optimized functions are reached, and separately count
    # the per-piece checksum paths exactly.
    for name in ("cargo", "rattle_unproved"):
        targets = {inflate: 1, packed + ("_help" if name == "cargo" else ""): 1}
        if name == "rattle_unproved":
            targets["zlib_rs::inflate::inflate_fast_help_vanilla"] = 0
        observe(work, gdb, name, programs[name], fast, targets)
    guest = programs["rattle_unproved"]
    split = size // 2
    pair = zlib.compress(plain[:split], 1) + zlib.compress(plain[split:], 1)
    observe(work, gdb, "rattle_unproved", guest, Case("bfd-members", 3, 1, size, pair, plain, threads=1), {
        "libdeflate_sys::libdeflate_zlib_decompress::adapter": 1, f"{module}::zlib_member": 2, f"{module}::fast_zlib_member": 2,
        "zlib_rs::stable::impl-Inflate::decompress_uninit": 2,
    })
    observe(work, gdb, "rattle_unproved", guest, Case("parallel-zlib", 0, 1, size, z, plain), {
        f"{module}::sharded_zlib": 1, f"{module}::deflate_piece": count, packed: count,
        "zlib_rs::adler32::adler32_combine": count,
    })
    zstd = b"".join(parts)
    for level, stream in ((0, stored), (1, z)):
        case = encoding(f"encode-zlib-{level}", 1, plain, stream, level, 4)
        observe(work, gdb, "rattle_unproved", guest, case, {
            f"{module}::output::raw_deflate_into": count,
            "adler2::algo::impl-Adler32::compute": count,
            "miniz_oxide::deflate::core::compress_inner": count if level else 0,
        })
    # The suffix on this monomorphization can change with the client.
    table = subprocess.check_output(["nm", "--defined-only", guest], text=True)
    pure, = [s.split()[-1] for s in table.splitlines() if " T ruzstd::encoding::compress#" in s]
    case = encoding("encode-zstd", 2, plain, zstd, 0, 4)
    observe(work, gdb, "rattle_unproved", guest, case, {
        f"{module}::output::compress_frame": count,
        "zstd_sys::ZSTD_compress2::adapter": count - 1, pure: 1,
    })
    for tag, stream, fallbacks in (("ordinary", zstd, 0), ("checksum-flipped", flip(zstd), 1)):
        observe(work, gdb, "rattle_unproved", guest, Case(f"parallel-zstd-{tag}", 0, 2, size, stream, plain), {
            f"{module}::sharded_zstd": 1, "zstd_sys::ZSTD_decompress::adapter": count,
            "ruzstd::decoding::frame_decoder::impl-FrameDecoder::decode_all": fallbacks,
        })


def widening(work, gdb, guest, records, module="shards"):
    # The pair is (implicit ARM addends read, full decodes). For an
    # explicit PowerPC RELA there is no target read during widening.
    expected = {
        "addends-40-be-zlib-0": (7, 1),
        "keep-40-be-zlib": (0, 0),
        "read-40-be-zlib-1": (7, 2),
        "read-20-be-zlib-1": (0, 1),
        "read-40-le-zstd-0": (7, 2),
    }
    arm = f"{module}::widening::bald_elf_arm" if module == "shards" else "bald_elf_arm"
    for case in records:
        if case.name not in expected:
            continue
        reads, decodes = expected.pop(case.name)
        native = ("zstd_sys::ZSTD_decompress::adapter" if "zstd" in case.name
                  else "libdeflate_sys::libdeflate_zlib_decompress::adapter")
        observe(work, gdb, "rattle_unproved", guest, case, {
            f"{arm}::encode::read": reads,
            f"{module}::sections::parse_for_link": int(case.op == 19),
            f"{module}::widening::bald_input_be64::keeps": int(case.op == 20),
            native: decodes,
        })
    if expected:
        raise ValueError(("missing ELF32 control", expected))
