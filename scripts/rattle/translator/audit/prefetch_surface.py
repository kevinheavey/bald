"""Distinguish a backend operation from an available source operation.

Use the ordinary stock library list. Never promote a test module to a
trusted library to declare intrinsics. A change in any expected result
should trigger a review of the explicit translator refusal.
"""
import argparse
import os
from pathlib import Path
import re
import subprocess
import tempfile

from dialects import check_mir
import prefetch
from verified import ROOT, WORKSPACE

REVISION = "3237c1496bb7566637d2bacf51c67d8c984d4e56"


def sources():
    tools = Path(os.getenv("RATTLE_ROOT", os.getenv("RATTLE_TOOLCHAIN", "/workspace/rattle/rattle")))
    compiler = (tools / "compiler").resolve(strict=True)
    revision = subprocess.check_output(["git", "-C", compiler, "rev-parse", "HEAD"], text=True).strip()
    if revision != REVISION:
        raise ValueError(f"review the stock compiler revision {revision}")

    def require(path, *needles):
        text = (compiler / path).read_text()
        for needle in needles:
            if needle not in text:
                raise ValueError(f"changed implementation of {path}")
        return text

    require("backend/x86/encode/src/table.rt",
            "Op::Prefetch { at } => prefixed(Prefix::Bare, 0x0F18, false, 1, memory(at))")
    require("backend/codegen/optimizing/tests/prefetches/src/main.rt", "Rvalue::Intrinsic(Intrinsic::Prefetch")
    require("backend/codegen/optimizing/lowering/src/intrinsic/pointer.rt", "Intrinsic::Prefetch =>",
            "out.unary(UnOp::Prefetch, Size::S64, address)")
    require("backend/codegen/baseline/src/intrinsic.rt", "Intrinsic::Prefetch => {}")
    require("resolve/src/headers/function.rt", "_ if !is_library => Err((written.name().span(), Error::OnlyInLibrary))")
    require("resolve/src/headers/asm_function.rt", 'for name in ["inline",', "Error::MisplacedAttribute")
    require("proving/prover/src/link/stubs.rt", "call_code(&mut body, function.id(), returned, &arguments)")
    lower = require("lower/src/emitter/calls.rt", '"spin_loop" => Some(Intrinsic::SpinLoop)')
    headers = require("resolve/src/headers/intrinsic.rt", '"spin_loop" | "fence"')
    if re.search("prefetch", lower + headers, re.I):
        raise ValueError("review new prefetch lowering or signatures")
    files = list((tools / "library").rglob("*.rt"))
    if (len(files) < 500 or any(re.search(r'\b_?mm_prefetch\b|intrinsic\s*=\s*"[^"]*prefetch', f.read_text(), re.I)
                               for f in files)):
        raise ValueError("review the stock interface")
    if "unsupported x86_64 operation _mm_prefetch" not in (ROOT / "src/vectors.rs").read_text():
        raise ValueError("missing explicit intrinsic refusal")
    print("checked stock source", revision, "library files", len(files), flush=True)


def surface():
    if not (WORKSPACE / "build/rattle").is_file():
        raise ValueError("stage the stock workspace first")
    with tempfile.TemporaryDirectory() as stage:
        tmp = Path(stage)

        def check(key, body, diagnostic=None):
            file = tmp / (key + ".rt")
            file.write_text(body)
            check_mir(file, key, "2024", reject=None if diagnostic is None else (file.name, {diagnostic: 1}))
            print(key, diagnostic or "passed MIR", flush=True)

        helper = (prefetch.ASSETS / "helper/src/lib.rt").read_text()
        check("plain", helper)
        check("inline_asm", "#[inline(always)]\n" + helper, "this attribute can't go here")
        check("intrinsic", '#[intrinsic = "prefetch"]\npub fn warm(address: *const u8);',
              "only `core`, `alloc`, `os` and `std` can declare this")
        check("stock", "pub fn spin() { std::hint::spin_loop(); }")
        check("mm", "pub fn warm(p: *const i8) { unsafe { core::arch::x86_64::_mm_prefetch::<3>(p); } }",
              "nothing named `arch`")


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--sources-only", action="store_true")
    options = parser.parse_args()
    sources()
    if not options.sources_only:
        surface()
