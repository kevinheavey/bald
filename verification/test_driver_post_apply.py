"""Exercise the real proof wrapper in a disposable locked workspace."""
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
from unittest.mock import patch

import driver_post_apply as apply
from proof_mir import check


def test_fresh_mir():
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp).resolve()
        (root / "scripts").mkdir()
        shutil.copy(apply.ROOT / "scripts/emit-proof-mir.sh", root / "scripts")
        shutil.copy(apply.ROOT / "rust-toolchain.toml", root)
        (root / "Cargo.toml").write_text('[workspace]\nmembers = ["crates/*"]\nresolver = "3"\n')
        (root / ".cargo").mkdir()
        (root / ".cargo/config.toml").write_text('[build]\nrustflags = ["--cfg", "post_speed"]\n')
        for name in ["dep", "caller"]:
            crate = root / "crates" / f"bald-{name}"
            (crate / "src").mkdir(parents=True)
            (crate / "Cargo.toml").write_text(
                f'[package]\nname = "bald-{name}"\nversion = "0.1.0"\nedition = "2024"\n'
                + ('[dependencies]\nbald-dep = { path = "../bald-dep" }\n' if name == "caller" else ""))
        dep = root / "crates/bald-dep/src/lib.rs"
        dep.write_text("#[macro_export] macro_rules! value { () => { 17u32 } }\npub fn val() -> u32 { 1 }\n")
        (root / "crates/bald-caller/src/lib.rs").write_text(
            '#![allow(unexpected_cfgs)]\n#[cfg(not(post_speed))] compile_error!("lost configured rustflags");\n'
            "pub fn caller(x: u32) -> u32 { x + bald_dep::value!() + bald_dep::val() }\n"
            "pub fn debug() -> bool { cfg!(debug_assertions) }\n")
        subprocess.run(["cargo", "generate-lockfile", "--offline"], cwd=root, check=True)
        stale = root / "stale"
        stale.mkdir()
        (stale / "bald-caller.0.mir").write_text("stale")
        inherited = dict(BALD_MIR_DIR=str(stale), CARGO_TARGET_DIR=str(stale), CARGO_BUILD_BUILD_DIR=str(stale))
        with patch.object(apply, "ROOT", root), patch.dict(os.environ, inherited):
            os.environ.pop("RUSTFLAGS", None)
            os.environ.pop("CARGO_ENCODED_RUSTFLAGS", None)

            def extract(flag):
                with tempfile.TemporaryDirectory(dir=root) as work:
                    [mir] = apply.extract(Path(work), ["bald-caller"], flag)
                    check(not list(Path(work).rglob("*.rlib")), "unexpected library codegen")
                    return mir

            first = extract("true")
            off = extract("false")
            check("AddWithOverflow" in first and "AddWithOverflow" not in off, "overflow mode")
            check("const true;" in first and "const false;" in off, "debug mode")
            check(extract("true") == first, "repeat emission")
            # A macro edit with identical file size and mtime must reach the caller.
            old = dep.stat()
            dep.write_text(dep.read_text().replace("17", "27"))
            os.utime(dep, ns=(old.st_atime_ns, old.st_mtime_ns))
            changed = extract("true")
            check(changed != first and changed == first.replace("17_u32", "27_u32"), "stale dependency")
            check(list(stale.iterdir()) == [stale / "bald-caller.0.mir"], "inherited build directory")


if __name__ == "__main__":
    test_fresh_mir()
