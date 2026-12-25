"""Replay actual SIZE retry decisions and fields against the Lean proof model."""
import argparse
from pathlib import Path
import shutil
import subprocess
import tempfile

from lean_replay import lean_command
from link_observed_build import MOVES, ROOT, rebuild
from link_rounds import instrument as observe_rounds


def insert(source, anchor, extra):
    if source.count(anchor) != 1:
        raise ValueError(f"missing unique SIZE observation site {anchor}")
    return source.replace(anchor, anchor + extra)


def layout(source):
    return insert(source, "        let entry = Pinned::publish(pin, alias, goes, afresh, placed);", """
        if let Some(p) = pin {
            eprintln!("BALD_DEMAND row {} {} {} {} {} {} {} {}", String::from_utf8_lossy(&name),
                p.address, p.room, u8::from(p.shared), u8::from(goes), placed.0, size, entry.address);
        }
""")


def patch(source):
    source = insert(source, "        let previous = image.globals(par, &names);", """
        for (name, symbol) in pending() {
            let n = previous.get(name).and_then(Option::as_ref).map(|old| old.size.to_string());
            eprintln!("BALD_DEMAND scan {} {} {}", String::from_utf8_lossy(name), symbol.size,
                n.unwrap_or_else(|| "-".to_string()));
        }
""")
    return insert(source, "    state.shared_ownership |= plan.shared_ownership;", """
    for (name, pin) in plan.defined.iter().flatten() {
        eprintln!("BALD_DEMAND defined {} {} {}", String::from_utf8_lossy(name), pin.address, pin.size);
    }
    for (entry, body) in &plan.thunks {
        eprintln!("BALD_DEMAND jump {entry} {body}");
    }
    eprintln!("BALD_DEMAND flag {}", u8::from(options.size_relocations));
""")


def observer(root):
    sources = {}
    for crate, observe in ((MOVES, observe_rounds), ("bald-elf-replace-plan-definitions", layout),
                           ("bald-elf-replace", patch)):
        src = shutil.copytree(ROOT / "crates" / crate / "src", root / crate)
        sources[crate] = src
        file = src / "lib.rs"
        file.write_text(observe(file.read_text()))
    return rebuild(root, sources)


def assemble(work, name, body):
    src = f""".section .text.{name},"ax",@progbits
.globl {name}
.type {name},@function
{name}:
.cfi_startproc
{body}
.cfi_endproc
.size {name},.-{name}
.section .note.GNU-stack,"",@progbits
"""
    subprocess.run(["as", "--64", "-o", f"{name}.o", "-"], cwd=work,
                   input=src, text=True, check=True)


def capture(work, linker, driver):
    work.mkdir()
    (work / driver).symlink_to(linker)
    (work / "CACHEDIR.TAG").write_text("Signature: 8a477f597d28d172789f06886806bc55\n")
    # Each ends in a return: Bald leaves a function in place if the code before it may run on into it.
    assemble(work, "_start", "mov $entry@SIZE+9,%edx\nmovabs $entry@SIZE-2,%rcx\ncall entry\nret\n.quad entry\nret")
    assemble(work, "extra", "ret\n.quad _start\nret")
    argv = [f"./{driver}", "-static", "--incremental", "--eh-frame-hdr", "--no-fork", "--threads=1",
            "--stats", "-o", "app", "_start.o", "entry.o", "extra.o"]
    for i, length in enumerate((6, 35, 9, 150, 196)):
        assemble(work, "entry", f".rept {length - 1}\nnop\n.endr\nret")
        p = subprocess.run(argv, cwd=work, env={"BALD_INTERNAL_REPLACE_SPACING": "0"},
                           text=True, capture_output=True, check=True)
        route = "replace-link:" if i else "startup:"
        if route not in p.stderr:
            raise ValueError(p.stderr)
        rows = [s for s in p.stderr.splitlines() if s.startswith(("BALD_ROUND ", "BALD_DEMAND "))]
        (work / f"{i}.log").write_text("\n".join(rows) + "\n")
        shutil.copyfile(work / "entry.o", work / f"{i}.o")
        shutil.copyfile(work / "app", work / f"{i}.elf")
        with (work / ".app.bald-cache.d" / "app.bald-cache").open("rb") as cache:
            (work / f"{i}.header").write_bytes(cache.read(248))


def replay(root, linker, observed):
    for driver in ("ld.bfd", "ld.lld"):
        plain, trace = root / f"plain-{driver}", root / f"trace-{driver}"
        capture(plain, linker, driver)
        capture(trace, observed, driver)
        for i in range(5):
            name = f"{i}.elf"
            if (plain / name).read_bytes() != (trace / name).read_bytes():
                raise ValueError(f"observer changed {driver} output {i}")
            # Keep the input order but force a different placement for the cold link.
            subprocess.run([plain / driver, "-static", "--no-incremental", "--eh-frame-hdr",
                            "--no-fork", "--threads=1", "--image-base=0x800000", "-o", f"{i}.cold",
                            "_start.o", f"{i}.o", "extra.o"], cwd=trace, check=True)
        subprocess.run([*lean_command("LinkDemandReplay"), trace, driver], check=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--linker", type=Path, required=True)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp).resolve()
        replay(root, args.linker.resolve(strict=True), observer(root))


if __name__ == "__main__":
    main()
