"""Verify group selection and GC in normal and instrumented ELF links."""
import argparse
from pathlib import Path
import subprocess
import tempfile

from dyn_gc import HERE, instrument
import link_observed_build as observer


def capture(crate, source):
    source = instrument(crate, source)
    if crate != "bald-gc-mark":
        return source
    site = "let live = Live::recording(files, record);"
    if source.count(site) != 1:
        raise ValueError("missing pre-GC mask site")
    prefix = """
    eprintln!("COMDAT BEGIN");
    for (f, mask) in discarded.iter().enumerate() {
        if let Some(entries) = mask {
            for (i, &lost) in entries.iter().enumerate() {
                if lost {
                    eprintln!("COMDAT {}", gc_id(InputSectionId::from_usize_unchecked(f, i)));
                }
            }
        }
    }
    """
    return source.replace(site, prefix + site)


def build(tmp):
    saved = observer.OBSERVED
    try:
        observer.OBSERVED = {"bald-gc-mark", "bald-gc-state"}
        return observer.build(tmp, capture)
    finally:
        observer.OBSERVED = saved


def unit(label, retained):
    flags = "awGR" if retained else "awG"
    return f"""
.section .data.{label},"aw"
.globl {label}
{label}: .quad anchor
.section .data.group,"{flags}",@progbits,anchor,comdat
.globl anchor
anchor: .quad partner
.globl leader_{label}
leader_{label}: .quad {ord(label[0])}
.section .data.partner,"awG",@progbits,anchor,comdat
.globl partner
partner: .quad anchor
.section .data.notes,"awo",@progbits,anchor
.globl note_{label}
note_{label}: .quad 42
.section .data.fall,"awG",@progbits,second,comdat
.globl second
second: .quad 10
.globl member_{label}
member_{label}: .quad 11
"""


def cases(root, linker, observed):
    tests = []
    for mode in ("ld.bfd", "ld.lld"):
        for shared in (False, True):
            for labels in (["left", "right"], ["right", "left"],
                           ["third", "left", "right"], ["right", "third", "left"]):
                work = root / str(len(tests))
                work.mkdir()
                main = f"""
.section .data.root,"aw"
.globl _start
_start: .quad {",".join(labels)}, anchor
.section .data.lost,"aw"
.globl never
.hidden never
never: .quad never
"""
                objects = [main, *(unit(label, label == "left") for label in labels)]
                inputs = []
                for i, data in enumerate(objects):
                    name = f"{i}.o"
                    subprocess.run(["as", "--64", "-o", name], cwd=work, input=data,
                                   text=True, check=True)
                    inputs.append(name)
                flags = ["--flavor", mode, "--gc-sections", "-e", "_start", "-o", "elf"]
                if shared:
                    flags.append("-shared")
                flags.extend(inputs)
                subprocess.run([linker, *flags], cwd=work, check=True)
                before = (work / "elf").read_bytes()
                (work / "elf").unlink()
                obs = subprocess.run([observed, *flags], cwd=work, text=True, stderr=subprocess.PIPE)
                if obs.returncode or (work / "elf").read_bytes() != before:
                    raise ValueError("COMDAT observation changed output")
                rows = obs.stderr.splitlines()
                if rows.count("COMDAT BEGIN") != 1:
                    raise ValueError("missing pre-GC mask")
                prior = [r.split()[1] for r in rows if r.startswith("COMDAT ") and r != "COMDAT BEGIN"]
                (work / "prior").write_text(" ".join(prior))
                (work / "log").write_text("\n".join(r for r in rows if r.startswith("GC ")))
                (work / "options").write_text(" ".join([mode, str(int(shared)), *labels]))
                tests.append(work)
    subprocess.run(["lean", "-DwarningAsError=true", "--run", HERE / "DynGcComdatReplay.lean",
                    *tests], check=True)


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--linker", type=Path, required=True)
    with tempfile.TemporaryDirectory() as folder:
        root = Path(folder)
        cases(root, cli.parse_args().linker.resolve(strict=True), build(root))
