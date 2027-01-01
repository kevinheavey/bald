"""Reconstruct GC, compare Rust observations and validate final linked symbols."""
import argparse
from pathlib import Path
import subprocess
import tempfile

from lean_replay import lean_command
import link_observed_build as observer

HERE = Path(__file__).resolve().parent

SITES = (
    ("let (armed, ()) = par.join", 'for &x in worklist.iter() { eprintln!("GC 0 0 {}", gc_id(x)); }'),
    ("fde_fixpoint(par, graph, live, fdes);\n}",
     None),
    ("finish_marks(marks, &late_roots,", 'for &x in &late_roots { eprintln!("GC 1 0 {}", gc_id(x)); }'),
    ("named.retain(|&section| self.live.mark", 'for &x in &named { eprintln!("GC 1 0 {}", gc_id(x)); }'),
    ("named.extend(targets", 'for &x in &targets { eprintln!("GC 1 0 {}", gc_id(x)); }'),
    ("let (collectable, swept) = sweep_pre(",
     "gc_graph(1, files, (&pre, &targets, &rings), &fdes, &live);\n"
     "gc_discard(0, files, discarded, &pre);"),
    ("let mut lost = bald_gc_state::sweep_link_order(par, files, discarded, &live);",
     "gc_discard(1, files, discarded, &pre);"),
    ("Ok((live.into_parents().map(Box::new), dead))", "gc_discard(2, files, discarded, &pre);"),
)


def instrument(crate, source):
    if crate == "bald-gc-state":
        a = "word.fetch_or(bit, Ordering::Relaxed) & bit == 0"
        if source.count(a) != 1:
            raise ValueError("atomic mark site changed")
        return source.replace(a, """let fresh = word.fetch_or(bit, Ordering::Relaxed) & bit == 0;
        if fresh {
            let id = (u64::from(section.file().get()) << 32) | u64::from(section.section().get());
            eprintln!("GC 4 0 {id}");
        }
        fresh""")
    if crate != "bald-gc-mark":
        raise ValueError(crate)
    for site, obs in SITES:
        if source.count(site) != 1:
            raise ValueError(f"missing or duplicated observer site {site}")
        if obs is None:
            source = source.replace(site, site[:-1] + "gc_graph(0, files, (pre, targets, rings), fdes, live);\n}")
        else:
            source = source.replace(site, obs + "\n" + site)
    return source + (HERE / "dyn_gc_observe.rs").read_text()


def build(tmp, record=instrument):
    return observer.build(tmp, record, crates=("bald-gc-mark", "bald-gc-state"))


FIRST = """
.section .data.boot,"aw"
.globl _start
_start: .quad A, A, pick
.section .text.local,"ax"
local: ret
.section .data.elided,"aw"
.globl gc_target
.hidden gc_target
gc_target: .quad local
.section .data.pin,"awR"
.globl fixed
.hidden fixed
fixed: .quad local
.section .data.meta,"awo",@progbits,_start
.globl link
.hidden link
link: .quad fixed
.section .data.md,"awo",@progbits,gc_target
.globl ld_dead
.hidden ld_dead
ld_dead: .quad gc_target
.section .init_array,"aw",@init_array
.globl ctor
.hidden ctor
ctor: .quad A
.section .data.weak,"aw"
.weak pick
pick: .quad weak_dead
.section .data.wd,"aw"
.globl weak_dead
.hidden weak_dead
weak_dead: .quad weak_dead
"""

SECOND = """
.section .data.node,"awG",@progbits,A,comdat
.globl A
.hidden A
A: .quad B
.section .data.peer,"awG",@progbits,A,comdat
.globl peer
.hidden peer
peer: .quad _start
.section .data.cycle,"aw"
.globl B
.hidden B
B: .quad A
.section .data.force,"aw"
.globl force
.hidden force
force: .quad B
.section .data.chosen,"aw"
.globl pick
pick: .quad _start
.section .data.public,"aw"
.globl exported
.protected exported
exported: .quad B
.section .data.cold,"awG",@progbits,cold,comdat
.globl cold
.hidden cold
cold: .quad frozen
.section .data.frozen,"awG",@progbits,cold,comdat
.globl frozen
.hidden frozen
frozen: .quad cold
"""


def wide(count):
    # Cross the 64-bit bitmap and 64-element worker handoff boundaries.
    names = [f"node{i}" for i in range(count)]
    refs = ','.join(names[:-2])
    head = f'.section .data.boot,"aw"\n.quad {refs}\n'
    rows = []
    for i, name in enumerate(names):
        target = names[-1-i%2] if i >= count-2 else names[(i+1) % (count-2)]
        rows.append(f'.section .data.{name},"aw"\n.globl {name}\n.hidden {name}\n{name}: .quad {target}\n')
    return head, ''.join(rows)


def sample(tmp, linker, observed, flavor, shared, forced, extra, options):
    tmp.mkdir()
    for i, base in enumerate((FIRST, SECOND)):
        subprocess.run(["as", "--64", "-o", f"{i}.o"], cwd=tmp, input=base + extra[i],
                       text=True, check=True)
    flags = ["--flavor", flavor, "--gc-sections", "-e", "_start", "-o", "elf", *options]
    if shared:
        flags.append("-shared")
    if forced:
        flags.extend(["-u", "force"])
    flags.extend(["0.o", "1.o"])
    subprocess.run([linker, *flags], cwd=tmp, check=True)
    baseline = (tmp / "elf").read_bytes()
    (tmp / "elf").unlink()
    run = subprocess.run([observed, *flags], cwd=tmp, stderr=subprocess.PIPE, text=True)
    if run.returncode or (tmp / "elf").read_bytes() != baseline:
        raise ValueError(f"GC observation changed output: {run.stderr[-1000:]}")
    records = [s for s in run.stderr.splitlines() if s.startswith("GC ")]
    if not records:
        raise ValueError("link did not enter GC")
    (tmp / "log").write_text("\n".join(records)+"\n")
    (tmp / "policy").write_text(" ".join(flags))
    return tmp


def cases(root, linker, observed):
    tests = []
    for flavor in ("ld.bfd", "ld.lld"):
        def add(shared=False, forced=False, extra=("", ""), flags=()):
            tests.append(sample(root / str(len(tests)), linker, observed, flavor,
                                shared, forced, extra, flags))
        for shared in (False, True):
            for forced in (False, True):
                add(shared, forced)
        add(extra=wide(69))
        add(extra=wide(132), flags=("--threads=4",))
        # A link-order backedge, a live function, and a dead function with an LSDA each.
        frames = ""
        for name in ("livefn", "deadfn"):
            frames += f"""
.section .text.{name},"ax"
.globl {name}
{name}:
.cfi_startproc
.cfi_lsda 0x1b,lsda_{name}
ret
.cfi_endproc
.section .gcc_except_table.{name},"a"
lsda_{name}: .long 0
"""
        add(extra=(frames, ""), flags=("-u", "livefn"))
        add(extra=('.section bins,"aw"\n.quad B\n.section .data.boot,"aw"\n.quad __start_bins\n', ""),
            flags=("-z", "nostart-stop-gc"))
        # Use a name that cannot be read as a radix-suffixed number.
        add(flags=("--defsym=alternate=gc_target",))
        add(flags=("--defsym=alternate=gc_target", "-u", "alternate"))
    subprocess.run([*lean_command("DynGcReplay"), *tests], check=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--linker", type=Path, required=True)
    linker = parser.parse_args().linker.resolve(strict=True)
    with tempfile.TemporaryDirectory() as work:
        root = Path(work)
        cases(root, linker, build(root))


if __name__ == "__main__":
    main()
