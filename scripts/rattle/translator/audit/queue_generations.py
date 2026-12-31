"""Check slot reuse and demonstrate the finite-counter limit with a small counter.

Exercise the reviewed Rust port, with deterministic hooks in private copies.
Only the two reduced controls change the initialization or width. This is a
schedule test, not a model of every permitted interleaving or memory order.
"""
from collections import Counter
from itertools import product
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

from job_queue import LIBRARY, QUEUE, adapt, compile_port, original
from verified import generation, tree_hash

HOOK = """
#[doc(hidden)]
pub static PAUSE: core::sync::atomic::AtomicU8 = core::sync::atomic::AtomicU8::new(0);
#[doc(hidden)]
pub fn pause(point: u8) {
    use core::sync::atomic::Ordering::SeqCst;
    if PAUSE.compare_exchange(point, 3, SeqCst, SeqCst).is_ok() {
        while PAUSE.load(SeqCst) == 3 { std::thread::yield_now(); }
    }
}
"""
REFRESH = """
impl<T: JobWords> Worker<T> {
    // Reuse the genuine epoch-protected buffer replacement. Keep capacity
    // constant so the comparison isolates a new buffer's identity.
    pub fn refresh_buffer(&self) {
        unsafe { self.resize(self.buffer.get().cap); }
    }
}
"""


def change(code, token, replacement, n=1):
    if code.count(token) != n:
        raise ValueError(f"unexpected queue source for {token}")
    return code.replace(token, replacement)


def build(root, source, cmd, mode):
    stage = root / mode
    shutil.copytree(source, stage)
    with (stage / "lib.rs").open("a") as lib:
        lib.write(HOOK)
    file = stage / "deque.rs"
    code = file.read_text()
    for n, (dst, src) in enumerate([("q", "p"), ("q.add(1)", "p.add(1)")], 1):
        load = f"ptr::write({dst}, (&*{src}).load(Ordering::Acquire));"
        code = change(code, load, load + f"\n        crate::pause({n});")
    if mode == "signed":
        code = change(code, "AtomicWorkerIndex::new(0)", "AtomicWorkerIndex::new(i64::MAX - 31)", 4)
    if mode == "tiny":
        code = change(code, "type WorkerIndex = i64;", "type WorkerIndex = i8;")
        code = change(code, "type AtomicWorkerIndex = core::sync::atomic::AtomicI64;",
                      "type AtomicWorkerIndex = core::sync::atomic::AtomicI8;")
    file.write_text(code + REFRESH)
    print("instrumented", mode, tree_hash(stage), flush=True)
    args = compile_port(stage, stage, cmd)
    exe = stage / "generations"
    subprocess.run([*args, QUEUE / "generations.rs", "-o", exe], check=True)
    return exe


def expected(mode):
    result = {}
    for lifo, op, stop, changes, fresh in product(
            ["false", "true"], ["One", "Batch", "BatchPop"], [1, 2], [0, 1, 64, 128, 255, 256, 257], ["false", "true"]):
        key = f"{lifo} {op} {stop} {changes} {fresh}"
        # The first LIFO batch-and-pop CAS tests only the front. All
        # other tested paths also recheck the source buffer identity.
        if fresh == "true" and (lifo, op) != ("true", "BatchPop"):
            value = "retry"
        elif changes == 0:
            value = "current"
        elif mode == "tiny" and changes == 256:
            value = "mixed" if stop == 1 else "stale"
        else:
            value = "retry"
        result[key] = value
    return result


def audit(run):
    source, cmd = original()
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        port = root / LIBRARY
        adapt(source, generation(run, ["bald-par"]), port)
        for mode in ("full", "signed", "tiny"):
            exe = build(root, port / "src", cmd, mode)
            table = expected(mode)
            for _ in range(2):
                proc = subprocess.run([exe], timeout=60, check=True, capture_output=True, text=True)
                lines = proc.stdout.splitlines()
                actual = dict(s.rsplit(" ", 1) for s in lines)
                if proc.stderr or len(lines) != len(table) or actual != table:
                    raise ValueError((proc.stderr, sorted(set(table.items()) ^ set(actual.items()))[:12]))
            print(mode, "per run", dict(Counter(table.values())), flush=True)


if __name__ == "__main__":
    audit(Path(sys.argv[1]).resolve(strict=True))
