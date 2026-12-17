"""Lift the layout settlement MIR and check its observable Rust mutations."""

import argparse
import json
import re
import subprocess
import tempfile
from pathlib import Path

from relr_encode_mir import ROOT, block, check, functions, only, operand, paths

DEST = Path(__file__).with_name("RelrRustSettleMir.lean")
SRC = ROOT / "crates/bald-layout-records/src/relr.rs"


def compile_mir(mir):
    # Compile the entire real crate. Collect the actual dependency paths
    # for separate rustc invocations on the tiny mutated modules below.
    cargo = subprocess.run(
        [
            "cargo",
            "rustc",
            "--locked",
            "--lib",
            "-p",
            "bald-layout-records",
            "--message-format=json-render-diagnostics",
            "--",
            "-C",
            "overflow-checks=no",
            f"--emit=mir={mir}",
        ],
        cwd=ROOT,
        capture_output=False,
        stdout=subprocess.PIPE,
        check=True,
        text=True,
    )
    deps, libs = set(), []
    for line in cargo.stdout.splitlines():
        event = json.loads(line)
        if event["reason"] == "compiler-artifact":
            for file in event["filenames"]:
                deps.add(Path(file).parent)
                if event["target"]["name"] == "bald_elf_types" and file.endswith(".rlib"):
                    libs.append(file)
    (lib,) = libs
    return ["--extern", f"bald_elf_types={lib}", *(f"-Ldependency={d}" for d in sorted(deps))]


# The MIR uses references and wrappers with no operations on the payload
# other than taking a length and returning it unchanged. The specific
# Vec and slice instantiations lower to the same immutable list.
def call(dest, rhs, e):
    if rhs == "Option::<SettledTable<T>>::None":
        value = "none"
    elif rhs == "RelrPass::<T>::Retry":
        value = ".retry"
    elif m := re.fullmatch(r"(copy _\d+) as u64 \(IntToInt\)", rhs):
        value = operand(m[1], e)  # usize = u64 on the verification host
    elif m := re.fullmatch(r"\((copy _\d+),\)", rhs):
        value = operand(m[1], e)
    elif m := re.fullmatch(r"<impl FnOnce\(&T\) -> usize as FnOnce<\(&T,\)>>::call_once\((.*), (.*)\)", rhs):
        value = f"({operand(m[1], e)} {operand(m[2], e)})"
    elif m := re.fullmatch(r"<u64 as Ord>::(max|min)\((.*), (.*)\)", rhs):
        value = f"({m[1]} {operand(m[2], e)} {operand(m[3], e)})"
    elif m := re.fullmatch(
        r"settle_by::<T, Closure>\(copy _1, (.*), (.*), (.*), const ZeroSized: Closure\)", rhs
    ):
        args = " ".join(operand(x, e) for x in m.groups())
        value = f"settleBy {e['(*_1)']} {args} count"
    elif m := re.fullmatch(r"(.*)\(((?:move|copy) _\d+)\)", rhs):
        op = {
            "EntrySize::bytes": "(bytes {})",
            "SettledTable::<T>": "{}",
            "Option::<SettledTable<T>>::Some": "(some {})",
            "RelrPass::<T>::Ready": "(.ready {})",
            "<T as AsRef<[u64]>>::as_ref": "{}",
            "<Vec<u64> as Deref>::deref": "{}",
            "SettledTable::<&[u64]>": "{}",
        }.get(m[1])
        if op is None:
            return None
        value = op.format(operand(m[2], e))
    else:
        return None
    e[dest] = value
    return ""


def emit(mir):
    # Omit the separate compile-time evaluation copy of each const fn.
    text = re.sub(r"^// MIR FOR CTFE\nfn .*?^\}\n", "", mir.read_text(), flags=re.MULTILINE | re.DOTALL)
    # Normalize the enclosing module of the standalone negative controls.
    funcs = functions(text.replace("relr::", ""))
    out = [
        """-- Generated from rustc MIR by verification/relr_settle_mir.py.
namespace Relr.RustSettle.Mir

inductive Pass (α : Type) where
  | retry
  | ready (current : Option α)
  deriving DecidableEq, Repr"""
    ]

    def define(sig, suffix, env, finish=lambda e: e["_0"], **kwargs):
        body = paths(only(funcs, suffix), env, finish, call=call, **kwargs)
        out.append(block(f"def {sig} :=", body))

    define("bytes (w : Nat)", "::bytes(_1: EntrySize) -> u64", {"(_1.0: u64)": "w"})
    define(
        "view (xs : List Nat)",
        "::as_view(_1: &SettledTable<Vec<u64>>) -> SettledTable<&[u64]>",
        {"((*_1).0: std::vec::Vec<u64>)": "xs"},
    )
    define("words (xs : List Nat)", "::words(_1: SettledTable<&[u64]>) -> &[u64]", {"(_1.0: &[u64])": "xs"})
    define("count (xs : List Nat)", "fn settle::{closure#0}(_1: Closure, _2: &T) -> usize", {"_2": "xs"})
    table = "((_2 as Some).0: ReservedTable<T>)"
    args = {"(*_1)": "hint", "_2": "table", "_3": "w", "_4": "other"}
    define(
        "settleBy {α : Type} (hint : Nat) (table : Option (Nat × α)) (w : Nat)\n"
        "    (other : Bool) (len : α → Nat) : Nat × Pass α",
        "fn settle_by(_1: &mut u64, _2: Option<ReservedTable<T>>, _3: EntrySize, "
        "_4: bool, _5: impl FnOnce(&T) -> usize) -> RelrPass<T>",
        args | {"_5": "len"},
        lambda e: f"({e['(*_1)']}, {e['_0']})",
        writes=("(*_1)",),
        payload={
            "_2": ("(available, data)", {f"({table}.0: u64)": "available", f"({table}.1: T)": "data"}, "1")
        },
    )
    define(
        "settle (hint : Nat) (table : Option (Nat × List Nat)) (w : Nat)\n"
        "    (other : Bool) : Nat × Pass (List Nat)",
        "fn settle(_1: &mut u64, _2: Option<ReservedTable<T>>, _3: EntrySize, _4: bool) -> RelrPass<T>",
        args,
    )
    return "\n\n".join(out) + "\n\nend Relr.RustSettle.Mir\n"


CASES = [
    ("needed > available", "needed >= available", 8, True),
    ("available.max(needed)", "available.min(needed)", 24, True),
    ("if other_sizes_fit", "if !other_sizes_fit", 24, False),
    ("count as u64 * size.bytes()", "count as u64 + size.bytes()", 8, True),
    ("needed > available", "available > needed", 4, True),
]


def controls(directory, deps, original):
    lean = [original]
    tests = []
    src = SRC.read_text()
    path = directory / "relr.rs"
    first = directory / "layout.mir"
    path.write_text(src)
    command = [
        "rustc",
        "--edition=2024",
        "--crate-type=rlib",
        "-C",
        "overflow-checks=no",
        *deps,
        "--out-dir",
        directory,
        f"--emit=mir={first},link={directory}/librelr.rlib",
        path,
    ]
    subprocess.run(command, check=True)
    check(emit(first) == original, "the isolated layout module differs from Cargo")
    for i, (before, after, available, fit) in enumerate(CASES):
        check(src.count(before) == 1, before)
        path.write_text(src.replace(before, after))
        subprocess.run(command, check=True)
        mutant = emit(first)
        check(mutant != original, before)
        boolean = str(fit).lower()
        exe = directory / "verify"
        probe = f"""
            use relr::{{EntrySize, ReservedTable, RelrPass, settle}};
            use bald_elf_types::Arch;
            fn main() {{
                let mut hint = 0;
                let t = ReservedTable {{ bytes: {available}, words: vec![12u64] }};
                let outcome = settle(&mut hint, Some(t), EntrySize::of(Arch::X86_64), {boolean});
                match outcome {{
                    RelrPass::Retry => println!("({{}}, .retry)", hint),
                    RelrPass::Ready(Some(t)) => println!("({{}}, .ready (some {{:?}}))", hint, t.as_view().words()),
                    RelrPass::Ready(None) => panic!("missing table"),
                }}
            }}
        """
        subprocess.run(
            ["rustc", "--edition=2024", *deps, "--extern", f"relr={directory}/librelr.rlib", "-o", exe, "-"],
            input=probe,
            text=True,
            check=True,
        )
        actual = subprocess.check_output([exe], text=True, timeout=5).strip()
        lean.append(mutant.replace("Relr.RustSettle.Mir", f"Mutation{i}"))
        args = f"0 (some ({available}, [12])) 8 {boolean}"
        tests.append(
            f"  unless Mutation{i}.settle {args} == {actual} do\n"
            f'    throw (IO.userError "settlement mutant {i} disagrees with rustc")\n'
            f"  unless Relr.RustSettle.Mir.settle {args} != {actual} do\n"
            f'    throw (IO.userError "settlement mutant {i} survived")'
        )
    lean.append("def main : IO Unit := do\n" + "\n".join(tests))
    driver = directory / "Controls.lean"
    driver.write_text("\n".join(lean))
    subprocess.run(["lean", "--run", driver], check=True)
    print(f"RELR settlement matched {len(CASES)} changed Rust executables with distinct observations")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    action = parser.add_mutually_exclusive_group(required=True)
    action.add_argument("--check", action="store_true")
    action.add_argument("--write", action="store_true")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="relr-settle-") as temp:
        directory = Path(temp)
        mir = directory / "cargo.mir"
        deps = compile_mir(mir)
        result = emit(mir)
        if args.write:
            DEST.write_text(result)
        else:
            check(DEST.read_text() == result, "settlement MIR changed, regenerate with --write and re-prove")
            controls(directory, deps, result)


if __name__ == "__main__":
    main()
