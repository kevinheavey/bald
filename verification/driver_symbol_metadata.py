"""Check the tiny symbol_metadata projection against both pinned MIR modes.

python3 -B verification/driver_symbol_metadata.py AENEAS NEW_OUTPUT
Use the checked and unchecked clean imports separately for the Lean proofs.
This is an operand projection: ordinary borrows, moves, drops, allocation,
iterator adaptors, ordered Rayon collection and the 64-bit target are trusted.
The symbolic lowering is checked before pinning the complete control bytes.
"""
import argparse
import hashlib
from pathlib import Path
import re
import subprocess

ROOT = Path(__file__).resolve().parents[1]
LEAN = ROOT / "verification/aeneas/DriverSymbolMetadataExtracted.lean"
FRONT = r"""
set -e
root=$PWD
aeneas=$1/bin/aeneas
charon=$1/charon/bin/charon
out=$2
export CHARON_TOOLCHAIN_IS_IN_PATH=1 CARGO_TARGET_DIR="$out/target"
export CARGO_PROFILE_DEV_OVERFLOW_CHECKS=$3 CARGO_PROFILE_DEV_DEBUG_ASSERTIONS=$3
source scripts/aeneas-control.sh
control_environment
for pk in bald-layout-records bald-output-build bald-layout-types bald-par bald-output; do
    frontend --ullbc --dest "$out" -- --locked --no-default-features --lib -p "$pk"
done
cd "$out"
function extract_control(){ local file=$1;shift;local args=();while [ "$#" -gt 0 ];do args+=(-control-data "$1" -control-function "$1=$2");if [ "$3" != - ];then args+=(-control-source "$1=$3");fi;shift 3;done;"$aeneas" -backend lean -lean-control -dest . "${args[@]}" "$file.ullbc"; }
extract_control bald_layout_records create 'GlobalSymbols*::new' 'local_count <= records.len()' prefix 'GlobalSymbols*::local_count' - records 'GlobalSymbols*::deref' 'self.records'
extract_control bald_output_build gather 'symbol_metadata::symbol_metadata' - lengths 'symbol_metadata::{impl * for *::{closure*}*}::call_mut' 'chunk.len()' localSum 'symbol_metadata::{impl * for *::{closure#1}*}::call_mut' 'chunk.iter().map' localBody 'symbol_metadata::{impl * for *::{closure#1}*}::call' 'chunk.iter().map' globalSum 'symbol_metadata::{impl * for *::{closure#2}*}::call' 'chunk.iter().map' localName 'symbol_metadata::{closure#1}::{impl * for *::{closure*}*}::call_mut' 'name.len() + 1' globalName 'symbol_metadata::{closure#2}::{impl * for *::{closure*}*}::call_mut' 'name.len() + 1'
extract_control bald_layout_types globals globals 'self.global_syms.local_count()'
extract_control bald_par chunks chunks 'x.par_chunks(size)'
extract_control bald_output caller write_inner - fold 'write_inner::{impl * for *::{closure*}*}::call_mut' 'count.checked_add(chunk.len())' cap 'write_inner::{closure}::{impl * for *::{closure*}*}::call_once' 'count <= 16' job 'write_inner::{impl * for *::{closure*}*}::call' 'symbol_metadata(par'
"""

CRATES = ["layout_records", "layout_types", "output_build", "par", "output"]


def require(ok, why):
    if not ok:
        raise ValueError(why)


def graphs(texts):
    result = {}
    for text in texts:
        for i, name in enumerate(re.findall(r"^def fn_(\w+) : Program", text, re.M)):
            start = text.index(f"private def blocks{i}_0 :")
            end = text.index(f"def fn_{name} :", start)
            result[name] = [l.strip() for l in text[start:end].splitlines()
                            if l.startswith(("  some ", "  none"))]
    return result


def path(rows, start=0, stop=None, arms=None):
    pc = start
    seen = {}
    while True:
        require(pc not in seen and rows[pc].startswith("some ⟨"), f"bad block {pc}")
        row = seen[pc] = rows[pc]
        if pc == stop or "], .ret⟩" in row:
            return seen
        if jump := re.search(r"\], \.jump (\d+)⟩", row):
            pc = int(jump[1])
        else:
            require(arms and pc in arms, f"unexpected exit {pc}")
            labels = dict(re.findall(r'\("(true|false)", (\d+)\)', row))
            pc = int(labels[arms[pc]])


def expect(row, *pieces):
    for p in pieces:
        require(p in row, f"missing {p} in {row[:80]}")


def code(rows):
    for row in rows.values():
        for kind, place, expr in re.findall(r'\.(assign|call) "(_\d+)" "([^"]+)"', row):
            yield kind, place, expr


def startup(g):
    """Read both short circuits and the successful startup arm."""
    c = g["caller"]
    expect(c[0], '"_12" "copy _2.layout"')
    for early in [15, 17]:
        failed = path(c, 13, 27, {15: "true", early: "false"})
        expect(failed[26], '"_56" "const false"')
    v = path(c, 13, 30, {15: "true", 17: "true", 27: "true"})
    expect(v[13], '"_51" "&(*_12).symbols.symtab.local_chunks"', '"_55" "&(*_12).symbols.symtab"',
           '.call "_54"', '::globals', '(move _55)')
    expect(v[14], '"_52" "copy _54.0"', '"_53" "copy _54.1"', '"_59" "&(*_51)"', '.call "_58"', '::len')
    expect(v[16], '"_62" "&(*_52)', '.call "_61"', '::len', '(move _62)')
    expect(v[18], '"_69" "&(*_51)"', '.call "_68"', '::deref')
    expect(v[19], '"_67" "&(*_68)', '.call "_66"', '::iter')
    expect(v[20], '&two-phase-mut _66', '"_71" "&(*_52)', '.call "_70"', '::len')
    expect(v[21], '.call "_64"', '::try_fold', '(move _65, move _70, move _72)')
    expect(v[22], '"_63" "&_64"', '.call "_56"', '::is_some', '(move _63)')
    expect(v[27], '"_74" "&(*_12)"', '"_75" "&_56"', '_0: move _74, _1: move _75',
           '"_80" "copy _56"', '.value "move _80"')
    expect(v[28], '"_82" "&_73"', '.call "_81"', '(move _82, move _83)')
    expect(v[30], '"_79" "(move _81, move _85)"')
    job = path(g["job"])
    expect(job[0], '&(*(*_1)._0).symbols.symtab', 'copy (*(*_1)._1)',
           '::symbol_metadata::symbol_metadata', '(move _4, move _5, move _7)')
    fold = path(g["fold"])
    expect(fold[0], 'move _2.0', 'move _2.1', 'copy _3', '&(*(*_4))', '.call "_7"', '::len')
    expect(fold[1], '.call "_5" "core::num::{usize}::checked_add(move _6, move _7)"')
    expect(fold[2], '::{closure}::{closure}', '.call "_0"', '::filter', '(move _5, move _9)')
    cap = path(g["cap"])[0]
    expect(cap, 'move _2.0', 'copy (*_3)', 'copy _4', '"_0" "move _5 <=')
    expect(v[15], '"_57" "move _58 <=', '.value "move _57"')
    expect(v[17], '"_60" "move _61 <=', '.value "move _60"')
    return [re.search(r'<= const (\d+)usize', s)[1] for s in (cap, v[15], v[17])]


def backing(g):
    create = path(g["create"])
    expect(create[0], '"_4" "copy _2"', '"_6" "&_1"', '.call "_5"', '::len', '(move _6)')
    expect(create[1], '"_3" "move _4 <= move _5"', '"_8" "move _1"', '"_9" "copy _2"',
           'GlobalSymbols { records: move _8, local_count: move _9 }')
    expect(create[2], '.call "_0"', '::then_some', '(move _3, move _7)')
    expect(path(g["prefix"])[0], '"_0" "copy (*_1).local_count"')
    records = path(g["records"])
    expect(records[0], '&(*_1).records', '&(*_4)', '.call "_2"', '::deref', '(move _3)')
    expect(records[1], '"_0" "&(*_2) with_metadata(read _2.metadata)"')
    getters = path(g["globals"])
    expect(getters[0], '&(*_1).global_syms', '.call "_3"', '::deref', '(move _4)')
    expect(getters[1], '"_2" "&(*_3)', '&(*_1).global_syms', '.call "_6"', '::local_count')
    expect(getters[2], '"_0" "(move _2, move _6)"')
    expect(path(g["chunks"])[0], '&(*_2)', 'copy _3', '.call "_0"', '::par_chunks<', '(move _4, move _5)')


def closures(g, arithmetic):
    expect(path(g["lengths"])[0], 'move _2.0', '&(*(*_3))', '.call "_0"', '::len', '(move _4)')
    expect(path(g["localSum"])[0], '{closure#1}', '::call', '(move _3, move _2)')
    increments = []
    for i, (body, item) in enumerate([("localBody", "localName"), ("globalSum", "globalName")], 1):
        loop = path(g[body])
        expect(loop[0], 'move _2.0', 'read', '.call "_5"', '::iter', '(move _6)')
        expect(loop[1], f'{{closure#{i}}}::{{closure}}', '.call "_4"', '::map', '(move _5, move _7)')
        expect(loop[2], '.call "_0"', '::sum', '(move _4)')
        name = path(g[item])
        expect(name[0], 'move _2.0', '"_4" "&(*_3).1"', '&(*(*_4))', '.call "_5"', '::len', '(move _6)')
        expect(name[1], f'_5 {arithmetic}.+ const ')
        increments.append(re.search(r'\.\+ const (\d+)usize', name[1])[1])
    return increments


def lower(texts, mode):
    g = graphs(texts)
    cap, chunks, globals_ = startup(g)
    backing(g)
    arithmetic = "panic" if mode == "checked" else "wrap"
    local, global_name = closures(g, arithmetic)
    rows = path(g["gather"], arms={4: "true"})
    expect(rows[4], '"_17" "copy _3"', '.value "move _17"')
    require(5 in rows and 10 not in rows, "serial arm")
    env = {"(*_2).local_chunks": "locals", "(*_2).global_syms": "records",
           "_1": "par", "_3": "true"}

    def arg(x):
        if literal := re.fullmatch(r"const (\d+)usize", x):
            return literal[1]
        key = re.sub(r"^(?:move |copy |&)", "", x)
        if borrow := re.fullmatch(r"\(\*(_\d+)\)(?: with_metadata\(read \1.metadata\))?", key):
            key = borrow[1]
        return env[key]

    def assign(x):
        if closure := re.fullmatch(r"bald_output_build::symbol_metadata::symbol_metadata::\{closure(#\d)?\} \{  \}", x):
            return {None: "List.length", "#1": "localSize", "#2": "globalSize"}[closure[1]]
        if binary := re.fullmatch(r"(.+) (panic|wrap)\.([*/]) (.+)", x):
            require(binary[2] == (arithmetic if binary[3] == "*" else "panic"), "arithmetic")
            return f"({arg(binary[1])} {binary[3]} {arg(binary[4])})"
        return arg(x)

    def call(x):
        if x == "rayon_core::current_num_threads()":
            return "workers"
        args = [arg(a) for a in x.rsplit("(", 1)[1][:-1].split(", ")]
        if "::deref<" in x or "::iter<" in x or "::collect<" in x:
            return args[0]
        if "::map<" in x:
            return f"(List.map {args[1]} {args[0]})"
        if "::sum<" in x:
            return f"{args[0]}.sum"
        if "::clamp(" in x:
            return f"(min (max {args[0]} {args[1]}) {args[2]})"
        if "::len<" in x:
            return f"{args[0]}.val.length"
        if "::max(" in x:
            return f"(max {args[0]} {args[1]})"
        if "::chunks<" in x:
            require(args[0] == "par", "foreign par")
            return f"(bald_par.pieces {args[2]} {args[1]})"
        raise ValueError(x)

    fields = {}
    for kind, slot, x in code(rows):
        if slot == "_15":
            for i, v in enumerate(x[1:-1].split(", ")):
                env[f"_15.{i}"] = arg(v)
        elif slot == "_0":
            require(x.startswith("bald_output_build::symbol_metadata::SymbolMetadata {"), "return")
            fields = {k: arg(v) for k, v in re.findall(r"(\w+): (move _\d+|copy _\d+)", x)}
        else:
            env[slot] = call(x) if kind == "call" else assign(x)
    require(set(fields) == {"n_locals", "local_bytes", "global_chunk", "global_bytes"}, "record")
    body = "\n    ".join(f"{k} := {v}" for k, v in fields.items())
    return f"""import HeaderHandover
import ParLaws

/-! Normal operand projection generated by driver_symbol_metadata.py.
Slice lengths and usize arithmetic are lifted to Nat on the domain
proved in DriverSymbolMetadata. The global map uses ParModel.pieces. -/
open Aeneas Aeneas.Std
namespace DriverSymbolMetadata

abbrev Sym := bald_output_header_layout.bald_elf_abi.Sym × Slice Std.U8

def create (records : Slice Sym) (hidden : Nat) : Option (Slice Sym × Nat) :=
  if hidden ≤ records.val.length then some (records,hidden) else none

def step (n : Nat) (chunk : List Sym) : Option Nat :=
  (if n + chunk.length ≤ Std.Usize.max then some (n + chunk.length) else none).filter
    fun count => count ≤ {cap}

def tiny (locals : List (List Sym)) (records : Slice Sym) : Bool :=
  decide (locals.length ≤ {chunks}) && decide (records.val.length ≤ {globals_}) &&
    (locals.foldlM step records.val.length).isSome

def localSize (chunk : List Sym) := (chunk.map fun s => s.2.val.length + {local}).sum
def globalSize (chunk : Slice Sym) := (chunk.val.map fun s => s.2.val.length + {global_name}).sum

structure Metadata where
  n_locals : Nat
  local_bytes : List Nat
  global_chunk : Nat
  global_bytes : List Nat
  deriving DecidableEq

def serial (workers : Nat) (locals : List (List Sym)) (records : Slice Sym) : Metadata :=
  {{ {body} }}

/-- The tiny projection stops before the alternative join. -/
def direct (workers : Nat) (locals : List (List Sym)) (records : Slice Sym) :=
  if tiny locals records then some (serial workers locals records) else none

#print axioms create
#print axioms direct
end DriverSymbolMetadata
"""


SHARED = {
    "layout_records": "dd00d5ed20737a6a6d32e8aab9b1b9ad8ae442517e97e59c5a0487236c2bba16",
    "layout_types": "06a3a39ed6de9672d1149528ec57dbc5fa3a6b38ab24152f51c0d9d66e58e46b",
    "par": "e8da0f392cfb9bc095d5c33a14d280f54e40d6b0214496bd7ad5ebd5b128b394",
}
PINS = {
    "checked": dict(SHARED,
                    output="778afbddf9f37304ca358ff1aca5b63a74dd989b7b4b742ce9b5f8b4a6281465",
                    output_build="0df4492d2f4c286f319ef02ea9dd37745a776e26ead85674933eee4c75566360"),
    "unchecked": dict(SHARED,
                      output="8b80dd0f007260bfdfd50b1427e40b0164bd93d5553b1e4f5373fbe4cdc55015",
                      output_build="8364a115aa0bf8b8148c842260e9bdd2c15b71963f4c4ae12d1884ad694b9181"),
}


def check(out, mode):
    texts = {k: (out / f"Control_bald_{k}.lean").read_text() for k in CRATES}
    expected = LEAN.read_text()
    require(lower(texts.values(), mode) == expected, "stale Lean lowering")
    # Test the lowering itself, without the complete control fingerprints.
    for crate, old, new, index in [
            ("output_build", ".+ const 1usize", ".+ const 0usize", 0),
            ("output_build", ".+ const 1usize", ".+ const 0usize", 1),
            ("output_build", "const 1024usize", "const 1usize", 0),
            ("output_build", "const 2usize", "const 3usize", 0),
            ("output_build", '("true", 5), ("false", 10)', '("true", 10), ("false", 5)', 0),
            ("layout_records", "move _4 <= move _5", "move _4 < move _5", 0),
            ("output", "move _5 <= const 16usize", "move _5 <= const 15usize", 0),
            ("output", "checked_add(move", "wrapping_add(move", 0),
            ("output", "(move _65, move _70, move _72)", "(move _65, move _58, move _72)", 0),
            ("par", "::par_chunks", "::par_chunks_exact", 0)]:
        parts = texts[crate].split(old)
        require(len(parts) > index + 1, f"mutation site missing: {old}")
        mutated = texts.copy()
        mutated[crate] = old.join(parts[:index + 1]) + new + old.join(parts[index + 1:])
        try:
            unchanged = lower(mutated.values(), mode) == expected
        except (ValueError, KeyError):
            unchanged = False
        require(not unchanged, f"surviving mutation: {old}")
        print(mode, "rejected", crate, old, index)
    for k, text in texts.items():
        require(hashlib.sha256(text.encode()).hexdigest() == PINS[mode][k], f"control drift: {k}")
    print(mode, "verified")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("aeneas", type=Path)
    parser.add_argument("out", type=Path)
    parser.add_argument("--retained", action="store_true", help="audit already extracted pinned controls")
    args = parser.parse_args()
    for mode in PINS:
        out = args.out.resolve() / mode
        if not args.retained:
            out.mkdir(parents=True)
            subprocess.run(["bash", "-c", FRONT, "metadata", args.aeneas.resolve(), out,
                            str(mode == "checked").lower()], cwd=ROOT, check=True)
        check(out, mode)


if __name__ == "__main__":
    main()
