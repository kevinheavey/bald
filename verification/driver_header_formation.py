"""Lower the fresh x86-64 output caller to DriverHeaderFormationExtracted.

Run python3 verification/driver_header_formation.py AENEAS OUT (new OUT).
Charon's two real overflow configurations are independent inputs. Check
the stored Lean lowering byte for byte. Compile it and the adjoining
proofs against the clean output-notes catalog in each mode separately.

Normal operand projection, not a Rust memory semantics. Require stable
borrows, successful calls and conditional drops, ordered join results,
correct globals/metadata, and ordinary library iterator semantics.
Allocation is the fresh, non-sparse, unprepared, non-streaming route,
current_len zero, comparison off, no split debug file. The full control
fingerprints additionally pin erased effects, types and library names.
"""
import argparse
import hashlib
from pathlib import Path
import re
import subprocess


ROOT = Path(__file__).resolve().parents[1]
LEAN = ROOT / "verification/aeneas/DriverHeaderFormationExtracted.lean"
DIGEST = {
    "checked": "90d44f1734fa6e7e0139a99493c720e79383727c08fd6aae766b7918b5e9c641",
    "unchecked": "2a5a3e04fc352eddec3f506092841353339dbac38fd8c2e9c7772b37f6848ff2",
}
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
frontend --ullbc --dest "$out" -- --locked --no-default-features --lib -p bald-output
mkdir -p "$out/side"
for pk in bald-output-section-headers bald-layout-types; do
    frontend --ullbc --dest "$out/side" -- --locked --no-default-features --lib -p "$pk"
done
cd "$out"
"$A/bin/aeneas" -backend lean -lean-control -dest . -control-data write -control-function 'write=write_inner' -control-data meta -control-function 'meta=write_inner::{impl * for *::{closure*}*}::call' -control-source 'meta=symbol_metadata(par' -control-data opening -control-function 'opening=write_inner::{impl * for *::{closure*}*}::call_once' -control-source 'opening=open_and_plan(' -control-data writer -control-function 'writer=write_inner::{impl * for *::{closure*}*}::call_once' -control-source 'writer=let written = write_parallel(' bald_output.ullbc
cd side
ln -s ../bald_output.ullbc .
"$aeneas" -backend lean -lean-control -dest . -control-data outer -control-function 'outer=write_reusing' -control-data retaining -control-function 'retaining=write_retaining' bald_output.ullbc
"$aeneas" -backend lean -lean-control -dest . -control-data offset -control-function 'offset=shoff' bald_output_section_headers.ullbc
"$aeneas" -backend lean -lean-control -dest . -control-data globals -control-function 'globals=globals' -control-source 'globals=self.global_syms.local_count()' bald_layout_types.ullbc
"""


def require(test, message):
    if not test:
        raise ValueError(message)


def programs(text):
    result = {}
    for i, name in enumerate(("write", "meta", "opening", "writer")):
        start = text.index(f"private def blocks{i}_0 :")
        end = text.index(f"def fn_{name} :", start)
        result[name] = [s.strip() for s in text[start:end].splitlines()
                        if s.startswith(("  some ", "  none"))]
    return result


def path(rows, choices, stop):
    """Walk only actual successors. No unknown switch defaults."""
    pc = 0
    seen = set()
    while True:
        require(pc not in seen and pc < len(rows), f"bad edge {pc}")
        seen.add(pc)
        row = rows[pc]
        require(row.startswith("some ⟨["), f"unwind {pc}")
        yield pc, row
        if pc == stop:
            return
        if jump := re.search(r"\], \.jump (\d+)⟩", row):
            pc = int(jump[1])
        else:
            require("], .switch " in row and pc in choices, f"unexpected switch {pc}")
            arms = {name.split("::")[-1]: int(n) for name, n in re.findall(r'\("([^"]+)", (\d+)\)', row)}
            require(choices[pc] in arms, f"arm {pc}")
            pc = arms[choices[pc]]


def expect(row, *parts):
    for s in parts:
        require(s in row, f"missing {s} in {row[:90]}")


def assignments(row):
    return re.findall(r'\.(assign|call) "(_\d+)" "([^"]+)"', row)


def record(expr):
    return dict(re.findall(r'(\w+): (?:move|copy) (_\d+)', expr))


def args(expr):
    return expr.rsplit("(", 1)[1][:-1].split(", ")


def jobs(program, strip, small_chunks, small_globals, folded):
    """Check both startup schedules and both successful Try extractions."""
    tiny = small_chunks and small_globals and folded
    choices = {k: str(v).lower() for k, v in [
        (6, strip), (15, small_chunks), (17, small_globals), (27, tiny), (51, strip)]}
    choices.update({42: "Continue", 47: "Continue"})
    rows = dict(path(program["write"], choices, 69))
    expect(rows[0], '"_12" "copy _2.layout"', '"_13" "copy _2.strip_all"',
           '"_11" "copy _2.resolution"', '"_10" "copy _2.files"')
    expect(rows[6], '"_38" "copy _13"', '.value "move _38"')
    if strip:
        expect(rows[7], '"_40" "&(*_12).relocations.emit_relocs"', '::is_empty', '(move _40)')
        expect(rows[8], '"_37" "~(move _39)"')
    else:
        expect(rows[9], '"_37" "const true"')
    expect(rows[10], '"_45" "&(*_12).sections.outsecs"', '"_44" "&(*_45)"', '.call "_43"', '::deref', '(move _44)')
    expect(rows[11], '"_42" "&(*_43) with_metadata(read _43.metadata)"', '"_49" "&(*_12).sections.order"',
           '"_48" "&(*_49)"', '.call "_47"', '::deref', '(move _48)')
    expect(rows[12], '"_46" "&(*_47) with_metadata(read _47.metadata)"', '"_50" "copy _37"',
           '.call "_41" "bald_output_section_headers::section_names',
           '(move _42, move _46, move _50)')
    expect(rows[13], '&(*_12).symbols.symtab.local_chunks', '&(*_12).symbols.symtab"', '::globals')
    expect(rows[14], '"_52" "copy _54.0"', '"_53" "copy _54.1"')
    expect(rows[15], '_58 <= const 16usize', '.value "move _57"')
    if small_chunks:
        expect(rows[17], '_61 <= const 16usize', '.value "move _60"')
    if small_chunks and small_globals:
        expect(rows[21], '::try_fold', '(move _65, move _70, move _72)')
        expect(rows[22], '_64', '.call "_56"', '::is_some')
    else:
        expect(rows[26], '"_56" "const false"')
    expect(rows[27], '"_74" "&(*_12)"', '"_75" "&_56"', '_0: move _74, _1: move _75',
           '_4: copy _10, _5: copy _12', '"_80" "copy _56"', '.value "move _80"')
    if tiny:
        expect(rows[28], '"_82" "&_73"', '.call "_81"', '(move _82, move _83)')
        expect(rows[29], '"_86" "move _76"', '.call "_85"', '(move _86, move _87)')
        expect(rows[30], '"_79" "(move _81, move _85)"')
    else:
        expect(rows[37], '::current_num_threads()')
        expect(rows[38], '_91 == const 1usize', '_73"', '_76"', '.call "_79" "bald_join::join',
               '(move _89, move _90, move _92, move _93)')
    expect(rows[40], '"_77" "move _79.0"', '"_78" "move _79.1"')
    expect(rows[41], '"_94" "copy _77.n_locals"', '"_95" "move _77.local_bytes"',
           '"_96" "copy _77.global_chunk"', '"_97" "move _77.global_bytes"',
           '"_107" "move _78"', '.call "_106"', '::branch')
    for pc, test, dest in [(42, "_106", "_110"), (47, "_115", "_119")]:
        expect(rows[pc], f'.variant "{test}"')
        expect(rows[pc + 1], f'"{dest}" "move ({test} as variant core::ops::control_flow::ControlFlow::Continue)._0"')
        bad = int(re.search(r'::Break", (\d+)', rows[pc])[1])
        expect(program["write"][bad], f'{test} as variant core::ops::control_flow::ControlFlow::Break',
               '.call "_0"', '::from_residual')
    expect(rows[44], '"_98" "move _105.output"')
    expect(rows[46], '"_116" "move _98"', '.call "_115"', '::branch')
    expect(rows[49], '_114.file', '_114.reused', '_114.prepared_map')
    expect(rows[51], '"_124" "copy _13"', '.value "move _124"')
    return rows


def closures(program):
    meta = dict(path(program["meta"], {}, 1))
    expect(meta[0], '&(*(*_1)._0).symbols.symtab', 'copy (*(*_1)._1)',
           '::symbol_metadata::symbol_metadata', '(move _4, move _5, move _7)')
    opening = dict(path(program["opening"], {2: "false"}, 10))
    expect(opening[0], '"_12" "&(*_1._5)"', '::JobLayout', '::of', '(move _12)')
    expect(opening[1], '(*_1._5).image.file_data_end', '::uses_slots')
    expect(opening[6], 'const false')
    expect(opening[7], 'files: move _10, job_layout: move _11', 'file_data_end: move _13', 'slots: move _14')
    expect(opening[8], 'bald_output_prepare::open_and_plan', '(move _4, move _5)')
    writer = dict(path(program["writer"], {}, 10))
    expect(writer[1], '&two-phase-mut _1._1', '::bytes_mut')
    expect(writer[2], 'FilePages', '::bind')
    expect(writer[3], '(*_1._7)', '(*_1._8)', 'resolution: move _25, layout: move _26')
    expect(writer[6], '(*_1._8).symbols.symtab.local_chunks')
    expect(writer[7], '(*_1._8).symbols.symtab.global_syms')
    expect(writer[8], '"_51" "&(*_52)', '"_58" "&(*_1._17)"', '"_57" "&(*_58)"', '.call "_56"', '(move _57)')
    expect(writer[9], '"_55" "&(*_56)', '"_62" "&(*_1._18)"', '"_61" "&(*_62)"', '.call "_60"', '(move _61)')
    expect(writer[10], '"_59" "&(*_60)', 'local_chunks: move _47, global_syms: move _51',
           'local_meta: move _55, global_meta: move _59', '::TailWritePlan', 'symbols: move _46, sections: move _70, shnum: move _71',
           'inputs: move _20', 'tail: move _45', 'bald_output::write_parallel', '(move _16, move _17)')
    return writer


def transport(rows, writer, values):
    """Follow copies into settle, set_len, MapRequest and the actual scope closure."""
    seen = {}

    def resolve(arg):
        return values.get(arg.split()[-1].strip("&(*)"), "?")

    for pc, row in rows.items():
        if pc <= 69:
            continue
        for kind, slot, expr in assignments(row):
            if kind == "call":
                for name, index in [("::settle", 3), ("::set_len", 1), ("::map_output", 1),
                                    ("::in_place_scope", 1)]:
                    if name in expr:
                        seen[name] = resolve(args(expr)[index])
            elif "MapRequest {" in expr or "::{closure#10} {" in expr:
                values[slot] = {k: resolve(v) for k, v in record(expr).items()}
            else:
                values[slot] = resolve(expr)
    require(seen["::settle"] == seen["::set_len"] == "size", "resize")
    mapping = seen["::map_output"]
    require(mapping["total_size"] == "size" and mapping["symtab_off"] == "base.val", "map extent")
    capture = seen["::in_place_scope"]
    for field, origin in [("_7", "resolution"), ("_8", "layout"), ("_17", "localMeta"),
                          ("_18", "globalMeta"), ("_19", "chunk"), ("_20", "strip")]:
        require(capture[field] == origin, f"scope field {field}")
    slots = {}
    for kind, slot, expr in assignments(writer[10]):
        if field := re.fullmatch(r"(?:copy \(\*(_1\._\d+)\)|move (_1\._\d+))", expr):
            slots[slot] = capture[(field[1] or field[2])[3:]]
        if "SymbolTablePlan {" in expr:
            symbols = record(expr)
            require(symbols["gchunk"] == "_63" and symbols["strip"] == "_64", "symbol captures")
            require([slots[symbols[k]] for k in ("symtab_off", "symtab_size", "strtab_off",
                                                  "strtab_size", "first_global")] ==
                    ["base.val", "sy", "strings", "st", "first"], "writer symbol arguments")
    require(slots["_70"] == "plan" and slots["_71"] == "count", "writer plan and count")


def lower(program, strip, mode):
    """Substitute the MIR copies. Arithmetic is lifted to Nat on a generated
    domain of non-wrapping operations, proved separately in Lean."""
    writer = closures(program)
    for a in (False, True):
        for b in (False, True):
            for fold in (False, True):
                jobs(program, strip, a, b, fold)
    choices = {6: str(strip).lower(), 15: "true", 17: "true", 27: "true",
               42: "Continue", 47: "Continue", 51: str(strip).lower(),
               72: "false", 78: "Continue", 81: "false", 113: "Continue", 118: "false",
               119: "false", 120: "false", 128: "Continue", 131: "false", 135: "true",
               136: "false", 141: "false", 144: "Continue", 162: "false", 183: "None", 207: "Continue"}
    rows = dict(path(program["write"], choices, 212))
    env = {"_11": "resolution", "_12": "layout", "_13": "strip", "_41": "names",
           "_52": "globals", "_53": "r.localGlobals", "_94": "r.locals",
           "_95": "localMeta", "_96": "chunk", "_97": "globalMeta",
           "(*_12).image.file_data_end": "r.dataEnd", "(*_12).target.arch": "r.tail.arch",
           "(*_12).image.no_section_headers": "false", "(*_12).sections.order": "r.tail.order"}
    guards = []
    flag = "(!r.tail.emit_relocs.val.isEmpty)" if strip else "true"
    lines = [f"let names ← section_names r.tail.outsecs r.tail.order {flag}"]

    def get(x):
        if literal := re.fullmatch(r"const (\d+)u(?:size|64|32)", x):
            return literal[1]
        key = re.sub(r"^(?:copy |move |&)", "", x)
        if borrow := re.fullmatch(r"\(\*(_\d+)\)(?: with_metadata\(read \1.metadata\))?", key):
            key = borrow[1]
        return env[key]

    def bound(value, bits=64):
        guards.append(f"{value} < 2^{bits}")

    def assign(x):
        if binary := re.fullmatch(r"(.+) (panic|wrap)\.([+*/]) (.+)", x):
            op = binary[3]
            require(binary[2] == ("panic" if mode == "checked" or op == "/" else "wrap"), "overflow mode")
            left, right = get(binary[1]), get(binary[4])
            value = f"({left} {op} {right})"
            if op == "/":
                guards.append(f"0 < {right}")
            else:
                bound(value)
            return value
        if cast := re.fullmatch(r"cast<u(32|64)>\((.*)\)", x):
            value = get(cast[2])
            bound(value, int(cast[1]))
            return value
        return get(x)

    def invoke(x):
        operands = [get(arg) for arg in args(x)]
        if "::deref" in x or "::iter<" in x:
            return operands[0]
        if "::sum<" in x:
            value = {"localMeta": "r.localNames.sum", "globalMeta": "r.globalNames.sum"}[operands[0]]
            bound(value)
            return value
        if "::len<" in x:
            return {"globals": "r.globals", "r.tail.order": "(Slice.len r.tail.order)"}[operands[0]]
        if "::sym_size" in x:
            name = "width" if pc == 60 else "divisor"
            lines.append(f"let {name} ← bald_layout_placement.sym_size {operands[0]}")
            return name + ".val"
        if "::align_up_pow2" in x:
            data, alignment = operands
            lines.append(f"let base ← bald_output_notes.bald_arithmetic.align_up_pow2 {data} {alignment}#u64")
            return "base.val"
        if "::headers<" in x:
            names, end, count, off = operands
            lines.append(f"let plan ← SectionNames.headers {names} (word {end}) (word {count}) {off}")
            return "plan"
        if "::shoff<" in x:
            lines.append(f"let shoff := {operands[0]}.shoff")
            return "shoff"
        if "::count<" in x or "::file_size<" in x:
            name, fn = ("count", "count") if pc == 67 else ("size", "file_size")
            lines.append(f"let {name} ← SectionHeaderPlan.{fn} " +
                         " ".join("base" if s == "base.val" else s for s in operands))
            return name
        raise ValueError(x)

    for pc, row in rows.items():
        if not 52 <= pc <= 69:
            continue
        writes = assignments(row)
        if pc == 63:
            # Record-only closures end here. Check the exact borrowed base
            # again at the writer. No record closures are executed here.
            writes = writes[next(i for i, (_, _, x) in enumerate(writes) if "{closure#6} {" in x) + 1:]
        for kind, slot, x in writes:
            if slot == "_123":
                for index, (label, arg) in enumerate(zip(("sy", "st", "first"), x[1:-1].split(", "), strict=True)):
                    lines.append(f"let {label} : Nat := {get(arg)}")
                    env[f"{slot}.{index}"] = label
            else:
                value = invoke(x) if kind == "call" else assign(x)
                if pc == 63 and " + " in value:
                    lines.append(f"let strings := {value}")
                    value = "strings"
                env[slot] = value
    transport(rows, writer, env)
    lines.append("ok (⟨⟨base,word sy,word strings,word st,⟨BitVec.ofNat _ first⟩⟩,plan,count,size⟩,shoff,size)")
    suffix = "Stripped" if strip else "Full"
    domain = " ∧\n  ".join(dict.fromkeys(guards))
    # Inline the let operands into the proof obligations.
    for line in reversed(lines):
        if " := " in line:
            domain = re.sub(r"\b" + line.split()[1] + r"\b", line.split(" := ")[1], domain)
    domain = domain.replace("width.val", "24").replace("divisor.val", "24").replace("base.val", "r.start")
    return (f"def safe{suffix} (r : Request) : Prop :=\n  {domain}\n\n"
            f"def mir{suffix} (r : Request) : Result (Sized × Std.U64 × Std.U64) := do\n  " +
            "\n  ".join(lines) + "\n")


def projection(text, mode):
    graph = programs(text)
    return """import DriverProductionExtentPlan

/-! Generated by driver_header_formation.py from both normal controls.
The second and third results are the shoff observation and the size
copied into the mapping request. At the writer site the projection
checks that plan, count and symbol fields have the same origins.
Nat operations are valid only under the accompanying safety predicates,
on the 64-bit target with section headers enabled and sym_size = 24. -/
open Aeneas Aeneas.Std Result
namespace DriverHeaderFormation
open DriverProductionExtent bald_output_section_headers

""" + lower(graph, False, mode) + "\n" + lower(graph, True, mode) + """
def safe (r : Request) := if r.strip then safeStripped r else safeFull r
def form (r : Request) := if r.strip then mirStripped r else mirFull r

#print axioms form
#print axioms safe
end DriverHeaderFormation
"""


def verify(text, mode):
    expected = LEAN.read_text()
    require(projection(text, mode) == expected, "stale caller lowering")
    # Mutate before the digest check. Each case must fail semantically.
    size, base = ("_388", "_389") if mode == "checked" else ("_377", "_378")
    for old, new in [
            (f'total_size: move {size}', f'total_size: move {base}'),
            ('&(*_1._17)', '&(*_1._18)'),
            ('("true", 7), ("false", 9)', '("true", 9), ("false", 7)'),
            ('("true", 52), ("false", 53)', '("true", 53), ("false", 52)'),
            ('"const 1u64 ', '"const 0u64 '),
            ('const 8u64)', 'const 4u64)'),
            ('file_data_end: move _13', 'file_data_end: move _14'),
            ('"move _98"', '"move _99"'),
            ('symtab_size: move _66', 'symtab_size: move _68'),
            ('shnum: move _71', 'shnum: move _69'),
            ('::file_size<', '::count_bytes<')]:
        require(old in text, old)
        try:
            accepted = projection(text.replace(old, new, 1), mode) == expected
        except (ValueError, KeyError):
            accepted = False
        require(not accepted, f"surviving mutation {old}")
        print(mode, "rejected", old)
    require(hashlib.sha256(text.encode()).hexdigest() == DIGEST[mode], "control drift")


def accessors(out):
    def normal(crate):
        text = (out / "side" / f"Control_bald_{crate}.lean").read_text()
        return [s.strip() for s in text.splitlines() if s.startswith("  some ⟨")]
    require(normal("output_section_headers") == ['some ⟨[.assign "_0" "copy (*_1).shoff"], .ret⟩]'],
            "shoff accessor")
    glob = normal("layout_types")
    expect(glob[0], '"_5" "&(*_1).global_syms"', '::deref', '(move _4)', '.jump 1')
    expect(glob[1], '"_2" "&(*_3)', '"_7" "&(*_1).global_syms"', '::local_count', '(move _7)', '.jump 2')
    expect(glob[2], '"_0" "(move _2, move _6)"', '.ret')
    outer = normal("output")
    expect(outer[0], '"_5" "move _2"', 'Option::None', '::write_retaining', '(move _4, move _5, move _6, move _7)')
    expect(outer[3], '"_7" "move _2"', '::write_inner', '(move _6, move _7, move _8, move _9)')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("aeneas", type=Path)
    parser.add_argument("out", type=Path)
    options = parser.parse_args()
    for mode in DIGEST:
        out = options.out.resolve() / mode
        out.mkdir(parents=True)
        subprocess.run(["bash", "-c", FRONT, "formation", options.aeneas.resolve(), out,
                        str(mode == "checked").lower()], cwd=ROOT, check=True)
        accessors(out)
        text = (out / "Control_bald_output.lean").read_text()
        verify(text, mode)
        print(mode, "verified", DIGEST[mode])


if __name__ == "__main__":
    main()
