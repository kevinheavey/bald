"""Extract just the GNU Continue path of parse_with_diagnostics_inner.

Run with --keep DIR. Use the retained per-mode output and corresponding
clean ELF args catalog on LEAN_PATH for DriverAfterOptions*.lean.
"""
import argparse
import hashlib
import os
import re
import subprocess
from pathlib import Path

from driver_pe_projection import place
from proof_mir import ROOT, check, emit_mir

PACKAGES = "args args-native args-state native-argv args-brackets args-gnu-defaults args-spelling".split()
ENTRY = "parse_with_diagnostics_inner"
MODULE = "DriverAfterOptionsMir"
PE_CACHE = place(124, "msvc_cache_disabled")
PE_POLICY = place(124, "no_default_libraries")
PE_LLD = place(124, "lld_link")
PE_MACHINE = place(124, "machine")
PINS = ("c4d08a47aa3edc45dc48daea41a1647a5a6e69a9e6a2748059acf56912e4d05d",
        "75ab50c2c5b183081cc2898962774bc4e84aae4ee2c806f5a90a4b6e909999e5")


def layout():
    # Field numbers in rustc MIR are declaration indices, not byte offsets.
    fields = {}
    for package in "args-state args-pe args-elf args-macho layout-control args-brackets native-argv args-gnu-defaults".split():
        src = (ROOT / f"crates/bald-{package}/src/lib.rs").read_text()
        for name, body in re.findall(r"^pub struct (\w+)[^\n]*?\{\n(.*?)^}", src, re.M | re.S):
            fields[name] = re.findall(r"^    (?:pub(?:\(\w+\))? )?(\w+): ", body, re.M)
    expected = {
        "ParseState": {1: "input", 2: "common", 3: "elf_layout", 7: "macho", 9: "pe", 14: "optimization"},
        "InputState": {0: "native_argv", 8: "groups", 10: "default_dirlist"},
        "CommonState": {8: "print_version", 9: "deferred_print", 16: "information"},
        "ElfLayoutState": {0: "args", 5: "named_address_error", 6: "short_address_errors"},
        "OptimizationState": {0: "args", 3: "emulation_error"},
        "LayoutArgs": {36: "control"}, "OptimizationArgs": {22: "emulation"},
        "MachoArgs": {77: "ld64_syntax"}, "LayoutControl": {18: "dot_addresses"},
        "LldBrackets": {3: "lib_error"}, "InputGroups": {0: "grouping", 2: "lld"},
        "Parse": {1: "tokens", 2: "consumed"}, "Information": {2: "no_standard_libraries"},
    }
    for crate, enum, first in [("args-state", "ShortVersion", "Silent,"),
                               ("args-brackets", "Grouping", "Gnu { depth: u32 },")]:
        src = (ROOT / f"crates/bald-{crate}/src/lib.rs").read_text()
        check(src.split(f"enum {enum} {{", 1)[1].lstrip().startswith(first), enum)
    for name, indexes in expected.items():
        for index, field in indexes.items():
            check(fields[name][index] == field, (name, index, field))


def function(src, name):
    body, = re.findall(r"^fn " + name + r"\(.*?^\}", src, re.M | re.S)
    return body


def blocks(body):
    return {int(i): " ".join(code.split()) for i, code in
            re.findall(r"^    bb(\d+): \{\n(.*?)^    \}", body, re.M | re.S)}


def closure(name, i):
    return name + "::{closure#" + str(i) + "}"


def digest(parts):
    return hashlib.sha256("\n".join(parts).encode()).hexdigest()


def extract(files):
    args = files["args"]
    main = function(args, ENTRY)
    bb = blocks(main)
    link = blocks(function(args, "parse_link"))[6]
    check(">::Some(move _25)" in link and "move _19, move _24, copy _7)" in link and
          "_12 = &_7; _11 = Option::" in bb[0] and ">::is_some(move _12)" in bb[0], "link_info")
    for name, local in [("linking", 11), ("bfd", 31), ("selected", 34), ("gnu_emulation", 39),
                        ("pe_gnu", 42), ("syntax", 45), ("lld", 61), ("parsed", 93), ("state", 124)]:
        check(f"debug {name} => _{local};" in main, name)
    # Only the bindings of the caller flags and the normal blocks from
    # parse_options to finish_options. Include off-path edges for drift.
    selected = [0, *range(7, 16), 21, 35, *range(59, 195), *range(773, 780)]
    control = [link, *(f"{i} {bb[i]}" for i in selected)]
    # Hash field identities instead of declaration indices. Require every
    # typed place before substitution, preserving the local, type and all
    # uses (including both machine operands) in the pinned control flow.
    for operand, name, count in [(PE_LLD, "lld_link", 1), (PE_MACHINE, "machine", 2),
                                 (PE_POLICY, "no_default_libraries", 2)]:
        check(sum(row.count(operand) for row in control) == count, name)
        named = re.sub(r"(?<=PeArgs\))\.\d+:", "." + name + ":", operand)
        control = [row.replace(operand, named) for row in control]
    aux = [function(args, closure(ENTRY, i)) for i in (0, 4, 5, 6)]
    aux.append(function(args, closure(closure(ENTRY, 6), 0)))
    impl = r"<impl at [^\n]+>::"
    native = function(files["native-argv"], impl + "finish")
    version = function(files["args-state"], impl + "select")
    short = function(files["args-state"], impl + "check_short_section_starts")
    groups = re.findall(r"^fn <impl at [^\n]+>::lib_error\(.*?^\}", files["args-brackets"], re.M | re.S)
    check(len(groups) == 2, "lib_error")
    groups.append(function(files["args-brackets"], impl + "gnu_unclosed"))
    aux += [native, short, version, *groups, function(files["args-native"], "short_version"),
            function(files["args-native"], "settle"), function(files["args-gnu-defaults"], "program_emulation")]
    target = [function(files["args-spelling"], n) for n in ["target", *(closure("target", i) for i in range(4))]]
    return bb, native, short, version, target, (digest(control), digest(aux + target))


def edge(block, value=None):
    if value is None:
        dest, = re.findall(r"(?:return: |goto -> )bb(\d+)", block)
    else:
        arms = dict(re.findall(r"(\d+|otherwise): bb(\d+)", block))
        dest = arms.get(str(value), arms["otherwise"])
    return int(dest)


def lower(files):
    """Specialize to Ok(Continue). Follow only normal successors.

    Emit path restrictions at switches. Outside means this slice does
    not cover the successor, never that the program refused. Under
    the restrictions every take is of None, map is over None, and
    PeArgs |= false preserves even the opaque PE payload.
    """
    bb, native, short, version, target, hashes = extract(files)
    # The PE state is opaque in Lean. Check the skip and the identity
    # update, including the field used on both sides of the assignment.
    check(f"_199 = copy {PE_LLD}; switchInt(move _199)" in bb[135], "lld_link")
    source = "(((_124.2: bald_args_state::CommonState<'_>).16: bald_args_gnu_defaults::Information).2: bool)"
    check(f"_276 = copy {source}; {PE_POLICY} = BitOr(copy {PE_POLICY}, move _276);" in bb[188],
          "library policy")
    check(hashes == PINS, f"AfterOptions MIR drift: {hashes}")
    check("parse_options(" in bb[64] and "as Continue).0" in bb[80], "Continue")
    check("::Ok(" in blocks(native)[edge(blocks(native)[1], 0)] and
          "Ne(move _3, move _5)" in blocks(native)[1], "finish length")
    # No request. select returns Silent, settle goes straight to
    # Continue without calling version or keep, even for Some(pending).
    settle = blocks(function(files["args-native"], "settle"))
    quiet = settle[edge(settle[0], 0)]
    check("ShortVersion::Silent" in blocks(version)[edge(blocks(version)[0], 0)] and
          quiet.startswith("_0 = ControlFlow::<String>::Continue(const ());") and
          "_166 = const false;" in bb[113] and "_170 = const false;" in bb[118] and
          "short_version::" in bb[125], "silent")
    check("::take(" in bb[108] and "::or_else::" in bb[109] and
          "check_short_section_starts" in function(files["args"], closure(ENTRY, 4)) and
          "::Ok(" in blocks(short)[edge(blocks(short)[8], 0)], "no address error")
    check("_253 = bald_args_brackets::InputGroups::lib_error" in bb[176] and
          "gnu_unclosed" in bb[182] and "start: const 0_u32, end: move _268" in bb[183],
          "GNU groups")
    check("LdEmulation" in function(files["args"], closure(ENTRY, 0)) and
          "CollectGcc" in function(files["args"], closure(closure(ENTRY, 6), 0)) and
          "program_emulation(copy _4)" in bb[140] and "or(copy _39, move _209)" in bb[143],
          "emulation sources")
    suffixes = [re.search(r'strip_suffix::<&str>\(copy _\d+, const ("[^"]+")', f)[1] for f in target[:4]]
    indexes = re.findall(r"= const (\d+)_usize;", short)
    check(indexes == ["0", "1", "2"], "address slots")
    lines = [
        "import Args", "",
        "/-! Generated by driver_after_options.py from the normal Continue edge.",
        "An outside result names the first unsupported successor or operation.",
        "The environment bits denote presence, including empty strings.",
        "The program projections are the basename and whether the parent",
        "has a filename. The latter being false rules out a bin directory. -/",
        "open Aeneas Aeneas.Std bald_args",
        "namespace LinkReference.Equivalence.DriverAfterOptions", "",
        "inductive Exit (σ : Type) [Foreign σ] where",
        "  | call (state : bald_args_state.ParseState (σ := σ)) (peGnu linking : Bool)",
        "  | emulationError", "  | addressError", "  | outside (block : Nat)", "",
        "def afterOptions {σ : Type} [Foreign σ] (s : bald_args_state.ParseState (σ := σ))",
        "    (unknown : Nat) (elfSyntax peGnu lld bfd : Bool) (programName : String)",
        "    (parentNamed ldEmulation collectGcc : Bool) : Exit σ :=",
    ]

    def guard(test, fail):
        lines.append(f"  if {test} then {fail} else")

    # The second column is the discriminant on the retained edge.
    guards = {
        66: ("unknown != 0", 1), 67: (None, 0), 77: (None, 0),
        80: ("s.macho.ld64_syntax", 0),
        88: ("s.input.native_argv.tokens.val.length != s.input.native_argv.consumed.val", 0),
        89: ("s.optimization.emulation_error.isSome", 0),
        95: ("s.common.deferred_print.isSome", 0), 99: (None, 0),
        110: ("s.common.print_version", 0), 112: (None, 0), 116: (None, 0),
        120: ("addressError", 0), 126: (None, 0),
        133: ("peGnu", 0), 134: (None, 0), 135: (None, 0),
        137: ("s.optimization.args.emulation.isSome", 1), 139: (None, 1),
        144: ("bfd && (ldEmulation || collectGcc)", 0),
        155: ("lld", 0), 158: (None, 0), 170: (None, 0),
        173: (None, 0), 174: (None, 0),
        177: ("s.input.groups.lld.lib_error.isSome", 0),
        186: ("depth != 0", 0), 190: ("s.input.default_dirlist.isSome", 0), 192: (None, 0),
    }
    seen = set()
    i = edge(bb[64])
    while i != 194:
        check(i not in seen, i)
        seen.add(i)
        block = bb[i]
        if i == 80:
            check(".18: bool) = copy _45;" in block, "dot_addresses")
            lines.append("  let s := {s with elf_layout.args.control.dot_addresses := elfSyntax}")
        elif i == 109:
            lines.append("  let short := s.elf_layout.short_address_errors.val")
            lines.append("  let addressError := s.elf_layout.named_address_error.isSome ||")
            lines.append("    " + " || ".join(f"short[{k}]?.join.isSome" for k in indexes))
        elif i == 135:
            # Also cover the other PE lld_link bit. It skips straight to
            # bb155. Impose the same sufficient conditions on both paths.
            check(edge(block, 1) == 155 and edge(bb[154]) == 155, "PE join")
        elif i == 140:
            tails = " || ".join(f"programName.endsWith {suffix}" for suffix in suffixes)
            guard("parentNamed ||\n      " + tails, ".outside 140")
        elif i == 182:
            lines.extend(["  let depth := match s.input.groups.grouping with",
                          "    | .Gnu d => d.val", "    | .Lld => 0"])
        elif i == 188:
            guard("s.common.information.no_standard_libraries", ".outside 188")
        if "switchInt" not in block:
            i = edge(block)
            continue
        test, value = guards[i]
        if test:
            other = edge(block, 1 - value)
            failure = f".outside {other}"
            if i in (89, 120):
                # Follow the actual error constructors, not a boolean
                # approximation of what the final driver would report.
                end = 94 if i == 89 else 122
                while other != end:
                    other = edge(bb[other])
                check("::Err(" in bb[end], "early return")
                failure = ".emulationError" if i == 89 else ".addressError"
            guard(test, failure)
        i = edge(block, value)
    check(guards.keys() <= seen, "missing guard")
    check("_282 = &mut _124; _281 = finish_options(copy _282, copy _42, copy _11)" in bb[i], "finish inputs")
    lines.extend(["  .call s peGnu true", "", "end LinkReference.Equivalence.DriverAfterOptions", ""])
    return "\n".join(lines)


def controls(files):
    changes = [
        ("args", "move _19, move _24, copy _7)", "move _19, move _23, copy _7)"),
        ("args", "0: bb80, 1: bb79", "0: bb79, 1: bb80"),
        ("args", ".18: bool) = copy _45;", ".18: bool) = copy _61;"),
        ("native-argv", "Ne(move _3, move _5)", "Eq(move _3, move _5)"),
        ("args", "1: bb91, 0: bb95", "1: bb95, 0: bb91"),
        ("args-state", "_17 = const 2_usize;", "_17 = const 1_usize;"),
        ("args-state", "_0 = ShortVersion::Silent;", "_0 = ShortVersion::Stop;"),
        ("args-native", "_0 = ControlFlow::<String>::Continue(const ());", "_0 = unreachable;"),
        ("args-spelling", 'copy _2, const "-ld.bfd"', 'copy _2, const "ld.bfd"'),
        ("args", "_2 = CollectGcc;", "_2 = LdEmulation;"),
        ("args-brackets", "_0 = LldBrackets::lib_error", "_0 = LldBrackets::error"),
        *(("args", f"_199 = copy {PE_LLD}", f"_199 = copy {wrong}")
          for wrong in (PE_POLICY, PE_CACHE, place(124, "native_msvc"), place(124, "msvc_bc26"))),
        ("args", f"_234 = &{PE_MACHINE}", "_234 = &" + place(124, "large_address_aware")),
        ("args", f"{PE_MACHINE} = move _241", f"{PE_MACHINE} = move _240"),
        ("args", f"{PE_POLICY} = BitOr", place(124, "large_address_aware") + " = BitOr"),
        ("args", f"BitOr(copy {PE_POLICY}", f"BitOr(copy {PE_LLD}"),
        ("args", f"{PE_POLICY} = BitOr", f"{PE_LLD} = BitOr"),
        ("args", f"{PE_POLICY} = BitOr", f"{PE_CACHE} = BitOr"),
        ("args", f"BitOr(copy {PE_POLICY}", f"BitOr(copy {PE_CACHE}"),
        ("args", "BitOr(copy ((_124.9", "BitXor(copy ((_124.9"),
        ("args", "finish_options(copy _282, copy _42, copy _11)", "finish_options(copy _282, copy _11, copy _42)"),
    ]
    for key, old, new in changes:
        check(old in files[key], old)
        try:
            lower({**files, key: files[key].replace(old, new)})
        except ValueError:
            continue
        raise ValueError("missed mutation: " + old)
    print(f"Rejected {len(changes)} MIR mutations")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--keep", type=Path, required=True)
    args = parser.parse_args()
    layout()
    subprocess.run([ROOT / "scripts/check-lean-version.sh"], check=True)
    os.environ.pop("BALD_MIR_DIR", None)
    os.environ.update(CARGO_PROFILE_DEV_DEBUG="0", CARGO_INCREMENTAL="0")
    for mode in ("true", "false"):
        out = args.keep.resolve() / mode
        out.mkdir(exist_ok=True, parents=True)
        os.environ.update(CARGO_PROFILE_DEV_OVERFLOW_CHECKS=mode, CARGO_PROFILE_DEV_DEBUG_ASSERTIONS=mode)
        files = {}
        for package in PACKAGES:
            path = out / f"{package}.mir"
            emit_mir("bald-" + package, path)
            files[package] = path.read_text()
        generated = lower(files)
        path = f"{MODULE}.lean"
        (out / path).write_text(generated)
        check(generated == (ROOT / "verification/aeneas" / path).read_text(), "changed projection")
        print("AfterOptions overflow and debug assertions", mode)
        controls(files)


if __name__ == "__main__":
    main()
