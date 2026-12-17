#!/usr/bin/env python3
"""Lower the ordinary static paths of x86-64 replacement apply from rustc 1.100 MIR."""
import argparse
import json
from pathlib import Path
import re
import subprocess
import tempfile


HERE = Path(__file__).resolve().parent
DEST = HERE / "LinkRepairMir.lean"


def require(ok, detail):
    if not ok:
        raise ValueError(detail)


def normalize(text):
    text = re.sub(r"\{closure@[^}]+\}", "Closure", text)
    text = re.sub(r"\b(?:copy |move )", "", text)
    text = re.sub(r" -> \[return: bb(\d+), unwind(?: continue|: bb\d+)\]", r" =>\1", text)
    text = text.replace("goto -> bb", "goto ").replace(": bb", ": ")
    for s in ("std::option::", "std::result::", "std::string::", "std::ops::", "core::num::", "core::slice::"):
        text = text.replace(s, "")
    return text


def graph(mir, name, signature):
    matches = re.findall(r"^fn " + re.escape(name) + r"(\([^\n]*\) -> [^\n]+) \{\n(.*?)^\}", mir,
                         re.MULTILINE | re.DOTALL)
    require(len(matches) == 1, name)
    args, body = matches[0]
    require(normalize(args) == signature, (name, args))
    code = body[body.index("    bb0: {"):]
    blocks = {}
    while code.strip():
        match = re.match(r"\s*bb(\d+)( \(cleanup\))?: \{\n(.*?)^    \}\n", code, re.DOTALL | re.MULTILINE)
        require(match, code[:200])
        num, cleanup, lines = match.groups()
        code = code[match.end():]
        if cleanup:
            continue
        n = int(num)
        require(n not in blocks, (name, n))
        require(all(line.endswith(";") for line in lines.strip().splitlines()), lines)
        blocks[n] = normalize(" ".join(line.strip() for line in lines.strip().splitlines()))[:-1]
    return blocks


# Every reachable statement and normal successor for non-PIE, defined,
# non-imported symbols. Static switches fix weak_undefined, import and pie.
# @names bind variable operands. Other changes reject before rendering.
SHAPE = """apply (_1: &mut [u8], _2: u64, _3: bool, _4: (u32, u64, i64), _5: &Target, _6: &Context) -> Result<Option<Dynamic>, String>
0: _7 = (_4.0: u32); _8 = (_4.1: u64); _9 = (_4.2: i64); _12 = <usize as TryFrom<u64>>::try_from(_8) =>1
1: _11 = Result::<usize, TryFromIntError>::map_err::<&str, Closure>(_12, const ZeroSized: Closure) =>2
2: _10 = <Result<usize, &str> as Try>::branch(_11) =>3
3: _13 = discriminant(_10); switchInt(_13) -> [0: 5, 1: 6, otherwise: 4]
4: unreachable
5: _15 = ((_10 as Continue).0: usize); _17 = <impl u64>::@place(_2, @off) =>7
6: _14 = ((_10 as Break).0: Result<!, &str>); _0 = <Result<Option<Dynamic>, String> as FromResidual<Result<!, &str>>>::from_residual(_14) =>332
7: _16 = _17 as i64 (IntToInt); _19 = ((*_5).0: u64); _18 = _19 as i64 (IntToInt); _21 = <impl i64>::@sum(_18, _9) =>8
8: _20 = <impl i64>::@difference(_21, _16) =>9
9: switchInt(_7) -> [@dispatch]
23: _50 = &((*_5).4: Option<u32>); _49 = Option::<u32>::is_some(_50) =>49
24: _40 = &((*_5).4: Option<u32>); _39 = Option::<u32>::is_some(_40) =>41
25: _24 = ((*_5).5: bool); switchInt(_24) -> [0: 32, otherwise: 28]
26: _23 = ((*_6).0: bool); _0 = absolute64(_1, _15, _9, _5, _23) =>332
32: _32 = pc32(@pc32) =>33
33: _31 = <Result<u32, String> as Try>::branch(_32) =>34
34: _33 = discriminant(_31); switchInt(_33) -> [0: 35, 1: 36, otherwise: 4]
35: _35 = ((_31 as Continue).0: u32); _30 = write32(_1, _15, _35) =>37
36: _34 = ((_31 as Break).0: Result<!, String>); _0 = <Result<Option<Dynamic>, String> as FromResidual<Result<!, String>>>::from_residual(_34) =>332
37: _29 = <Result<(), String> as Try>::branch(_30) =>38
38: _36 = discriminant(_29); switchInt(_36) -> [0: 39, 1: 40, otherwise: 4]
39: _38 = Option::<Dynamic>::None; _0 = Result::<Option<Dynamic>, String>::Ok(_38); goto 332
40: _37 = ((_29 as Break).0: Result<!, String>); _0 = <Result<Option<Dynamic>, String> as FromResidual<Result<!, String>>>::from_residual(_37) =>332
41: switchInt(_39) -> [0: 44, otherwise: 42]
44: _45 = @pc64 as u64 (IntToInt); _44 = write64(_1, _15, _45) =>45
45: _43 = <Result<(), String> as Try>::branch(_44) =>46
46: _46 = discriminant(_43); switchInt(_46) -> [0: 47, 1: 48, otherwise: 4]
47: _48 = Option::<Dynamic>::None; _0 = Result::<Option<Dynamic>, String>::Ok(_48); goto 332
48: _47 = ((_43 as Break).0: Result<!, String>); _0 = <Result<Option<Dynamic>, String> as FromResidual<Result<!, String>>>::from_residual(_47) =>332
49: switchInt(_49) -> [0: 52, otherwise: 50]
52: _53 = ((*_6).0: bool); switchInt(_53) -> [0: 56, otherwise: 53]
56: _57 = <impl i64>::@narrow(_18, _9) =>57
57: _59 = @test(_7, const bald_elf_types::R_X86_64_32); switchInt(_59) -> [0: 60, otherwise: 58]
58: _61 = <u32 as TryFrom<i64>>::try_from(_57) =>59
59: _60 = &_61; _58 = Result::<u32, TryFromIntError>::@unsigned(_60) =>62
60: _63 = <i32 as TryFrom<i64>>::try_from(_57) =>61
61: _62 = &_63; _58 = Result::<i32, TryFromIntError>::@signed(_62) =>62
62: _64 = _58; switchInt(_64) -> [0: 63, otherwise: 65]
63: _66 = const "a 32-bit absolute relocation is out of range"; _65 = <&str as Into<String>>::into(_66) =>64
64: _0 = Result::<Option<Dynamic>, String>::Err(_65); goto 332
65: _69 = _57 as u32 (IntToInt); _68 = write32(_1, _15, _69) =>66
66: _67 = <Result<(), String> as Try>::branch(_68) =>67
67: _70 = discriminant(_67); switchInt(_70) -> [0: 68, 1: 69, otherwise: 4]
68: _72 = Option::<Dynamic>::None; _0 = Result::<Option<Dynamic>, String>::Ok(_72); goto 332
69: _71 = ((_67 as Break).0: Result<!, String>); _0 = <Result<Option<Dynamic>, String> as FromResidual<Result<!, String>>>::from_residual(_71) =>332
332: return
absolute64 (_1: &mut [u8], _2: usize, _3: i64, _4: &Target, _5: bool) -> Result<Option<Dynamic>, String>
0: _6 = ((*_4).5: bool); switchInt(_6) -> [0: 7, otherwise: 1]
4: unreachable
7: _13 = discriminant(((*_4).4: Option<u32>)); switchInt(_13) -> [1: 9, 0: 8, otherwise: 4]
8: _26 = ((*_4).0: u64); _25 = _26 as i64 (IntToInt); _24 = <impl i64>::@wide(_25, _3) =>17
17: _29 = _24 as u64 (IntToInt); _28 = write64(_1, _2, _29) =>18
18: _27 = <Result<(), String> as Try>::branch(_28) =>19
19: _30 = discriminant(_27); switchInt(_30) -> [0: 20, 1: 21, otherwise: 4]
20: switchInt(_5) -> [0: 23, otherwise: 22]
21: _31 = ((_27 as Break).0: Result<!, String>); _0 = <Result<Option<Dynamic>, String> as FromResidual<Result<!, String>>>::from_residual(_31) =>26
23: _33 = const false; goto 24
24: _35 = Dynamic::Relative(_24); _32 = core::bool::<impl bool>::then_some::<Dynamic>(_33, _35) =>25
25: _0 = Result::<Option<Dynamic>, String>::Ok(_32); goto 26
26: return
pc32 (_1: i64) -> Result<u32, String>
0: _2 = signed_word32(_1) =>1
1: _0 = Option::<u32>::ok_or_else::<String, Closure>(_2, const ZeroSized: Closure) =>2
2: return
pc32::{closure#0} (_1: Closure) -> String
0: _2 = const "a PC-relative relocation is out of range"; _0 = <&str as Into<String>>::into(_2) =>1
1: return
write32 (_1: &mut [u8], _2: usize, _3: u32) -> Result<(), String>
0: _4 = <impl u32>::@bytes(_3) =>1
1: _9 = RangeFrom::<usize> { start: _2 }; _8 = <impl [u8]>::get_mut::<RangeFrom<usize>>(_1, _9) =>2
2: _7 = Option::<&mut [u8]>::and_then::<&mut [u8; 4], for<'a> fn(&'a mut [u8]) -> Option<&'a mut [u8; 4]> {<impl [u8]>::first_chunk_mut::<4>}>(_8, <impl [u8]>::first_chunk_mut::<4>) =>3
3: _6 = Option::<&mut [u8; 4]>::ok_or::<&str>(_7, const "a relocation is outside its section") =>4
4: _5 = <Result<&mut [u8; 4], &str> as Try>::branch(_6) =>5
5: _10 = discriminant(_5); switchInt(_10) -> [0: 7, 1: 8, otherwise: 6]
6: unreachable
7: _12 = ((_5 as Continue).0: &mut [u8; 4]); (*_12) = _4; _0 = Result::<(), String>::Ok(const ()); goto 9
8: _11 = ((_5 as Break).0: Result<!, &str>); _0 = <Result<(), String> as FromResidual<Result<!, &str>>>::from_residual(_11) =>9
9: return
signed_word32 (_1: i64) -> Option<u32>
0: _3 = <i32 as TryFrom<i64>>::try_from(_1) =>1
1: _2 = Result::<i32, TryFromIntError>::ok(_3) =>2
2: _0 = Option::<i32>::map::<u32, Closure>(_2, const ZeroSized: Closure) =>3
3: return
signed_word32::{closure#0} (_1: Closure, _2: i32) -> u32
0: _0 = _2 as u32 (IntToInt); return
"""


def instructions(reloc, arith):
    # Location erasure must not conflate callbacks.
    for text, fn in [(reloc, "pc32"), (arith, "signed_word32")]:
        closures = re.findall(r"^fn " + fn + r"::\{closure#(\d+)\}", text, re.MULTILINE)
        require(closures == ["0"], (fn, closures))
    data = {}
    for chunk in re.split(r"\n(?=[a-z])", SHAPE.strip()):
        header, *lines = chunk.splitlines()
        name, signature = header.split(" ", 1)
        for wide in ([False, True] if name == "write32" else [False]):
            if wide:
                name = "write64"
                signature = signature.replace("u32", "u64")
            body = graph(arith if name.startswith("signed_word32") else reloc, name, signature)
            for line in lines:
                if wide:
                    line = line.replace("u32", "u64").replace("[u8; 4]", "[u8; 8]").replace("::<4>", "::<8>")
                label, shape = line.split(": ", 1)
                require(int(label) in body, (name, label, "missing block"))
                actual = body[int(label)]
                if name.startswith("write"):
                    shape = shape.replace("@bytes", "@bytes" + name[-2:])
                pattern = re.sub(r"@(\w+)", lambda m: f"(?P<{m[1]}>[0-9a-zA-Z_,: ]+)", re.escape(shape))
                found = re.fullmatch(pattern, actual)
                require(found, (name, label, shape, actual))
                data.update(found.groupdict())
    return data


KINDS = {"abs64": ("64", 1), "pc32": ("PC32", 2), "plt32": ("PLT32", 4),
         "abs32": ("32", 10), "signed32": ("32S", 11), "pc64": ("PC64", 24)}


def lower(reloc, arith, types):
    # The kind switch is numeric, but the comparison at bb57 refers to
    # the external constant by name. Check its MIR alongside the ABI.
    for name, code in KINDS.values():
        decl = re.findall(rf"^const R_X86_64_{name}: u32 = (.*);$", types, re.MULTILINE)
        require(decl == [f"const {code}_u32"], (name, decl))
    d = instructions(reloc, arith)
    arms = {}
    for pair in d["dispatch"].split(", "):
        key, dest = pair.split(": ")
        require(key not in arms and dest.isdecimal(), pair)
        arms[key] = int(dest)
    require("otherwise" in arms, arms)

    op = {"wrapping_add": "+", "wrapping_sub": "-"}
    order = {"to_le_bytes": "false", "to_be_bytes": "true"}
    # Residues represent i64 and u64 equally until TryFrom interprets a
    # value as signed. Casting to u32 keeps the low 32 bits in emit.
    offset = {"_8": "offset", "_2": "base"}[d["off"]]
    operands = {"_20": "sap", "_18": "target", "_16": "place", "_9": "addend"}
    narrow = {"is_ok": "", "is_err": "!"}
    body = []
    for kind, (_, code) in KINDS.items():
        arm = arms[str(code)]
        if arm == 26:
            expr, condition, size = "absolute", "true", 8
        elif arm == 25:
            expr = operands[d["pc32"]]
            condition, size = f"(fitsSigned {expr})", 4
        elif arm == 24:
            expr, condition, size = operands[d["pc64"]], "true", 8
        elif arm == 23:
            unsigned = (code == 10) == {"Eq": True, "Ne": False}[d["test"]]
            check = "unsigned" if unsigned else "signed"
            condition = f"({narrow[d[check]]}fits{check.title()} word)"
            expr, size = "word", 4
        else:
            raise ValueError(f"unsupported dispatch {kind} to bb{arm}")
        endian = order[d[f"bytes{size * 8}"]]
        body.append(f"  | .{kind} => emit {size} {endian} {condition} {expr}")
    branches = "\n".join(body)
    return f"""import LinkLayout

-- Generated by verification/link_repair_mir.py from Rust 1.100 dev MIR.
namespace LinkRepair.Mir
open LinkLayout Relr.Store

def fitsUnsigned (x : Int) := decide (0 ≤ signed64 x ∧ signed64 x < 4294967296)

def fitsSigned (x : Int) := decide (-2147483648 ≤ signed64 x ∧ signed64 x < 2147483648)

/-- The section starts at file offset loc, virtual address base.
An error yields no store. The static paths request no dynamic relocation. -/
def run (kind : Kind) (loc len base offset symbol : Nat) (addend : Int) : Option Write :=
  let place := ((base : Int) {op[d["place"]]} {offset}) % modulus
  let target := (symbol : Int)
  let sap := ((target {op[d["sum"]]} addend) % modulus {op[d["difference"]]} place) % modulus
  let word := (target {op[d["narrow"]]} addend) % modulus
  let absolute := (target {op[d["wide"]]} addend) % modulus
  let emit := fun (width : Nat) (be fits : Bool) (x : Int) =>
    if fits && decide (offset + width ≤ len) then
      some (Relr.FileHistory.word width be (loc + offset) (x % (256 ^ width : Int)).toNat)
    else none
  match kind with
{branches}
  | .literal => none

end LinkRepair.Mir
"""


def check_fields():
    # Field projections in MIR are numeric. Reject a changed layout even
    # if two adjacent members happen to share the same type.
    source = (HERE.parent / "crates/bald-elf-replace-reloc/src/lib.rs").read_text()
    require("fn pc32(value: i64) -> Result<u32, String> {\n    bald_arithmetic::signed_word32(value)." in source,
            "unexpected pc32 helper")
    for name, prefix in [("Target", ["address", "size", "absolute", "got", "import", "weak_undefined"]),
                         ("Context", ["pie"])]:
        fields = re.findall(rf"^pub struct {name} \{{\n(.*?)^\}}", source, re.MULTILINE | re.DOTALL)
        require(len(fields) == 1, name)
        items = [line.strip() for line in fields[0].splitlines() if not line.strip().startswith("///")]
        names = [re.fullmatch(r"pub (\w+): .*?,", line)[1] for line in items]
        require(names[:len(prefix)] == prefix, (name, names))


def compiler(directory):
    names = {"bald_arithmetic", "bald_elf_types", "bald_x86_got_relax", "rustc_hash"}
    deps, libs, result = set(), {}, []
    for crate in ("bald-elf-replace-reloc", "bald-arithmetic", "bald-elf-types"):
        path = directory / f"{crate}.mir"
        cargo = subprocess.run(["cargo", "rustc", "--locked", "--lib", "-p", crate,
                                "--message-format=json-render-diagnostics", "--", f"--emit=mir={path}"],
                               cwd=HERE.parent, check=True, stdout=subprocess.PIPE, text=True)
        result.append(path.read_text())
        if crate != "bald-elf-replace-reloc":
            continue
        for row in cargo.stdout.splitlines():
            event = json.loads(row)
            if event["reason"] != "compiler-artifact":
                continue
            name = event["target"]["name"]
            for filename in event["filenames"]:
                deps.add(Path(filename).parent)
                if name in names and filename.endswith(".rlib"):
                    require(name not in libs, f"ambiguous dependency {name}")
                    libs[name] = filename
    require(libs.keys() == names, "missing relocation dependencies")
    flags = ["rustc", "--edition=2024", *(f"-Ldependency={d}" for d in sorted(deps))]
    for name, filename in libs.items():
        flags.extend(["--extern", f"{name}={filename}"])
    return result, flags


MUTATIONS = [
    ("base.wrapping_add(offset) as i64", "base.wrapping_sub(offset) as i64"),
    ("s.wrapping_add(addend).wrapping_sub(place)", "s.wrapping_sub(addend).wrapping_sub(place)"),
    ("s.wrapping_add(addend).wrapping_sub(place)", "s.wrapping_add(addend).wrapping_add(place)"),
    ("let value = s.wrapping_add(addend);", "let value = s.wrapping_sub(addend);"),
    ("let value = (target.address as i64).wrapping_add", "let value = (target.address as i64).wrapping_sub"),
    ("if kind == R_X86_64_32 {", "if kind != R_X86_64_32 {"),
    ("u32::try_from(value).is_ok()", "u32::try_from(value).is_err()"),
    ("i32::try_from(value).is_ok()", "i32::try_from(value).is_err()"),
    ("value.to_le_bytes();\n    Ok(())", "value.to_be_bytes();\n    Ok(())"),
]

PROBE = """
const _: () = assert!(usize::BITS == 64);

fn main() {
    let ctx = Context { pie: false, shared: false, relax: false, lld: false, thread_pointer: None };
    for kind in [1, 2, 4, 10, 11, 24] {
        for len in [6, 7, 10, 11, 12] {
            for (base, offset, address, addend) in [
                (0, 3, 0x123456, -4), (u64::MAX, 3, 0, -1),
                (0, 0, 1 << 31, 0), (0, 0, 1 << 31, -1), (1 << 31, 0, 0, -1),
                (1 << 31, 0, 0, 0), (0, 3, 1 << 32, 0), (0, 3, 1 << 32, -1),
                (1, 3, 0x8877665544332211, i64::MAX), (0, 3, u64::MAX, i64::MIN),
                (0, u64::MAX, 0, 0),
            ] {
                let mut section = [0xa5; 12];
                let target = Target { address, ..Default::default() };
                let result = apply(&mut section[..len], base, true, (kind, offset, addend), &target, &ctx);
                assert!(!matches!(result, Ok(Some(_))));
                println!("{} {:?}", result.is_ok(), section);
            }
        }
    }
}
"""

LEAN = """
def probe : IO Unit := do
  for k in [Kind.abs64, .pc32, .plt32, .abs32, .signed32, .pc64] do
    for len in [6,7,10,11,12] do
      let inputs : List (Nat × Nat × Nat × Int) :=
        [(0,3,0x123456,-4), (2^64-1,3,0,-1),
         (0,0,2^31,0), (0,0,2^31,-1), (2^31,0,0,-1), (2^31,0,0,0),
         (0,3,2^32,0), (0,3,2^32,-1), (1,3,0x8877665544332211,2^63-1),
         (0,3,2^64-1,-(2^63)), (0,2^64-1,0,0)]
      for (base,offset,target,addend) in inputs do
        let result := run k 0 len base offset target addend
        let initial : File := fun _ => 0xa5
        let actual := read (queue initial result.toList) 0 12
        IO.println s!"{result.isSome} {actual}"
"""


def controls(directory, inputs, flags, original):
    unsupported = [
        (0, "(*_12) = move _4;", "(*_12) = const [0_u8; 4];"),
        (0, "copy _15, copy _35", "copy _8, copy _35"),
        (0, "0: bb35, 1: bb36", "1: bb35, 0: bb36"),
        (0, "copy ((*_5).5: bool)", "copy ((*_5).6: bool)"),
        (0, "0: bb23, otherwise: bb22", "0: bb22, otherwise: bb23"),
        (0, "24: bb24", "24: bb22"),
        (0, 'const "a PC-relative relocation is out of range"', 'const "unexpected callback"'),
        (1, "<i32 as TryFrom<i64>>::try_from(copy _1)", "<u32 as TryFrom<i64>>::try_from(copy _1)"),
        (2, "R_X86_64_32: u32 = const 10_u32", "R_X86_64_32: u32 = const 11_u32"),
    ]
    for source, before, after in unsupported:
        damaged = list(inputs)
        require(before in damaged[source], before)
        damaged[source] = damaged[source].replace(before, after)
        try:
            lower(*damaged)
        except ValueError:
            continue
        raise ValueError(f"unexpected MIR change accepted: {after}")

    source = (HERE.parent / "crates/bald-elf-replace-reloc/src/lib.rs").read_text()
    programs = [source]
    for before, after in MUTATIONS:
        require(before in source, before)
        programs.append(source.replace(before, after))
    tmp = directory / "writer.rs"
    exe = directory / "writer"
    mir = directory / "writer.mir"
    lean, expected, calls = ["import LinkLayout"], [], ["def main : IO Unit := do"]
    for index, program in enumerate(programs):
        tmp.write_text(program + PROBE)
        subprocess.run([*flags, "--out-dir", directory,
                        f"--emit=mir={mir},link={exe}", tmp], check=True)
        output = subprocess.check_output([exe], text=True).splitlines()
        model = lower(mir.read_text(), *inputs[1:])
        require((model == original) == (index == 0), f"unexpected MIR at case {index}")
        require(len(output) == 330 and output != expected[:330], f"ineffective mutation {index}")
        expected.extend(output)
        piece = model.removeprefix("import LinkLayout").replace("end LinkRepair.Mir", LEAN + "\nend LinkRepair.Mir")
        lean.append(piece.replace("LinkRepair.Mir", f"Variant{index}"))
        calls.append(f"  Variant{index}.probe")
    driver = directory / "Controls.lean"
    driver.write_text("\n".join(lean + calls) + "\n")
    actual = subprocess.check_output(["lean", "-DwarningAsError=true", "--run", driver], text=True).splitlines()
    require(actual == expected, "Rust field writer and MIR translation disagree")
    print(f"Checked {len(actual)} Rust field attempts across the original and {len(MUTATIONS)} changed programs")
    print(f"Rejected {len(unsupported)} unsupported MIR changes")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--check", action="store_true")
    mode.add_argument("--write", action="store_true")
    parser.add_argument("--mutations", action="store_true")
    args = parser.parse_args()
    check_fields()
    with tempfile.TemporaryDirectory(prefix="field-mir-") as scratch:
        directory = Path(scratch)
        inputs, flags = compiler(directory)
        model = lower(*inputs)
        if args.write:
            DEST.write_text(model)
        else:
            require(model == DEST.read_text(), "changed relocation MIR, regenerate with --write and re-prove")
        if args.mutations:
            controls(directory, inputs, flags, model)


if __name__ == "__main__":
    main()
