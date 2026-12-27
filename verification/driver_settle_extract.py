"""Run python3 verification/driver_settle_extract.py with pinned Rust and Lean.

Like parse_origin.py, translate a closed slice of development MIR. Check
operands and calls exactly, follow the actual successors and retain word
constants. Rust's Result/Try, Option, moves, drops on normal return and the
standard saturating intrinsic have their ordinary semantics. No unwind claim.
"""
import os
from pathlib import Path
import re
import subprocess
import tempfile

from proof_mir import ROOT, check, emit_mir


def blocks(mir, name):
    signatures = {
        "oversized": "(_1: u64, _2: u64) -> bool",
        "settle": "(_1: File, _2: Option<MmapMut>, _3: bool, _4: u64, _5: (&OutputTransaction, &Path)) "
                  "-> Result<(File, Option<MmapMut>, u64), std::io::Error>",
    }
    check(f"fn {name}{signatures[name]} {{" in mir.splitlines(), f"unexpected signature for {name}")
    bodies = re.findall(r"^fn " + name + r"\([^\n]*\{(.*?)^\}", mir, re.M | re.S)
    check(len(bodies) == 1, f"expected one {name}")
    pairs = re.findall(r"^    bb(\d+): \{\n(.*?)^    \}", bodies[0], re.M | re.S)
    code = {i: " ".join(body.split()) for i, body in pairs}
    check(len(code) == len(pairs), "duplicate MIR block")
    return code


def exact(code, pattern):
    expr = re.escape(pattern).replace("NUM", r"(\d+)")
    match = re.fullmatch(expr, code)
    check(match, f"unrecognized MIR: {code}")
    return match.groups()


def threshold(mir, checked):
    code = blocks(mir, "oversized")
    scale, test = exact(code["0"], "_4 = core::num::<impl u64>::saturating_mul(copy _2, const NUM_u64) "
                        "-> [return: bbNUM, unwind continue];")
    low, high = exact(code[test], "_3 = Ge(copy _1, move _4); "
                      "switchInt(move _3) -> [0: bbNUM, otherwise: bbNUM];")

    def branch(i):
        if code[i].startswith("_0 = const false;"):
            end, = exact(code[i], "_0 = const false; goto -> bbNUM;")
            result = "some false"
        else:
            if checked:
                shift, = exact(code[i], '_6 = SubWithOverflow(copy _1, copy _2); '
                               'assert(!move (_6.1: bool), "attempt to compute `{} - {}`, which would overflow", '
                               'copy _1, copy _2) -> [success: bbNUM, unwind continue];')
                last, = exact(code[shift], '_5 = move (_6.0: u64); _8 = const 20_i32 as u32 (IntToInt); '
                              '_9 = Lt(move _8, const 64_u32); assert(move _9, "attempt to shift left by `{}`, '
                              'which would overflow", const 20_i32) -> [success: bbNUM, unwind continue];')
                start, reg = "", "7"
            else:
                last, start, reg = i, "_5 = Sub(copy _1, copy _2); ", "6"
            base, end = exact(code[last], start + f"_{reg} = Shl(const NUM_u64, const 20_i32); "
                              f"_0 = Ge(move _5, move _{reg}); goto -> bbNUM;")
            diff = "p - i" if checked else "(p + 2^64 - i) % 2^64"
            result = f"some (decide (({base} * 2^20) % 2^64 ≤ {diff}))"
            if checked:
                result = f"if i ≤ p ∧ 20 < (64 : Nat) then {result} else none"
        exact(code[end], "return;")
        return result

    return f"""def oversized (p i : Nat) : Option Bool :=
  if min (i * {scale}) (2^64 - 1) ≤ p then {branch(high)} else {branch(low)}
"""


def settle(mir):
    code = blocks(mir, "settle")
    # Try::branch on File::metadata, with the same io::Error residual.
    branch, = exact(code["0"], "_32 = const false; _31 = const false; _32 = const true; _31 = const true; "
                    "_6 = copy (_5.0: &bald_output_io::OutputTransaction); _7 = copy (_5.1: &std::path::Path); "
                    "_13 = &_1; _12 = File::metadata(move _13) -> [return: bbNUM, unwind: bb26];")
    disc, = exact(code[branch], "_11 = <Result<Metadata, std::io::Error> as Try>::branch(move _12) "
                  "-> [return: bbNUM, unwind: bb26];")
    ok, err, dead = exact(code[disc], "_14 = discriminant(_11); "
                          "switchInt(move _14) -> [0: bbNUM, 1: bbNUM, otherwise: bbNUM];")
    exact(code[dead], "unreachable;")
    drop, = exact(code[err], "_15 = move ((_11 as Break).0: std::result::Result<!, std::io::Error>); "
                  "_0 = <Result<(File, Option<MmapMut>, u64), std::io::Error> as "
                  "FromResidual<Result<!, std::io::Error>>>::from_residual(copy _15) "
                  "-> [return: bbNUM, unwind: bb26];")
    file, = exact(code[drop], "drop(_2) -> [return: bbNUM, unwind: bb23];")
    ret, = exact(code[file], "drop(_1) -> [return: bbNUM, unwind continue];")
    exact(code[ret], "return;")
    opened, = exact(code[ok], "_16 = move ((_11 as Continue).0: std::fs::Metadata); _10 = move _16; "
                    "_9 = &_10; _8 = Metadata::len(move _9) -> [return: bbNUM, unwind: bb26];")
    entry, = exact(code[opened], "_32 = const false; _18 = move _1; _31 = const false; _19 = move _2; "
                   "_17 = OpenedOutput { file: move _18, reused: copy _3, prepared_map: move _19 }; "
                   "_21 = embedded() -> [return: bbNUM, unwind: bb22];")

    def length(i):
        if code[i].startswith("_29 = copy"):
            end, = exact(code[i], "_29 = copy _8; goto -> bbNUM;")
            value = "len"
        else:
            value, end = exact(code[i], "_29 = const NUM_u64; goto -> bbNUM;")
        exact(code[end], "_26 = (move _27, move _28, move _29); "
              "_0 = Result::<(File, Option<MmapMut>, u64), std::io::Error>::Ok(move _26); "
              f"goto -> bb{ret};")
        return value

    def walk(i, path=()):
        check(i not in path, "cycle in settle")
        block = code[i]
        if block.startswith("_25 ="):
            join, = exact(block, "_25 = &mut _17; _20 = replace(copy _25, copy _6, copy _7) "
                          "-> [return: bbNUM, unwind: bb22];")
            out, = exact(code[join], "goto -> bbNUM;")
            bind = "let (changed, after) := replace opened tx path; "
            attempted = "true"
        elif block.startswith("_20 ="):
            out, = exact(block, "_20 = const false; goto -> bbNUM;")
            bind = "let changed := false; let after := opened; "
            attempted = "false"
        else:
            # The switch successors are zero first, then nonzero.
            if block.startswith("_23 ="):
                test, = exact(block, "_23 = &(_17.2: std::option::Option<memmap2::MmapMut>); "
                              "_22 = Option::<MmapMut>::is_some(move _23) -> [return: bbNUM, unwind: bb22];")
                operand, cond = "move _22", "opened.prepared_map.isSome"
            elif block.startswith("_24 ="):
                test, = exact(block, "_24 = oversized(copy _8, copy _4) -> [return: bbNUM, unwind: bb22];")
                operand, cond = "move _24", "large"
            elif block.startswith("switchInt(copy"):
                test, operand, cond = i, "copy _3", "reused"
            else:
                test, operand, cond = i, "move _21", "embedded"
            no, yes = exact(code[test], f"switchInt({operand}) -> [0: bbNUM, otherwise: bbNUM];")
            positive, negative = (walk(j, path + (i,)) for j in (yes, no))
            expr = f"(if {cond} then ({positive}) else ({negative}))"
            if operand == "move _24":
                return f"(oversized len image).bind (fun large => {expr})"
            return expr
        no, yes = exact(code[out], "_27 = move (_17.0: std::fs::File); "
                        "_28 = move (_17.2: std::option::Option<memmap2::MmapMut>); _30 = copy _20; "
                        "switchInt(move _30) -> [0: bbNUM, otherwise: bbNUM];")
        return (bind + f"some ({attempted}, Except.ok (after.file, after.prepared_map, "
                f"if changed then {length(yes)} else {length(no)}))")

    return f"""
structure Opened (F M : Type) where
  file : F
  reused : Bool
  prepared_map : Option M

variable {{F M T P E D : Type}}

def settle (metadata : F → Except E D) (size : D → Nat) (embedded : Bool)
    (replace : Opened F M → T → P → Bool × Opened F M)
    (file : F) (prepared_map : Option M) (reused : Bool) (image : Nat) (tx : T) (path : P) :
    Option (Bool × Except E (F × Option M × Nat)) :=
  match metadata file with
  | .error e => some (false, .error e)
  | .ok d =>
    let len := size d
    let opened : Opened F M := ⟨file, reused, prepared_map⟩
    {walk(entry)}
"""


def handoff(mir):
    """Check write_inner's data flow conditional on reaching map_output.
    As in parse_origin.uses, require unique definitions in well-formed
    MIR. Shared file borrows can change its length, not its identity.
    """
    bodies = re.findall(r"^fn write_inner\([^\n]*\{(.*?)^\}", mir, re.M | re.S)
    check(len(bodies) == 1, "expected one write_inner")
    lines = [line.strip().split(" -> ")[0].removesuffix(";") for line in bodies[0].splitlines()
             if re.match(r"^        \S", line) and not line.strip().startswith(("debug ", "let "))]
    register = r"(_\d+)"

    def one(pattern):
        hits = [m.groups() for line in lines if (m := re.fullmatch(pattern.replace("@", register), line))]
        check(len(hits) == 1, f"expected one {pattern}, got {hits}")
        return hits[0]

    one(r"_\d+ = map_output\(.*")
    one(r"_\d+ = bald_output_oversized::settle\(.*")
    result, _, _, reused, total, pair = one("@ = bald_output_oversized::settle\\(move @, move @, copy @, copy @, move @\\)")
    path, = one(rf"{pair} = \(copy _\d+, copy @\)")
    flow, = one(r"@ = <Result<\(std::fs::File, Option<memmap2::MmapMut>, u64\), std::io::Error> "
                rf"as Try>::branch\(move {result}\)")
    tup, = one(rf"@ = move \(\({flow} as Continue\)\.0: \(std::fs::File, std::option::Option<memmap2::MmapMut>, u64\)\)")
    file, = one(rf"@ = copy \({tup}\.0: std::fs::File\)")
    mapping, = one(rf"@ = copy \({tup}\.1: std::option::Option<memmap2::MmapMut>\)")
    length, = one(rf"@ = copy \({tup}\.2: u64\)")
    one(rf"@ = Eq\(copy {length}, copy {total}\)")
    request, ref, moved = one(r"@ = MapRequest::<'_> \{ compare_reused: copy _\d+, "
                              rf"path: copy {path}, file: copy @, prepared_map: move @, total_size: copy {total}, "
                              rf".*, reused: copy {reused}, .*\}}")
    one(f"{ref} = &{file}")
    one(f"{moved} = move {mapping}")
    one(rf"@ = map_output\(copy _1, move {request}\)")
    for local in (result, reused, total, pair, flow, tup, file, mapping, length, request, ref, moved):
        one(f"{local} = .+")
        for line in lines:
            if re.search(rf"\b{local}\b", line):
                check(line.startswith(f"{local} = ") or
                      re.search(rf"(?:copy |move |&|discriminant\(|drop\(|copy \(|move \(\(){local}\b", line),
                      f"unexpected use of {local}: {line}")
    return f"{moved} = move {mapping}"


# A single standalone MIR case. The Aeneas catalog requires LLBC and
# cannot run a proof over a module generated by proof_mir.
PACKAGE = "bald-output-oversized"
MODULE = "DriverSettleExtract"
MUTATIONS = {
    "embedded": ("move _21) -> [0: bb9, otherwise: bb15", "move _21) -> [0: bb15, otherwise: bb9"),
    "reuse": ("copy _3) -> [0: bb10, otherwise: bb15", "copy _3) -> [0: bb15, otherwise: bb10"),
    "map": ("move _22) -> [0: bb15, otherwise: bb12", "move _22) -> [0: bb12, otherwise: bb15"),
    "guard": ("move _24) -> [0: bb15, otherwise: bb14", "move _24) -> [0: bb14, otherwise: bb15"),
    "length": ("_29 = copy _8;", "_29 = const 0_u64;"),
    "success": ("_29 = const 0_u64;", "_29 = copy _8;"),
    "ratio": ("saturating_mul(copy _2, const 16_u64)", "saturating_mul(copy _2, const 15_u64)"),
    "excess": ("Shl(const 32_u64, const 20_i32)", "Shl(const 31_u64, const 20_i32)"),
}


def verify(work, mir, checked, mutation=None):
    generated = MODULE + "Mir"
    source = "import Std\nnamespace " + MODULE + "\n" + threshold(mir, checked) + settle(mir) + "end " + MODULE + "\n"
    (work / f"{generated}.lean").write_text(source)
    lean = ["lean", "-DwarningAsError=true"]
    subprocess.run([*lean, "-o", f"{generated}.olean", f"{generated}.lean"], cwd=work, check=True)
    proof = ROOT / "verification/aeneas" / f"{MODULE}.lean"
    result = subprocess.run([*lean, proof], cwd=work, env=dict(os.environ, LEAN_PATH=str(work)),
                            text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if mutation:
        check(result.returncode == 1 and f"{MODULE}.lean:" in result.stdout and "error:" in result.stdout,
              f"expected Lean rejection of {mutation}: {result.stdout}")
        print("rejected", mutation)
    else:
        print(result.stdout, flush=True)
        result.check_returncode()
        audits = re.findall(r"depends on axioms: \[(.*?)\]", result.stdout)
        check(len(audits) == 9 and all(set(a.split(", ")) <= {"propext", "Classical.choice", "Quot.sound"}
                                       for a in audits), "unexpected axiom report")


def run(work, checked):
    flag = str(checked).lower()
    print(f"debug assertions and overflow checks: {flag}", flush=True)
    os.environ.update(CARGO_PROFILE_DEV_DEBUG="0", CARGO_PROFILE_DEV_OVERFLOW_CHECKS=flag,
                      CARGO_PROFILE_DEV_DEBUG_ASSERTIONS=flag)
    os.environ.pop("BALD_MIR_DIR", None)
    path = work / f"{flag}.mir"
    emit_mir(PACKAGE, path)
    mir = path.read_text()
    caller = work / f"caller-{flag}.mir"
    emit_mir("bald-output", caller)
    body = caller.read_text()
    transfer = handoff(body)
    check(body.count(transfer + ";") == 1, "ambiguous map transfer")
    try:
        handoff(body.replace(transfer + ";", transfer.split(" = ")[0] + " = Option::<MmapMut>::None;"))
    except ValueError:
        print("rejected dropped prepared_map")
    else:
        raise ValueError("accepted dropped prepared_map")
    verify(work, mir, checked)
    for name, (before, after) in MUTATIONS.items():
        check(mir.count(before) == 1, f"expected one site for {name}")
        verify(work, mir.replace(before, after), checked, name)


if __name__ == "__main__":
    os.chdir(ROOT)
    subprocess.run([ROOT / "scripts/check-lean-version.sh"], check=True)
    subprocess.run(["rustc", "--version"], check=True)
    with tempfile.TemporaryDirectory() as tmp:
        for mode in (True, False):
            run(Path(tmp), mode)
