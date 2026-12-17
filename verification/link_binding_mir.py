"""Lift normal paths of bald_resolve_binding::select on ordinary definitions.

Specialize only on the previous rank and incoming ELF binding. Keep policy
bits and the load-order answer symbolic. Symbol identities are opaque and
the only representable write to the definition is Section(source).
"""

import argparse
import hashlib
import json
import re
import subprocess
import tempfile
from pathlib import Path

from relr_encode_mir import ROOT, block, check, functions

DEST = Path(__file__).with_name("LinkBindingMir.lean")
SRC = ROOT / "crates/bald-resolve-binding/src/lib.rs"
HEADER = (
    "fn select(_1: &mut bald_resolve_types::Global<'_>, _2: InputSymbolId, _3: u8, _4: DefinitionPolicy, "
    "_5: bool, _6: impl Fn(InputSymbolId) -> bool, _7: impl FnOnce(Displaced)) -> Option<Collision>"
)
DEF = "((*_1).3: bald_resolve_types::Definition)"
RANK = "((*_1).4: u8)"
UNIQUE = "((*_1).11: bald_resolve_types::UniqueState)"
SECTION = f"(({DEF} as Section).0: bald_input_types::InputSymbolId)"
CONSTS = {
    "const false": "false",
    "const true": "true",
    "const bald_elf_types::STB_WEAK": 2,
    "const bald_elf_types::STB_GLOBAL": 1,
    "const bald_elf_types::STB_GNU_UNIQUE": 10,
    "const bald_resolve_types::RANK_UNDEF": 0,
    "const bald_resolve_types::RANK_WEAK": 1,
    "const bald_resolve_types::RANK_COMMON": 2,
    "const bald_resolve_types::RANK_STRONG": 3,
    "const bald_resolve_types::UniqueState::NONE": 0,
    "const bald_resolve_types::UniqueState::SELECTED": 1,
    "Option::<Collision>::None": "none",
}


def boolean(value):
    return str(value).lower()


def operand(raw, env):
    if raw in CONSTS:
        return CONSTS[raw]
    if m := re.fullmatch(r"(?:copy|move) (.+)", raw):
        check(m[1] in env, f"unknown operand {raw}")
        return env[m[1]]
    raise ValueError(f"unsupported operand {raw}")


def expression(rhs, env, promoted):
    if m := re.fullmatch(
        r"const select::<impl Fn\(InputSymbolId\) -> bool, impl FnOnce\(Displaced\)>::promoted\[(\d+)\]", rhs
    ):
        return promoted[int(m[1])]
    if m := re.fullmatch(r"(Eq|Ne|Gt|Lt)\((.+), (.+)\)", rhs):
        a, b = (operand(x, env) for x in m.groups()[1:])
        check(isinstance(a, int) and isinstance(b, int), rhs)
        return boolean({"Eq": a == b, "Ne": a != b, "Gt": a > b, "Lt": a < b}[m[1]])
    if m := re.fullmatch(r"Not\((.*)\)", rhs):
        return "(!" + operand(m[1], env) + ")"
    if rhs == "Section(copy _2)":
        return "source"
    if rhs == f"discriminant({DEF})":
        check(env[DEF] == "old", "unexpected definition discriminant")
        return 0  # Section, exercised by the native weak/weak query
    if rhs == "&" + UNIQUE:
        return env[UNIQUE]
    if m := re.fullmatch(r"<UniqueState as PartialEq>::(eq|ne)\((.*), (.*)\)", rhs):
        a, b = (operand(x, env) for x in m.groups()[1:])
        check(a in (0, 1) and b in (0, 1), rhs)
        return boolean((a == b) == (m[1] == "eq"))
    if m := re.fullmatch(r"UniqueState::is_lost\((.*)\)", rhs):
        check(operand(m[1], env) in (0, 1), rhs)
        return "false"
    if m := re.fullmatch(r"Collision \{ previous_unique: (.*) \}", rhs):
        return operand(m[1], env)
    if m := re.fullmatch(r"core::bool::<impl bool>::then_some::<Collision>\((.*), (.*)\)", rhs):
        return f"(if {operand(m[1], env)} then some {operand(m[2], env)} else none)"
    # Track the two callback arguments. A displacement must observe the
    # original global, and a load-order query must concern the old section.
    if rhs == "&(*_1)":
        return "global"
    if m := re.fullmatch(r"Displaced::previous\((.*)\)", rhs):
        check(operand(m[1], env) == "global" and not env["changed"], "late displacement lookup")
        # Ordinary weak definitions are sections. Undefined symbols may
        # have file-backed demand. Strong definitions displace no history.
        return ("event", {0: env["fileDemand"], 1: True, 3: False}[env[RANK]])
    if m := re.fullmatch(r"discriminant\((_\d+)\)", rhs):
        tag, present = env[m[1]]
        check(tag == "event", rhs)
        return int(present)
    if m := re.fullmatch(r"copy \(\((_\d+) as Some\)\.0: Displaced\)", rhs):
        check(env[m[1]] == ("event", True), rhs)
        return "history"
    if rhs == "&_6":
        return "order"
    if rhs in ("copy " + SECTION, "&" + SECTION):
        check(env[DEF] == "old", rhs)
        return "previous"
    if m := re.fullmatch(r"copy \(\*(_\d+)\)", rhs):
        check(env[m[1]] == "previous", rhs)
        return "previous"
    if m := re.fullmatch(r"\(((?:move|copy) _\d+),\)", rhs):
        return operand(m[1], env)
    if m := re.fullmatch(
        r"<impl FnOnce\(Displaced\) as FnOnce<\(Displaced,\)>>::call_once\((.*), (.*)\)",
        rhs,
    ):
        check([operand(x, env) for x in m.groups()] == ["displace", "history"], rhs)
        check(not env["changed"] and not env["displaced"], "late or repeated displacement")
        env["displaced"] = True
        return "()"
    if m := re.fullmatch(r"<impl Fn\(InputSymbolId\) -> bool as Fn<\(InputSymbolId,\)>>::call\((.*), (.*)\)", rhs):
        check([operand(x, env) for x in m.groups()] == ["order", "previous"], rhs)
        check(not env["queried"], "repeated order query")
        env["queried"] = True
        return "earlier"
    return operand(rhs, env)


def walk(blocks, promoted, pc, env, seen):
    check(pc not in seen, f"select loop at bb{pc}")

    def visit(target):
        return walk(blocks, promoted, int(target), env.copy(), seen | {pc})

    lines = blocks[pc]
    for i, line in enumerate(lines):
        terminal = line == "return" or " -> [" in line or line.startswith("goto -> ")
        check(terminal == (i == len(lines) - 1), f"bad terminator in bb{pc}")
        if line == "return":
            check(env[DEF] in ("old", "undefined", "source"), line)
            return (
                "⟨"
                + ", ".join(
                    [
                        boolean(env[DEF] == "source"),
                        str(env[RANK]),
                        str(env[UNIQUE]),
                        boolean(env["displaced"]),
                        boolean(env["queried"]),
                        env["_0"],
                    ]
                )
                + "⟩"
            )
        if m := re.fullmatch(r"goto -> bb(\d+)", line):
            return visit(m[1])
        if m := re.fullmatch(r"drop\(_[67]\) -> \[return: bb(\d+), unwind(?: continue|: bb\d+)\]", line):
            return visit(m[1])
        if m := re.fullmatch(r"switchInt\((.*)\) -> \[(.*)\]", line):
            value = operand(m[1], env)
            targets = {}
            for entry in m[2].split(", "):
                key, dest = entry.split(": bb")
                check(key not in targets, entry)
                targets[key] = dest
            other = targets.pop("otherwise")
            if isinstance(value, int):
                return visit(targets.get(str(value), other))
            check(list(targets) == ["0"], line)
            if value in ("true", "false"):
                return visit(other if value == "true" else targets["0"])
            check(value in ("_lld", "allow", "_extracted", "earlier"), line)
            yes, no = visit(other), visit(targets["0"])
            if yes == no:
                return yes
            return block(f"if {value} then", yes) + "\n" + block("else", no)
        stmt, _, edge = line.rpartition(" -> ") if " -> [" in line else (line, "", "")
        dest, rhs = stmt.split(" = ", 1)
        if dest in (DEF, RANK, UNIQUE):
            env["changed"] = True
        else:
            check(re.fullmatch(r"_\d+", dest) and int(dest[1:]) not in range(1, 8), line)
        env[dest] = expression(rhs, env, promoted)
        if dest == DEF:
            check(env[dest] == "source", "unsupported definition write")
        if edge:
            m = re.fullmatch(r"\[return: bb(\d+), unwind: bb\d+\]", edge)
            check(m, edge)
            return visit(m[1])
    raise ValueError(f"empty bb{pc}")


PRELUDE = """-- Generated by verification/link_binding_mir.py from bald_resolve_binding::select.
namespace LinkBinding.Mir

inductive Rank where
  | undef | weak | strong
  deriving DecidableEq, Repr

structure Update where
  incoming : Bool
  rank : Nat
  unique : Nat
  displaced : Bool
  queried : Bool
  collision : Option Bool
  deriving DecidableEq, Repr

def select (prior : Rank) (weak _lld allow _extracted earlier fileDemand : Bool) : Update :=
  match prior, weak with"""


def emit(mir):
    funcs = functions(mir.read_text())
    # Bind the event classification and weak section's file projection.
    previous = [v for k, v in funcs.items() if "::previous(" in k or "::previous::" in k]
    check(hashlib.sha256(repr(previous).encode()).hexdigest() ==
          "7bacc8894a7488e96a9cc0477da0408f773d107d53cb1fe23844ccbb70dc9f80", "unsupported Displaced::previous MIR")
    blocks = funcs[HEADER]
    promoted = {}
    for name, const in funcs.items():
        if m := re.fullmatch(r"const select::promoted\[(\d+)\]: &UniqueState =", name):
            first = const[0][0]
            check(first.startswith("_1 = ") and const == {0: [first, "_0 = &_1", "return"]}, name)
            promoted[int(m[1])] = CONSTS[first[5:]]
    out = [PRELUDE]
    for label, rank in [("undef", 0), ("weak", 1), ("strong", 3)]:
        for weak in (False, True):
            env = {
                "_3": 2 if weak else 1,
                "(_4.0: bool)": "_lld",
                "(_4.1: bool)": "allow",
                "_5": "_extracted",
                "_7": "displace",
                RANK: rank,
                DEF: "old" if rank else "undefined",
                UNIQUE: 0,
                "displaced": False,
                "queried": False,
                "changed": False,
            }
            no, yes = (walk(blocks, promoted, 0, dict(env, fileDemand=demand), set())
                       for demand in (False, True))
            body = no if no == yes else block("if fileDemand then", yes) + "\n" + block("else", no)
            out.append("  | ." + label + ", " + boolean(weak) + " =>\n    " + body.replace("\n", "\n    "))
    return "\n".join(out) + "\n\nend LinkBinding.Mir\n"


def compile_mir(mir):
    cargo = subprocess.run(
        [
            "cargo",
            "rustc",
            "--locked",
            "--lib",
            "-p",
            "bald-resolve-binding",
            "--message-format=json-render-diagnostics",
            "--",
            f"--emit=mir={mir}",
        ],
        cwd=ROOT,
        stdout=subprocess.PIPE,
        check=True,
        text=True,
    )
    names = {
        "bald_resolve_binding",
        "bald_resolve_types",
        "bald_resolve_shard_state",
        "bald_input_types",
        "bald_elf_types",
    }
    libs, deps = {}, set()
    for line in cargo.stdout.splitlines():
        event = json.loads(line)
        if event["reason"] == "compiler-artifact":
            name = event["target"]["name"]
            for path in event["filenames"]:
                deps.add(Path(path).parent)
                if path.endswith(".rlib") and name in names:
                    check(name not in libs, f"ambiguous {name}")
                    libs[name] = path
    check(set(libs) == names, "missing binding dependencies")
    binder = libs.pop("bald_resolve_binding")
    flags = ["rustc", "--edition=2024", *(f"-Ldependency={d}" for d in sorted(deps))]
    for name, path in libs.items():
        flags.extend(["--extern", f"{name}={path}"])
    return flags, binder


# One line for each combination of prior state, binding, policy,
# extraction and possible load-order answer, in the Rust probe's order.
LEAN_PROBE = """
def probe : IO Unit := do
  for prior in [Rank.undef, Rank.weak, Rank.strong] do
    for bits in [:64] do
      let bit := fun (k : Nat) => bits &&& k != 0
      let u := select prior (bit 1) (bit 2) (bit 4) (bit 8) (bit 16) (bit 32)
      let diag := u.collision.map (fun b => b.toNat + 1) |>.getD 0
      let values := [u.incoming.toNat, u.rank, u.unique, u.displaced.toNat, u.queried.toNat, diag]
      IO.println (String.intercalate " " (values.map toString))
"""

MUTATIONS = [
    ("binding == STB_WEAK", "binding != STB_WEAK"),
    ("if rank > g.rank || earlier_weak", "if rank < g.rank || earlier_weak"),
    ("if rank > g.rank || earlier_weak", "if rank > g.rank || (earlier_weak && extracted)"),
    ("(!allow_multiple_def).then_some", "allow_multiple_def.then_some"),
    ("Collision { previous_unique }", "Collision { previous_unique: !previous_unique }"),
    ("g.rank = rank;", "g.rank = RANK_WEAK;"),
    ("g.rank = if weak || unique", "g.rank = if !weak || unique"),
]


def controls(directory, flags, binder, original, mir):
    def native(lib):
        exe = directory / "probe"
        probe = Path(__file__).with_name("link_binding_probe.rs")
        subprocess.run([*flags, "--extern", f"binder={lib}", probe, "-o", exe], check=True)
        rows = subprocess.check_output([exe], text=True, timeout=10).splitlines()
        check(len(rows) == 192, "wrong number of native binding transitions")
        return rows

    # Changes outside the supported MIR fragment on an ordinary path
    # must stop extraction, even if the old projected result still fits.
    bad = directory / "unsupported.mir"
    for before, after in [
        ("((*_1).4: u8) = move _24", "((*_1).5: u8) = move _24"),
        ("_102 = Gt(", "_102 = Unknown("),
        ("_21 = Section(copy _2)", "_21 = Section(copy _36)"),
        ("_131 = const false;\n        _131 = const true;", "goto -> bb0;"),
        ("Displaced::Demand(copy _5)", "Displaced::WeakDefinition(copy _5)"),
        ("_0 = Displaced::WeakDefinition(move _3)", "_0 = Displaced::Demand(move _3)"),
    ]:
        check(mir.read_text().count(before) == 1, before)
        bad.write_text(mir.read_text().replace(before, after))
        try:
            emit(bad)
        except ValueError:
            continue
        raise ValueError(f"unsupported change survived: {after}")

    rust = native(binder)
    programs = [original]
    expected = list(rust)
    lib = directory / "libbinding.rlib"
    src = directory / "binding.rs"
    mutation = directory / "binding.mir"
    body = SRC.read_text()
    for before, after in MUTATIONS:
        check(body.count(before) == 1, before)
        src.write_text(body.replace(before, after))
        subprocess.run([*flags, "--out-dir", directory,
                        "--crate-type=rlib", f"--emit=mir={mutation},link={lib}", src], check=True)
        changed = emit(mutation)
        actual = native(lib)
        check(changed != original and actual != rust, f"ineffective binding mutation: {after}")
        programs.append(changed)
        expected.extend(actual)

    test = directory / "Probe.lean"
    pieces = []
    calls = ["def main : IO Unit := do"]
    for i, program in enumerate(programs):
        code = program.replace("end LinkBinding.Mir", LEAN_PROBE + "\nend LinkBinding.Mir")
        pieces.append(code.replace("LinkBinding.Mir", f"Case{i}"))
        calls.append(f"  Case{i}.probe")
    test.write_text("\n".join(pieces + calls) + "\n")
    proc = subprocess.run(["lean", "-DwarningAsError=true", "--run", test], stdout=subprocess.PIPE, text=True)
    check(proc.returncode == 0, proc.stdout)
    actual = proc.stdout
    rows = actual.splitlines()
    check(len(rows) == len(expected), "wrong number of Lean binding transitions")
    for i, (row, rust_row) in enumerate(zip(rows, expected, strict=True)):
        check(row == rust_row, f"program {i // 192}, transition {i % 192}: Lean {row}, Rust {rust_row}")
    print(f"Matched {len(expected)} Rust binding transitions across production and {len(MUTATIONS)} mutants")
    print("Rejected unsupported global write, unknown instruction, changed source, displacement and control flow")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--write", action="store_true")
    mode.add_argument("--check", action="store_true")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="binding-mir-") as temp:
        directory = Path(temp)
        mir = directory / "cargo.mir"
        flags, binder = compile_mir(mir)
        result = emit(mir)
        if args.write:
            DEST.write_text(result)
        else:
            check(result == DEST.read_text(), "binding MIR changed, regenerate with --write and re-prove")
            controls(directory, flags, binder, result, mir)


if __name__ == "__main__":
    main()
