"""Translate movement retry and adoption guards from pinned dev MIR."""
import argparse
from pathlib import Path
import re
import subprocess
import tempfile

from link_dispatch import body, digest, edges

OUT = Path(__file__).with_name("LinkAdoptionMir.lean")

# Pin each complete normal and cleanup graph including its nested closures.
REVIEW = {
    "::default": "4a63cab24be9025a19056b4eed44b9b2ddcbaefab8326255eea7229700c0c185",
    "::include": "41a72516dfd5a8afdd355c46392993af7a66e393dcb9c734acd6683aa9f8651b",
    "dependents": "dda3d0f582088cb328e10c2ce144ef5a9298049176676d7670edae6e15b64e06",
    "adopt": "cc4a51ed7b68df5d5a525597129adbd307dc62d3239c7dc7b748ae2549011c12",
    "sooner_bytes": "855cb3846f596df4dd08c5a1fbf303e518753f4ba5c5024fb6f324e522120e4a",
    "::replace_sooner_bytes": "c6e2bda2df50a0f6161243f7aca978d472525de2ef5c550b8af39ecee509e1f1",
    "::replace_sooner_objects": "0b48dcfc81eb463efa24f41927b3f5c5364d7093b7dc8796031a6eb22e1eb485",
}


def graph(data, name, reviewed):
    names = [n for n in re.findall(r"^fn (.*?)\(", data, re.M) if n.endswith(name) or name + "::" in n]
    bodies = [body(data, fn) for fn in names]
    if reviewed and digest(" ".join(bodies)) != REVIEW[name]:
        raise ValueError(f"unsupported {name} or nested closures")
    return {int(i): code.strip() for i, code in
            re.findall(r"^    bb(\d+): \{\n(.*?)^    \}", bodies[0], re.M | re.S)}


def branch(block, arm):
    return dict(edges(block))[arm]


def constant(pattern, block):
    match, = re.findall(pattern, block)
    return match


def decision(g, tests, leaves, start=0):
    """Lower until the next stated handoff. A loop backedge is a leaf."""
    def walk(i, seen):
        if i in leaves:
            instruction, value = leaves[i]
            if instruction not in g[i]:
                raise ValueError(f"unexpected instruction at bb{i}")
            return value
        if i in seen:
            raise ValueError(f"unexpected loop at bb{i}")
        visited = seen | {i}
        if i in tests:
            test, positive = tests[i]
            yes = walk(branch(g[i], positive), visited)
            no = walk(branch(g[i], "0"), visited)
            return f"(if {test} then {yes} else {no})"
        return walk(branch(g[i], ""), visited)
    return walk(start, set())


def lower(moves, policy, reviewed=True):
    graph(moves, "::default", reviewed)
    inc = graph(moves, "::include", reviewed)
    dep = graph(moves, "dependents", reviewed)
    obj = graph(moves, "adopt", reviewed)
    sooner = graph(moves, "sooner_bytes", reviewed)
    size = graph(policy, "::replace_sooner_bytes", reviewed)
    count = graph(policy, "::replace_sooner_objects", reviewed)
    cap = constant(r"const MOST_OBJECTS: usize = const (\d+)_usize;", moves)
    rounds = constant(r"Eq\(move _12, const (\d+)_u8\)", inc[0])
    step = constant(r"AddWithOverflow\(copy \(_1.2: u8\), const (\d+)_u8\)", inc[45])

    def factors(g, test, dest):
        return [constant(rf"_{dest} = const (\d+)_u64;", g[branch(g[test], a)]) for a in ("otherwise", "0")]

    rust_bytes, native_bytes = factors(size, 0, 5)
    rust_obj, native_obj = factors(count, 1, 9)
    lo, hi = constant(r"clamp\(move _5, const (\d+)_u64, const (\d+)_u64\)", count[5])
    shift = constant(r"Shr\(copy _2, const (\d+)_i32\)", count[1])
    mins = [constant(r"Shl\(const (\d+)_u64, const (\d+)_i32\)", size[branch(size[branch(size[4], a)], "")])
            for a in ("otherwise", "0")]

    # Inputs at each switch are the corresponding service's result or
    # discriminant. The digest guards operand identities and error arms.
    checks = {i: (s, "otherwise") for i, s in [
        (0, f"rounds == {rounds}"), (5, "ordinary"), (8, "!x86"), (10, "pie"), (13, "dynamic"),
        (16, "seen"), (18, "complete"), (21, "direct"), (38, "required")]}
    checks[3] = ("promote", "1")
    request = decision(inc, checks, {2: ("::Err", ".rounds"), 30: ("::Err", ".promotion"),
                        40: ("::Err", ".required"), 42: ("dependents(", ".lookup")})
    finish = decision(inc, {44: ("failed", "1")}, {46: ("::from_residual", "none"),
                      47: ("::Ok", f"some (rounds + {step})")}, 43)
    limits = decision(dep, {6: ("unreadable", "1"), 22: ("tooMany", "otherwise"), 36: ("tooLarge", "1")},
                      {9: ("::from_residual", ".unreadable"), 28: ("::Err", ".objects"),
                       38: ("::from_residual", ".bytes"), 40: ("::next(", ".iterate")})
    loop = decision(dep, {41: ("item", "1"), 46: ("failed", "1")},
                    {47: ("return: bb40", ".again"), 48: ("::from_residual", ".error"),
                     50: ("::Ok", ".done")}, 40)
    item = decision(obj, {5: ("whole", "otherwise"), 10: ("!rel", "otherwise"), 12: ("held", "1"),
                    17: ("oldError", "1"), 26: ("parseError", "1"), 30: ("oldError", "1"),
                    35: ("over", "otherwise")},
                    {6: ("::Ok", ".skip"), 11: ("::Ok", ".skip"), 20: ("::from_residual", ".error"),
                     23: ("::Ok", ".replace"), 28: ("::from_residual", ".error"),
                     32: ("::from_residual", ".error"), 40: ("::Err", ".error"), 41: ("::Ok", ".append")})
    def exceeds(block):
        return {"Gt": ">", "Ge": "≥", "Lt": "<", "Le": "≤"}[constant(r"= (Gt|Ge|Lt|Le)\(", block)]
    large = decision(sooner, {7: (f"decide (amount {exceeds(sooner[7])} maximum)", "otherwise")},
                     {14: ("::Err", "true"), 15: ("::Ok", "false")})
    return f"""-- Generated by link_adoption_mir.py from Rust 1.100.0 dev MIR.
namespace LinkAdoption.Mir

inductive Request where
  | rounds | promotion | required | lookup
  deriving DecidableEq, Repr

inductive Budget where
  | unreadable | objects | bytes | iterate
  deriving DecidableEq, Repr

inductive Loop where
  | again | error | done
  deriving DecidableEq, Repr

inductive Action where
  | skip | replace | error | append
  deriving DecidableEq, Repr

def objects (image : Nat) (rust : Bool) :=
  min {hi} (max {lo} ((image / 2^{shift}) / (if rust then {rust_obj} else {native_obj})))

def bytes (image : Nat) (rust : Bool) :=
  max (image / (if rust then {rust_bytes} else {native_bytes}))
    (if rust then {mins[0][0]} * 2^{mins[0][1]} else {mins[1][0]} * 2^{mins[1][1]})

def request (rounds : Nat) (promote ordinary x86 pie dynamic seen complete direct required : Bool) : Request :=
  {request}

def finish (rounds : Nat) (failed : Bool) : Option Nat :=
  {finish}

def tooLarge (amount maximum : Nat) : Bool :=
  {large}

def budget (unreadable : Bool) (count amount image : Nat) (rust : Bool) : Budget :=
  let tooMany := decide (count {exceeds(dep[22])} objects image rust)
  let tooLarge := tooLarge amount (bytes image rust)
  {limits}

def loop (item failed : Bool) : Loop :=
  {loop}

def action (whole rel held oldError parseError : Bool) (lengthAfterPush : Nat) : Action :=
  let over := decide (lengthAfterPush {exceeds(obj[35])} {cap})
  {item}

end LinkAdoption.Mir
"""


def controls(moves, policy, program):
    changes = [
        ("Eq(move _12, const 3_u8)", "Eq(move _12, const 4_u8)"),
        ("[0: bb41, otherwise: bb39]", "[0: bb39, otherwise: bb41]"),
        ("[0: bb23, otherwise: bb19]", "[0: bb19, otherwise: bb23]"),
        ("AddWithOverflow(copy (_1.2: u8), const 1_u8)", "AddWithOverflow(copy (_1.2: u8), const 2_u8)"),
        ("Gt(copy _26, copy _37)", "Ge(copy _26, copy _37)"),
        ("[0: bb47, 1: bb48, otherwise: bb7]", "[0: bb48, 1: bb47, otherwise: bb7]"),
        ("Gt(move _69, const MOST_OBJECTS)", "Ge(move _69, const MOST_OBJECTS)"),
        ("Gt(move _15, move _16)", "Ge(move _15, move _16)"),
        ("switchInt(move _17) -> [0: bb7, otherwise: bb6]", "switchInt(move _17) -> [0: bb6, otherwise: bb7]"),
        ("const MOST_OBJECTS: usize = const 2048_usize;", "const MOST_OBJECTS: usize = const 2047_usize;"),
        ("_9 = const 40_u64;", "_9 = const 41_u64;"),
        ("_5 = const 48_u64;", "_5 = const 47_u64;"),
        ("Shl(const 5_u64, const 20_i32)", "Shl(const 6_u64, const 20_i32)"),
    ]
    for old, new in changes:
        if moves.count(old) + policy.count(old) != 1:
            raise ValueError(f"invalid mutation: {old}")
        args = moves.replace(old, new), policy.replace(old, new)
        if lower(*args, reviewed=False) == program:
            raise ValueError(f"missed change: {old}")
        try:
            modified = lower(*args)
        except ValueError:
            continue
        if modified == OUT.read_text():
            raise ValueError(f"accepted change: {old}")
    print(f"Changed and rejected {len(changes)} movement MIR projections", flush=True)


def replay(work):
    here = OUT.parent
    lib = work / "libbald_performance_policy.rlib"
    exe = work / "budget"
    subprocess.run(["rustc", "--edition=2024", "--crate-name", "bald_performance_policy", "--crate-type=lib",
                    here.parent / "crates/bald-performance-policy/src/lib.rs", "-o", lib], check=True)
    subprocess.run(["rustc", "--edition=2024", here / "link_adoption_probe.rs", "--extern",
                    f"bald_performance_policy={lib}", "-o", exe], check=True)
    data = subprocess.check_output([exe])
    subprocess.run(["lean", "-DwarningAsError=true", "--run", here / "LinkAdoptionReplay.lean"],
                   input=data, check=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    action = parser.add_mutually_exclusive_group(required=True)
    action.add_argument("--write", action="store_true")
    action.add_argument("--check", action="store_true")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as root:
        work = Path(root).resolve()

        def build(name):
            path = work / f"{name}.mir"
            subprocess.run(["cargo", "rustc", "--locked", "--lib", "-p", "bald-" + name, "--",
                            f"--emit=mir={path}"], cwd=OUT.parent.parent, check=True)
            return path.read_text()

        moves, policy = build("elf-replace-moves"), build("performance-policy")
        program = lower(moves, policy)
        if args.write:
            OUT.write_text(program)
        elif OUT.read_text() != program:
            raise ValueError(f"stale {OUT}")
        else:
            controls(moves, policy, program)
            replay(work)


if __name__ == "__main__":
    main()
