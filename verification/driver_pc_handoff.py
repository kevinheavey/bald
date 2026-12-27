"""Standalone normal-MIR projection. Run python3 verification/driver_pc_handoff.py.

The interface starts with the successful serial call. Follow the wrapper's
actual moves, specialize normal edges, and emit only the guards still needed
in Lean. Aliases are transparent on this path: reject stores and unknown
calls. Drop flags/cleanup after construction of the Ok result are outside
the projection. Like driver_onepass_route, use a digest as an additional
drift check, not as a decoder. No cache of MIR between modes.
"""
import argparse
import hashlib
import os
from pathlib import Path
import re
import subprocess
import tempfile
import tomllib

from proof_mir import ROOT, check, emit_mir
from driver_pc_handoff_order import decode

HERE = ROOT / "verification"
PACKAGES = ("layout-bin-core layout-bin-ordering layout-bin-names balanced-order-types "
            "call-graph-types arm-purecode arm-exidx layout-bin").split()


class Mir:
    def __init__(self, directory):
        self.src = {p: (directory / (p + ".mir")).read_text() for p in PACKAGES}
        self.used = {}

    def __call__(self, pkg, pattern):
        out = []
        for item in re.finditer(r"^(fn |const )([^\n]+)\n(.*?)^\}", self.src[pkg], re.S | re.M):
            head = item[2]
            name = head.split("(")[0] if item[1] == "fn " else head.rsplit(": ", 1)[0]
            if not re.search(pattern, name):
                continue
            body = {int(n): " ".join(b.split()).split(", unwind")[0]
                    for n, b in re.findall(r"^    bb(\d+): \{\n(.*?)^    \}", item[3], re.S | re.M)}
            out.append(body)
            self.used[pkg, head] = body
        check(out, (pkg, pattern))
        return out

    def one(self, pkg, name):
        body, = self(pkg, "^" + re.escape(name) + "$")
        return body

    def digest(self):
        return hashlib.sha256(repr(sorted(self.used.items())).encode()).hexdigest()


def need(b, *tests):
    for n, s in tests:
        check(s in b[n], (n, s, b[n]))


def path(b, labels):
    """Require every unconditional edge. Switch successors handled by lower()."""
    for pc, nxt in zip(labels, labels[1:]):
        line = b[pc]
        if "switchInt(" not in line:
            check(re.search(r"(?:return: |goto -> )bb" + str(nxt) + r";?$", line), (pc, line))
        yield pc, nxt, line


def linear(b, *labels):
    for _, _, line in path(b, labels):
        check("switchInt" not in line and "(*" not in line.split(" = ")[0], line)


def machine_test(b):
    need(b, (0, "_3 = no_retag copy (*_2); switchInt(copy ((*_3).3: u16))"),
         (1, "_0 = const false; goto -> bb3;"), (2, "_0 = const true; goto -> bb3;"), (3, "return;"))
    targets = re.findall(r"(\w+): bb(\d+)", b[0])
    check(targets[-1] == ("otherwise", "1") and all(t == "2" for _, t in targets[:-1]), targets)
    return "[" + ", ".join(str(int(v)) for v, _ in targets[:-1]) + "]"


def machines(mir):
    # The constants in MIR are unevaluated paths.
    elf = (ROOT / "crates/bald-elf-types/src/lib.rs").read_text()

    def eq(pkg, fn, k):
        need(mir.one(pkg, fn + "::{closure#0}"),
             (0, "_3 = copy ((*_4).3: u16); _0 = Eq(move _3, const bald_elf_types::EM_" + k + "); return;"))
        return re.search(r"pub const EM_" + k + r": u16 = (\d+);", elf)[1]

    ppc = eq("layout-bin", "bin_finish", "PPC64")
    pure = "arm-purecode"
    m = mir.one(pure, "merge")
    linear(m, 0, 1, 2, 3)
    stop = int(re.search(r"0: bb(\d+),", m[3])[1])
    need(m, (0, "::iter(copy _2)"), (1, "::find::<"), (2, "::is_some_and::<"),
         (3, "switchInt(move _5) -> [0: bb"), (stop, "return;"))
    need(mir.one(pure, "merge::{closure#0}"), (0, ".3: u16); _0 = Ne(move _3, const 0_u16);"))
    targets = machine_test(mir.one(pure, "merge::{closure#1}"))
    # Regardless of the read-only or_else lookup, filter arm(files) is
    # false. Try::branch(None) takes Break and reserve returns its default.
    ex = "arm-exidx"
    a = mir.one(ex, "arm")
    linear(a, 0, 1, 2)
    need(a, (0, "::iter(copy _1)"), (1, "::any::<"), (2, "return;"))
    arm = eq(ex, "arm", "ARM")
    t = mir.one(ex, "table_entries")
    linear(t, 0, 1, 2, 3)
    stop = int(re.search(r"bb(\d+);?$", t[6])[1])
    linear(t, 6, stop)
    need(t, (0, "_11 = Option::<usize>::or_else"), (1, "files: copy _2"),
         (1, "_10 = Option::<usize>::filter"), (1, "(move _11, move _13)"),
         (2, "_9 = <Option<usize> as Try>::branch(move _10)"),
         (3, "discriminant(_9); switchInt(move _14) -> [0: bb5, 1: bb6,"),
         (6, "from_residual(const Option::<!>::None)"), (stop, "return;"))
    need(mir.one(ex, "table_entries::{closure#1}"), (0, "_0 = arm(copy _3)"))
    r = mir.one(ex, "reserve")
    linear(r, 0, 1, 2)
    stop = int(re.search(r"bb(\d+);?$", r[4])[1])
    linear(r, 4, stop)
    need(r, (0, "_10 = <Deletions as Default>::default()"), (1, "_13 = table_entries(copy _1, copy _2,"),
         (2, "discriminant(_13); switchInt(move _20) -> [1: bb3, 0: bb4,"), (4, "_0 = move _10;"), (stop, "return;"))
    pkg = "layout-bin-ordering"
    s = mir.one(pkg, "sort_small_data")
    linear(s, 0, 1, 2)
    linear(s, 4, 50)
    need(s, (0, "::first(copy _1)"), (1, "::is_some_and::<"), (2, "switchInt(move _5) -> [0: bb4,"),
         (4, "::Ok(const ())"), (50, "return;"))
    small = machine_test(mir.one(pkg, "sort_small_data::{closure#0}"))
    return {
        "toc": f"i.machines.head?.any (· == {ppc})",
        "merge": f"!((i.machines.find? (· != 0)).any ({targets}.contains ·))",
        "reserve": f"!(i.machines.any (· == {arm}))",
        "small": f"!(i.machines.head?.any ({small}.contains ·))",
    }


def handoff(mir):
    """Translate the BinCore moves across both Result/Continue boundaries."""
    w = mir.one("layout-bin", "bin_sections")
    b = mir.one("layout-bin-core", "bin_core")
    linear(w, 0, 1, 2)
    linear(w, 4, 7, 8)
    need(w, (0, "_9 = copy (_2.7:"), (0, "_18 = no_retag copy ((_2.4:"),
         (0, "_10 = Option::<PreClass<'_>>::None; _11 = Option::<MergePreparation<'_, '_>>::None; "
             "_6 = bin_core(copy _1, move _7, copy _17, move _8, copy _18, copy _3, move _9, copy _19, move _10, move _11)"),
         (1, "as Try>::branch(move _6)"), (2, "discriminant(_5); switchInt(move _12) -> [0: bb4,"),
         (4, "_0 = bin_finish(copy _1, copy _2, move _15)"), (8, "return;"))
    # Either predecessor of 11 yields None in tuple slot 2. _14 is
    # untouched up to the serial arm (the parallel arm instead moves it).
    # Follow normal predecessors back from the call. Neither the arm
    # moving _14 to the parallel tuple nor a second definition can enter.
    incoming = {n: set() for n in b}
    for pc, block in b.items():
        for target in re.findall(r"\bbb(\d+)", block):
            incoming[int(target)].add(pc)
    work, seen = [81], set()
    while work:
        pc = work.pop()
        if pc == 11 or pc in seen:
            continue
        check(pc != 0 and not re.search(r"\b_14\b", b[pc]), ("merge preparation", pc))
        seen.add(pc)
        work.extend(incoming[pc])
    check(incoming[11] == {9, 10}, incoming[11])
    need(b, (9, "_29 = Option::<MergePreparation<'_, '_>>::None; _15 = (move _26, move _28, move _29); goto -> bb11;"),
         (10, "_31 = move _10; _15 = (copy _6, move _30, move _31); goto -> bb11;"),
         (11, "_14 = move (_15.2: std::option::Option<MergePreparation<'_, '_>>);"),
         (81, "_137 = bald_layout_bin_serial::bin::<false>(copy _1, copy _3, copy _5, copy _12, copy _7, copy _8)"),
         (86, "_142 = discriminant(_14); switchInt(move _142) -> [1: bb87, 0: bb98,"),
         (101, "_158 = copy (_7.9: bool); switchInt(move _158) -> [0: bb106,"))
    need(b, (87, "discriminant(((_14 as Some).0: MergePreparation<'_, '_>)); "
                 "switchInt(move _141) -> [0: bb88, otherwise: bb98];"),
         (88, "as Deduplicated"), (90, "::reconcile(move _147,"),
         (103, "_160 = &(_7.4:"), (103, "::is_none(move _160)"),
         (104, "switchInt(move _159) -> [0: bb106, otherwise: bb105];"),
         (105, "_162 = &mut _66; _161 = split_nobits(copy _162,"))
    linear(b, 88, 89, 90)
    linear(b, 103, 104)
    linear(b, 81, 82, 83)
    linear(b, 84, 86)
    linear(b, 98, 99, 100)
    need(b, (83, "discriminant(_136); switchInt(move _138) -> [0: bb84,"),
         (100, "discriminant(_67); switchInt(move _155) -> [0: bb101,"))
    code = []
    for scope, body, initial, pcs, end in (
        ("b", b, "_137", [82, 84, 98, 99, 101, 106], "_0"),
        ("w", w, "_6", [1, 4], "_15"),
    ):
        reg = initial
        for pc in pcs:
            for op in body[pc].split("; "):
                if op.startswith(("switchInt", "goto", "_158 =", "_0 = bin_finish")) or " = const " in op:
                    continue
                dst, rhs = op.split(" = ")
                src, = re.findall(r"_\d+", rhs)
                check(src == reg and re.search(r"^(move |.*as Try>::branch|Result::<.*>::Ok)", rhs), op)
                code.append(f"  let {scope}{dst} := {scope}{reg}")
                reg = dst
            if scope == "b" and pc == 84:
                code.append("  guard (!(reconcile none))")
            if scope == "b" and pc == 101:
                code.append("  guard (!i.zeroToBss)")
        check(reg == end, reg)
        if scope == "b":
            code.append("  let w_6 := b_0")
    return ["  let b_137 := c"] + code


# The last label is the cut, before the prescanned discriminant.
FINISH = list(map(int, """
0 1 2 3 4 5 6 7 15 17 18 19 20 21 22 23 24 25 26 28 29 31 51 52 53 54
55 57 58 59 60 61 63 65 71 75 86 88 89 90 91 93 95 100 102 107 796 108
109 110 111 112 113 114 115 117 118 119 120 121 122 123 125 135 136 137
139 143 144 145 146 147 149 150 174 175 182 183 184 185 186 187 188 189
190 192 193 194 195 196 197 198 199 200 205 206 207 208 209 210 211 213
""".split()))

# Formal parameters that matter to each specialization after propagating
# projections/aliases. Check the mutable arguments too, including the
# OutputSection slice instead of the enclosing OutSecs where appropriate.
CALLS = {
    "sort_init_priority": ("priority", "files (false,false,i.lld,byName) del i.priority plans out rows"),
    "apply_section_ordering": ("lines", "par files (i.reloc,i.script) (i.lines,i.fragment) del out rows inc"),
    "shuffle_before_ordering": ("shuffle", "par diag files (i.lld,i.reloc,i.script,inc) i.order del (out,rows,plans)"),
    "apply_symbols": ("symbols", "ctx par plans out rows"),
    "apply_call_graph": ("graph", "ctx par plans pre out rows"),
    "apply_section_order": ("order", "par diag files i.reloc i.script i.order del out rows inc"),
    "apply_link_order": ("link", "par files del (i.links,plans) secs rows (inc,i.lld,noScript) none"),
    "merge": ("merge", "par files rows secs"),
    "reserve": ("reserve", "par files rows secs plans (armMerge,i.lld,follows)"),
    "sort_small_data": ("small", "files del out rows"),
}
FIELDS = {
    "inputs": "storage transaction diag cache objects resolution folds core opts del",
    "objects": "files dsos",
    "bin": "out rows candidates plans merge properties attributes i.priority i.links stack warnings eh i.groups prescan",
    "opts": "unused i.reloc i.lld i.toc unused i.script id i.symbols i.lines i.fragment warn balance i.profile i.edges report i.order",
    "out": "unused secs",
}
FIELDS = {k: dict(enumerate(v.split())) for k, v in FIELDS.items()}
FIELDS["opts"][32] = "armMerge"
FIELDS["core"] = {7: "inc"}


def call(rhs, regs, code):
    method, params = rhs.split(" -> ")[0].rsplit("(", 1)
    args = [regs[n] for n in re.findall(r"(?:copy|move) (_\d+)", params)]
    name = method.split("::<{closure")[0].split("::")[-1]
    if name in CALLS:
        key, signature = CALLS[name]
        check(args == signature.split(), (name, args, signature))
        code.append(f"  guard ({key} i" + {"priority": " names", "graph": " pre"}.get(key, "") + ")")
        return "okFalse" if key == "shuffle" else "ok"
    if name in ("deref", "deref_mut", "branch"):
        x, = args
        return x
    if name == "is_some_and" and args == ["i.script"]:
        # Prior switch on is_some has already constrained this to None.
        return "false"
    if name == "new" and method == "Vec::<InputSectionId>::new":
        code.append("  let pre : Nat := 0")
        return "pre"
    special = {
        ("first", "files"): "head",
        ("is_some_and", "head"): "toc i",
        ("is_some", "i.script"): "i.script",
        ("is_none", "i.script"): "noScript",
        ("eq", "i.order", "sortByName"): "byName",
        ("folded_sections", "empty"): "folded",
        ("filter", "report", "printFilter"): "filtered",
        ("enabled", "balance"): "!(balanced i)",
        ("orders_code", "balance"): "!(code i)",
        ("follows_script", "i.script"): "follows",
    }
    return special[(name, *args)]


def assign(rhs, regs, code):
    if " -> [return:" in rhs:
        return call(rhs, regs, code)
    ids = re.findall(r"_\d+", rhs)
    args = [regs[x] for x in ids]
    if rhs.startswith("CodeOrder::"):
        check(args == "diag transaction files dsos resolution i.reloc false i.lld folded del inc i.symbols warn i.profile i.edges filtered".split(), args)
        return "ctx"
    if rhs.startswith("{closure@") and args == ["balance"]:
        return "printFilter"
    if " as Continue)" in rhs and args in (["okFalse"], ["ok"]):
        return "false" if args == ["okFalse"] else "targets"
    if rhs.startswith("discriminant("):
        return {"ok": "success", "okFalse": "success", "i.order": "i.order"}[args[0]]
    if rhs == "Ne(copy _27, const 0_u8)" and args == ["i.groups"]:
        return "i.groups != 0"
    if rhs.startswith("(copy ") or rhs.startswith("(move "):
        return "(" + ",".join(args) + ")"
    if rhs.startswith(("copy ", "move ", "&", "no_retag copy ")):
        v, = args
        for k in re.findall(r"\.(\d+):", rhs):
            v = FIELDS[v][int(k)]
        return v
    if rhs.endswith("::None"):
        return "none"
    return {"const true": "true", "const false": "false",
            "const bin_finish::promoted[3]": "sortByName", "const bin_finish::promoted[2]": "empty"}[rhs]


def lower(mir):
    code = handoff(mir)
    need(mir.one("layout-bin", "bin_finish::promoted[3]"), (0, "_1 = SortByName; _0 = &_1;"))
    need(mir.one("layout-bin", "bin_finish::promoted[2]"), (0, "_1 = []; _0 = &_1;"))
    b = mir.one("layout-bin", "bin_finish")
    need(b, (6, "lib.rs:135:38:"), (213, "discriminant(_28)"))
    regs = {"_1": "par", "_2": "inputs", "_3": "bin"}
    for pc, nxt, line in path(b, FINISH):
        for op in line.removesuffix(";").split("; "):
            if op.startswith("goto"):
                continue
            if op.startswith("switchInt"):
                operand, table = re.fullmatch(r"switchInt\((?:copy|move) (_\d+)\) -> \[(.*)\]", op).groups()
                value = regs[operand]
                edges = {k: int(v) for k, v in re.findall(r"(\w+): bb(\d+)", table)}
                if value == "i.order":
                    check(nxt == edges.pop("otherwise"), table)
                    for k in edges:
                        code.append(f"  guard (i.order != {int(k)})")
                elif value == "success":
                    check(edges["0"] == nxt, op)
                else:
                    check(set(edges) == {"0", "otherwise"} and nxt in edges.values(), op)
                    cond = f"!({value})" if edges["0"] == nxt else value
                    code.append(f"  guard ({cond})")
                continue
            dst, rhs = op.split(" = ", 1)
            check(re.fullmatch(r"_\d+", dst), op)
            regs[dst] = assign(rhs, regs, code)
    check([regs[x] for x in ("_15", "_16", "_19", "_28", "_175")] ==
          ["out", "rows", "merge", "prescan", "pre"], "cut locals")
    code.append("  return (⟨w_15.out, w_15.rows, w_15.merge⟩, pre)")
    return code


def render(mir):
    predicates = decode(mir) | machines(mir)
    defs = []
    for k, expr in predicates.items():
        args = {"priority": " (names : List (List Nat))", "graph": " (pre : Nat)",
                "reverse": " (memberName : List Nat) (count : Nat)"}.get(k, "")
        defs.append(f"def {k} (i : Inputs){args} : Bool :=\n  {expr}\n")
    return "\n".join([
        "-- Generated by driver_pc_handoff.py from both overflow modes.",
        "import DriverPcHandoffInputs\n", "namespace DriverPcHandoff.Mir", "",
        *defs,
        "-- apply_section_order bb53, at the already sorted contribution group.",
        "def reverseGroup (i : Inputs) (name : List Nat) (members : List (Nat × Nat × Nat)) :",
        "    Option (List (Nat × Nat × Nat)) :=",
        "  if reverse i name members.length then some members.reverse else none",
        "",
        "-- MergePreparation::Deduplicated is variant zero (bb86-90).",
        "def reconcile (prep : Option Nat) : Bool := prep.any (· == 0)",
        "",
        "def split (zeroToBss coreScript : Bool) : Bool := zeroToBss && !coreScript",
        "",
        "/-- Normal trace to bin_finish bb213. The final Nat records the length",
        "passed by move to apply_call_graph, not a live Vec at the cut. -/",
        "def run {O R M : Type} (i : Inputs) (names : List (List Nat)) (c : Core O R M) :",
        "    Option (Core O R M × Nat) := do",
        *lower(mir),
        "",
        "theorem preparation : reconcile none = false ∧ reconcile (some 0) = true := by decide",
        "theorem splitOff (script : Bool) : split false script = false := by rfl",
        "theorem splitOn : split true false = true := by decide",
        "",
        "#print axioms preparation", "#print axioms splitOff", "#print axioms splitOn",
        "end DriverPcHandoff.Mir", "",
    ])


def controls(mir, expected):
    """Mutate MIR *behind* the digest gate. Reject or change the projection."""
    cases = [
        ("layout-bin-core", "bin::<false>", "bin::<true>"),
        ("layout-bin-core", "_154 = move _128;", "_154 = move _100;"),
        ("layout-bin-core", "[1: bb87, 0: bb98,", "[1: bb98, 0: bb87,"),
        ("layout-bin", "_175 = move _152;", "_175 = move _131;"),
        ("layout-bin", "_19 = move (_3.4:", "_19 = move (_3.5:"),
        ("layout-bin", "sort_small_data(copy _8,", "sort_small_data(copy _9,"),
        ("layout-bin-ordering", "::reverse(copy _76)", "::reverse(copy _78)"),
        ("layout-bin-ordering", "::Ok(move _24)", "::Ok(const true)"),
        ("layout-bin-ordering", "[0: bb97, otherwise: bb5]", "[0: bb5, otherwise: bb97]"),
        ("layout-bin-names", "[110: bb5, otherwise: bb1]", "[111: bb5, otherwise: bb1]"),
    ]
    for pkg, old, new in cases:
        saved = mir.src[pkg]
        check(old in saved, old)
        mir.src[pkg] = saved.replace(old, new)
        try:
            generated = render(mir)
        except ValueError:
            continue
        finally:
            mir.src[pkg] = saved
        check(generated != expected, "mutation escaped: " + old)
    print(f"{len(cases)} MIR controls passed")


def verify(directory, mode):
    mir = Mir(directory)
    generated = render(mir)
    digest = mir.digest()
    print(mode, digest, flush=True)
    catalog = tomllib.loads(Path(__file__).with_suffix(".toml").read_text())
    check(digest == catalog["pc-handoff"][mode], "MIR drift")
    check(generated == (HERE / "DriverPcHandoffOps.lean").read_text(), "projection drift")
    controls(mir, generated)
    out = directory / "proofs"
    out.mkdir(exist_ok=True)
    for mod in ["DriverPcHandoffInputs", "DriverPcHandoffOps", "DriverPcHandoff"]:
        subprocess.run(["lean", "-DwarningAsError=true", "-o", out / f"{mod}.olean", f"{mod}.lean"],
                       cwd=HERE, env=dict(os.environ, LEAN_PATH=str(out)), check=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--keep", type=Path, help="new directory for MIR and Lean objects")
    parser.add_argument("--replay", type=Path, help="explicitly reuse a previous --keep directory")
    opts = parser.parse_args()
    check(not (opts.keep and opts.replay), "choose keep or replay")
    subprocess.run([ROOT / "scripts/check-lean-version.sh"], check=True)
    subprocess.run(["rustc", "--version"], check=True)
    os.environ.pop("BALD_MIR_DIR", None)
    with tempfile.TemporaryDirectory() as tmp:
        for mode, flag in [("checked", "true"), ("unchecked", "false")]:
            directory = (opts.keep or opts.replay or Path(tmp)).resolve() / flag
            if not opts.replay:
                directory.mkdir(parents=True)
                os.environ.update(CARGO_PROFILE_DEV_OVERFLOW_CHECKS=flag,
                                  CARGO_PROFILE_DEV_DEBUG_ASSERTIONS=flag,
                                  CARGO_PROFILE_DEV_DEBUG="0", CARGO_INCREMENTAL="0")
                for pkg in PACKAGES:
                    emit_mir("bald-" + pkg, directory / (pkg + ".mir"))
            verify(directory, mode)


if __name__ == "__main__":
    main()
