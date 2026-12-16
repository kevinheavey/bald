"""Translate the provisional image's normal-return control flow for Lean."""
from pathlib import Path
import re
import subprocess
import tempfile

from link_dispatch import body, digest, edges, paths

HERE = Path(__file__).resolve().parent
WRITE = "write_and_publish"
WORKER = WRITE + "::{closure#0}"
PIN = {
    "stage": "da61e927d2420c86593ff160305ce7db52b2832cf9ae05de12e0bc5e86b06996",
    "drop": "cb9adb445a430f0a9b80a447403672489588f3bf273b77ad35965e5b70e35236",
    WRITE: "b81a4edf760dba9995471c41da68a6b3374c4426ad311ee5bb62090974bf333a",
    WORKER: "b3f63f5d91ec39e2d821e077799991aaec0963e19ce2a597cdbcf89f192b947c",
    WORKER + "::{closure#0}": "04369715d4449477baed2631c4e6ce5c8492fdd6fe3e4047909b15ac90213cf6",
    WRITE + "::{closure#1}": "092fdade984ff1c58c98c80af9eb1bdf57b205908d4a61162d3477a445769b04",
}


def reviewed(graphs):
    for name, pin in PIN.items():
        if digest(graphs[name]) != pin:
            raise ValueError(f"unreviewed image MIR in {name}")


def project(graphs):
    # Admission to this region requires successful staging. Follow the
    # pending bit from the constructor through drop. The branch at bb21
    # uses the same required flag as bb8.
    sites = {
        1: ("std::thread::scope::", [".spawn", ".write", ".join"]),
        2: ("::call_once(copy _6, const ())", [".write"]),
        3: ("State::stage_image(copy _3, copy _4)", [".stage"]),
        11: ("OutputTransaction::publish(copy _35, copy _2)", [".publish"]),
        15: ("State::publish_stage(copy _3, copy _4, const false)", [".cancel"]),
        17: ("::Err(move _23)", [".failure"]),
        20: ("State::publish_stage(copy _3, copy _4, move _26)", ["(if s.staged then .save else .cancel)"]),
        24: ("::Err(move _28)", [".failure"]),
        25: ("(_1.2: bool) = const false", [".clear"]),
        26: ("const bald_elf_replace_state::UNPUBLISHED",
             ["(if s.staged && s.saved then .stamp else .unpublished)"]),
        27: ("::Ok(move _30)", [".ok"]),
        28: ("drop(_1)", []),
        30: ("drop(_1)", []),
    }
    switches = {
        0: ("copy _5", "parallel"),
        7: ("move _15", "!written"),
        8: ("copy _13", "s.required"),
        10: ("move _17", "!s.staged"),
        13: ("move _19", "!s.published"),
        21: ("copy _13", "s.required"),
        22: ("copy _25", "s.saved"),
    }
    # Verify the scope's return pair, the worker and the revision filter.
    paths(graphs[WORKER], {
        0: ("::spawn::", "spawn"), 1: ("::call_once(move _6", "write"),
        2: ("::join(move _9)", "join"), 3: ("::unwrap_or(move _8, move _10)", "optional"),
        4: ("_0 = (move _5, move _7)", "result"),
    }, {})
    paths(graphs[WORKER + "::{closure#0}"], {0: ("State::stage_image(copy _2, copy _3)", "stage")}, {})
    paths(graphs[WRITE + "::{closure#1}"], {0: ("_0 = copy (*_3)", "saved")}, {})
    paths(graphs["stage"], {0: ("stage_for_patch(copy _1, copy _2, copy _3", "stage"),
                            5: ("pending: const true", "pending")}, {})
    drop = graphs["drop"]
    clean = paths(drop, {1: ("OutputTransaction::discard(copy _4, copy _5)", "discard")}, {}, {0: "0"})
    dirty = paths(drop, {1: ("OutputTransaction::discard(copy _4, copy _5)", "discard")}, {}, {0: "otherwise"})
    if clean != [()] or dirty != [("discard",)]:
        raise ValueError("unexpected drop protocol")
    blocks = {int(i): b.strip() for i, b in re.findall(
        r"^    bb(\d+): \{\n(.*?)^    \}", graphs[WRITE], re.M | re.S)}
    rows = ["def mir (s : Services) (parallel written : Bool) : List Event :="]
    emitted = {}

    def walk(i, pending):
        if (i, pending) in emitted:
            return emitted[i, pending]
        code = blocks[i]
        calls = []
        if i in sites:
            needle, calls = sites[i]
            if needle not in code:
                raise ValueError(f"unexpected operand at bb{i}")
        successors = dict(edges(code))
        if i in switches:
            operand, guard = switches[i]
            if f"switchInt({operand})" not in code or successors.keys() != {"0", "otherwise"}:
                raise ValueError(f"unexpected branch at bb{i}")
            yes = walk(successors["otherwise"], pending)
            no = walk(successors["0"], pending)
            result = f"if {guard} then {yes} else {no}"
        elif successors.keys() == {""}:
            result = walk(successors[""], pending and i != 25)
        elif code.endswith("return;"):
            result = "[]"
        else:
            raise ValueError(f"unexpected terminator at bb{i}")
        if i in (28, 30) and pending:
            calls = [".discard"]
        if calls or i in switches:
            name = f"bb{i}"
            expr = " :: ".join([*calls, result])
            rows.append(f"  let {name} : List Event := {expr}")
            result = name
        emitted[i, pending] = result
        return result

    entry = walk(0, True)
    rows.append(f"  {entry}")
    return "\n".join(rows)


def check(write=False):
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp) / "again.mir"
        subprocess.run(["cargo", "rustc", "--locked", "--lib", "-p", "bald-elf-replace-again",
                        "--", f"--emit=mir={path}"], check=True)
        mir = path.read_text()
    names = re.findall(r"^fn (<impl at crates/bald-elf-replace-again/src/publication.rs:[^(]+)\(", mir, re.M)
    graphs = {name.split(">::")[-1]: body(mir, name) for name in names}
    reviewed(graphs)
    code = project(graphs)
    for key, old, new in [
        (WRITE, "0: bb8, otherwise: bb15", "0: bb15, otherwise: bb8"),
        (WRITE, "0: bb23, otherwise: bb25", "0: bb25, otherwise: bb23"),
        (WRITE, "(_1.2: bool) = const false", "(_1.2: bool) = const true"),
        ("drop", "0: bb3, otherwise: bb1", "0: bb1, otherwise: bb3"),
        ("stage", "pending: const true", "pending: const false"),
        (WORKER, "_0 = (move _5, move _7)", "_0 = (move _7, move _5)"),
    ]:
        mutated = {**graphs, key: graphs[key].replace(old, new)}
        try:
            reviewed(mutated)
        except ValueError:
            pass
        else:
            raise ValueError(f"unnoticed change in {key}")
        try:
            if project(mutated) != code:
                continue
        except ValueError:
            continue
        raise ValueError(f"unchanged projection of {old}")
    target = HERE / "LinkMappedReplay.lean"
    before, rest = target.read_text().split("-- Begin provisional MIR\n")
    current, after = rest.split("\n-- End provisional MIR")
    if write:
        target.write_text(before + "-- Begin provisional MIR\n" + code + "\n-- End provisional MIR" + after)
    elif current != code:
        raise ValueError("stale mapped publication projection")
    print("Checked six provisional image MIR bodies and six branch or operand changes", flush=True)


if __name__ == "__main__":
    import sys
    check(sys.argv[1:] == ["--write"])
