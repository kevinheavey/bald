#!/usr/bin/env python3
"""Project normal Rust MIR paths into the ELF driver's dispatch events.

Require the reviewed instructions (including operands, closures and cleanups)
before interpreting call and switch sites. Keep ordinary error edges. Ignore
unwinding, abort, unreachable and infinite executions. Merge paths only at
the same block with the same projected history.
"""
import argparse
import hashlib
from pathlib import Path
import re


def body(mir, name):
    matches = re.findall(r"^fn " + re.escape(name) + r"\([^\n]*\) -> [^\n]+ \{\n(.*?)^\}", mir, re.M | re.S)
    if len(matches) != 1:
        raise ValueError(f"{name}: expected one function")
    return matches[0][matches[0].index("    bb0: {"):]


def digest(graph):
    # Closure source spans change when comments move.
    normalized = re.sub(r":\d+:\d+: \d+:\d+}", "}", " ".join(graph.split()))
    return hashlib.sha256(normalized.encode()).hexdigest()


def edges(block):
    term = block.splitlines()[-1].strip()
    if term in ("return;", "unreachable;"):
        return []
    if m := re.fullmatch(r"goto -> bb(\d+);", term):
        return [("", int(m[1]))]
    if term.startswith("switchInt("):
        return [(k, int(v)) for k, v in re.findall(r"(\d+|otherwise): bb(\d+)", term)]
    if m := re.search(r" -> \[(?:return|success): bb(\d+), unwind", term):
        return [("", int(m[1]))]
    raise ValueError(f"unknown normal terminator: {term}")


def paths(graph, sites, arms, forced=None, *, start=0, stop=()):
    # A site names an instruction and the event it contributes. An arm
    # contributes an event only when the corresponding edge is taken.
    blocks = {
        int(n): code.strip()
        for n, code in re.findall(r"^    bb(\d+): \{\n(.*?)^    \}", graph, re.M | re.S)
    }
    for idx, (text, _) in sites.items():
        if text not in blocks[idx]:
            raise ValueError(f"bb{idx}: expected {text}")
    for idx, choices in arms.items():
        if not set(choices).issubset(dict(edges(blocks[idx]))):
            raise ValueError(f"bb{idx}: missing branch")
    forced = forced or {}
    for idx, arm in forced.items():
        if arm not in dict(edges(blocks[idx])):
            raise ValueError(f"bb{idx}: missing forced branch")
    # Optional region boundaries include the event at each exit site.
    pending = [(start, ())]
    visited = set()
    returned = set()
    while pending:
        idx, word = pending.pop()
        if (idx, word) in visited:
            continue
        visited.add((idx, word))
        if len(word) > len(blocks):
            raise ValueError("unbounded event loop")
        if idx in sites:
            word += (sites[idx][1],)
        if idx in stop or blocks[idx].endswith("return;"):
            returned.add(word)
            continue
        for arm, target in edges(blocks[idx]):
            if idx in forced and arm != forced[idx]:
                continue
            event = arms.get(idx, {}).get(arm)
            pending.append((target, word + ((event,) if event else ())))
    if not returned:
        raise ValueError("no normal returns")
    return sorted(returned)


COMPLETE = ({
    90: ("::apply(", "lazy"),
    6: ("OutputTransaction::discard(", "discard"),
    26: ("::recover(", "recover"),
    19: ("::Some(move _33)", "success"),
    27: ("::None", "decline"),
    29: (" = run(", "replace"),
    32: ("::Some(move _50)", "success"),
    41: ("complete_fast_relink_mode(", "mode"),
    44: ("::recover(", "recover"),
    45: ("::None", "decline"),
    46: ("::and_then", "andThen"),
    47: ("::Some(move _72)", "propagate"),
}, {
    0: {"1": "hasLazy", "0": "noLazy"},
    4: {"0": "ok", "1": "err"},
    28: {"1": "hasReplace", "0": "noReplace"},
    30: {"0": "ok", "1": "err"},
    42: {"1": "some", "0": "none"},
})


MODE = ({
    4: (" = commit_null(", "commitNull"),
    12: ("::Some(move _26)", "success"),
    22: ("::None", "decline"),
    23: ("::Some(move _44)", "failure"),
    26: (" = patch_output_beside(", "patch"),
    27: ("::and_then", "publishOnOk"),
    30: ("OutputTransaction::discard(", "discard"),
    41: (" = commit_patch(", "commitPatch"),
    47: ("::Some(move _81)", "success"),
    53: ("::None", "decline"),
    80: ("::None", "decline"),
}, {
    0: {"0": "full", "1": "nullLink", "2": "patchLink"},
    5: {"0": "ok", "1": "err"},
    14: {"0": "other", "otherwise": "missing"},
    32: {"0": "ok", "1": "err"},
})


def residuals(*indices):
    return {i: ("::from_residual(", "failure") for i in indices}


OPTION = {"0": "none", "1": "some"}
INNER = ({
    28: ("FastRelinkCheck::PrecreatedPostPool", "precreated"),
    29: ("FastRelinkCheck::BootstrapPool", "bootstrap"),
    30: ("_0 = link_full_two_stage", "twoStage"),
    31: (" = fast_relink(", "fast"),
    33: ("_0 = move _48;", "propagate"),
    51: ("FastRelinkCheck::AlreadyCompleted", "completed"),
    **residuals(83, 92),
    99: ("_0 = Par::install", "singleStage"),
    103: ("::call_mut(", "singleStage"),
    104: ("_0 = Par::scope", "singleStage"),
}, {32: OPTION})


TWO_STAGE = ({
    21: ("::Err(copy _34)", "failure"),
    23: (" = fast_relink(", "fast"),
    30: ("_0 = move _43;", "propagate"),
    45: (" = fast_relink(", "fast"),
    52: ("_0 = move _74;", "propagate"),
    64: ("Par::install::<(Option<CompactArena", "expand"),
    76: (" = apply_expanded_scripts(", "scripts"),
    93: (" = append_implied_inputs(", "implied"),
    102: ("::Err(copy _165)", "failure"),
    123: ("_0 = Par::install", "expanded"),
    **residuals(9, 39, 63, 68, 73, 80, 97, 112, 119),
}, {25: OPTION, 46: OPTION})


FULL = ({
    **residuals(21, 26, 31, 39, 48, 55),
    22: (" = expand_inputs", "expand"),
    35: (" = apply_expanded_scripts(", "scripts"),
    44: (" = append_implied_inputs(", "implied"),
    57: ("_0 = Par::install", "expanded"),
    58: ("::call_once(", "expanded"),
}, {})


SIMPLE = {
    "outer": ("link", {14: (" = link_inner", "inner"), 15: ("::with_kind(", "classify"),
                        37: ("_0 = move _26;", "propagate")}),
    "fast": ("fast_relink", {2: ("::call(", "cached"), 3: ("Par::install", "cached"),
                             6: ("_0 = bald_elf_relink::complete(", "complete")}),
}

# Also review the callees used to label indirect calls through Fn* and pool wrappers.
CLOSURES = {
    "fast_relink::{closure#0}": "_0 = cached(",
    "link_inner::{closure#2}": "_0 = link_full",
    "link_inner::{closure#3}": "::call_mut(",
    "link_full::{closure#5}": "_0 = link_expanded(",
    "link_full_two_stage::{closure#2}": " = expand_inputs",
    "link_full_two_stage::{closure#5}": "_0 = link_expanded(",
}


def load(directory):
    fast, elf, driver = [(directory / f"{name}.mir").read_text() for name in
                         ("fast-relink", "elf-relink", "elf-driver")]
    promoted, = re.findall(r"^const complete_fast_relink_mode::promoted\[0\]: (.*?)^\}", fast, re.M | re.S)
    return {
        "mode": body(fast, "complete_fast_relink_mode"),
        "publish": body(fast, "complete_fast_relink_mode::{closure#1}"),
        "missing": promoted,
        "complete": body(elf, "complete"),
        "post": body(elf, "complete::{closure#0}"),
        "expanded": body(driver, "link_expanded"),
        "inner": body(driver, "link_inner"),
        "staged": body(driver, "link_full_two_stage"),
        "full": body(driver, "link_full"),
        **{name: body(driver, fn) for name, (fn, _) in SIMPLE.items()},
        **{fn: body(driver, fn) for fn in CLOSURES},
    }


def lower(g):
    for fn, snippet in CLOSURES.items():
        if snippet not in g[fn]:
            raise ValueError(f"missing {fn} handoff")
    if " = NotFound;" not in g["missing"]:
        raise ValueError("null error classification")
    # bb29 tests patched.is_err() and bb32 reads the discriminant of
    # that same Result. Enumerate each result once, excluding contradictions.
    mode = {w for failed in (False, True) for w in paths(g["mode"], *MODE, {
        29: "otherwise" if failed else "0", 32: str(int(failed))})}
    tables = {
        "mode": sorted(mode),
        "publish": paths(g["publish"], {0: ("OutputTransaction::publish(", "publish"),
                                        1: ("::map::<", "mapDirty")}, {}),
        "complete": paths(g["complete"], *COMPLETE),
        "post": paths(g["post"], {24: ("::context::<", "requireMap"), 28: (" = replay(", "replay"),
                                   **residuals(29, 32), 35: ("::Ok(const ())", "success")},
                      {21: {"0": "noMap", "1": "mapFile"}, 26: {"0": "ok", "1": "err"},
                       31: {"0": "ok", "1": "err"}}),
        "inner": paths(g["inner"], *INNER),
        "full": paths(g["full"], *FULL),
        "expanded": paths(g["expanded"], {
            0: (" = prepare_link_expanded(", "prepare"),
            4: ("_0 = finish_link_expanded(", "finish"),
            **residuals(5),
        }, {2: {"0": "ok", "1": "err"}}),
        **{name: paths(g[name], sites, {}) for name, (_, sites) in SIMPLE.items()},
    }
    # The same FastRelinkCheck parameter controls both pool tests.
    for route in ("precreated", "bootstrap", "completed"):
        a, b = route == "precreated", route == "bootstrap"
        tables[route] = paths(g["staged"], *TWO_STAGE, {
            15: "0" if a else "otherwise", 18: "otherwise" if a else "0",
            41: "1" if b else "otherwise", 44: "otherwise" if b else "0",
        })
    return dict(sorted(tables.items()))


TEMPLATES = {
    "mode": "7241394a90910fda9fb5422f67b6f45195051985cbfc88e20662edd4ccd65849",
    "publish": "1aae5769553d7e8a44bf2a054ce0caf986e74a9876930d31db6aab60d6f88130",
    "missing": "398355fc42823164df9ead22c3e95873ac338e370da069f00b6dfa5668b4f999",
    "complete": "33366504838ed59fe6545fd3ead735cbe62a3952f5c656eaf359333788ebe196",
    "post": "62fbf78fc22dba26fff0568a9a92e67088902c57a58c97b9ed0b3272f099b344",
    "inner": "0fafc0c2813259c46572092fd51301404afc747b0ec2c3681cbe469d9ff6b48c",
    "staged": "62580e19586b2489e95777108e33ea895c60d0a7e8d30f81d32ca90f00a918fa",
    "full": "6abedee4ba8212d45783a455069df48f80a4c9fcff3e08df879e1f1cefbd8176",
    "outer": "9946a4fd63cd42717e46d658098a5707745f23ebd8c026b12c9fcb137dd05a93",
    "fast": "0715caf50d6d9d663a6d8183c270c12ff8beb4862d3491cf9120929a646fca73",
    "expanded": "5d93941113a14c21e3f1f1e34bc9b7dc1310f1dff1eeb590216e117f041df223",
    "fast_relink::{closure#0}": "02252fbb7d1ec1467b6cab8dd319d4ea5f5c7ac2d5d9272ada515c242f203a3a",
    "link_inner::{closure#2}": "69186122469e67133292aefab7667277172e6274bde12e084d0faeb3964e024d",
    "link_inner::{closure#3}": "859bd4287a935e0d22af7ff60051e288492a9bc78962f468894188f104ecfbc1",
    "link_full::{closure#5}": "99a79a90b0af3f10e37b9267bb6c287a73a10dcf9e9134b720f9ab5156fdcd21",
    "link_full_two_stage::{closure#2}": "1d14e4db05001b251c251a46190e60a201ed62f6bfd835b58000ef54ab2f917a",
    "link_full_two_stage::{closure#5}": "1f6153788b5a16ebba393ac7596836d17da98139b1bbe8bee70d7197776be5fa",
}


def reviewed(graphs):
    for name, digest_value in TEMPLATES.items():
        if digest(graphs[name]) != digest_value:
            raise ValueError(f"{name}: unsupported MIR")


def check_controls(g, tables):
    # These edge edits must change an actual return trace even without
    # template validation. Additional operand edits test the template guard.
    edits = [
        ("mode", "[0: bb16, otherwise: bb15]", "[0: bb15, otherwise: bb16]"),
        ("mode", "[0: bb32, otherwise: bb30]", "[0: bb32, otherwise: bb32]"),
        ("complete", "[1: bb46, 0: bb43,", "[1: bb46, 0: bb45,"),
        ("complete", "[0: bb32, 1: bb31,", "[0: bb32, 1: bb32,"),
        ("inner", "[1: bb33, 0: bb34,", "[1: bb34, 0: bb33,"),
        ("staged", "[1: bb47, 0: bb53,", "[1: bb53, 0: bb47,"),
        ("expanded", "[0: bb4, 1: bb5,", "[0: bb5, 1: bb4,"),
    ]
    operands = [
        ("publish", "publish(copy _5, copy _6)", "publish(copy _6, copy _5)"),
        ("missing", " = NotFound;", " = PermissionDenied;"),
        ("complete", "discard(copy _7, copy _5)", "discard(copy _7, copy _6)"),
    ]
    for name, old, new in edits + operands:
        if g[name].count(old) != 1 or old == new:
            raise ValueError(f"invalid control {name}: {old}")
        changed = dict(g, **{name: g[name].replace(old, new)})
        if (name, old, new) in edits and lower(changed) == tables:
            raise ValueError(f"missed altered control flow in {name}: {old}")
        try:
            reviewed(changed)
        except ValueError:
            continue
        raise ValueError(f"accepted altered template {name}")
    print(f"Checked {len(edits)} changed dispatch graphs and rejected {len(operands)} operand changes")


def generate(tables):
    events = sorted({event for words in tables.values() for w in words for event in w})
    out = ["-- Generated by link_dispatch.py, Rust 1.100.0 dev MIR.",
           "namespace LinkDispatch", "", "inductive Event where"]
    for i in range(0, len(events), 7):
        out.append("  | " + " | ".join(events[i:i+7]))
    out.extend(["  deriving DecidableEq, Repr", "", "abbrev Trace := List Event", "", "namespace Mir"])
    for name, words in tables.items():
        rows = ["[" + ", ".join("." + e for e in word) + "]" for word in words]
        out.append(f"\ndef {name} : List Trace :=\n  [" + ",\n   ".join(rows) + "]")
    out.extend(["", "end Mir", "end LinkDispatch", ""])
    return "\n".join(out)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    graphs = load(args.directory)
    reviewed(graphs)
    tables = lower(graphs)
    check_controls(graphs, tables)
    target = Path(__file__).with_name("LinkDispatchMir.lean")
    generated = generate(tables)
    if args.write:
        target.write_text(generated)
    elif target.read_text() != generated:
        raise ValueError(f"stale {target}")


if __name__ == "__main__":
    main()
