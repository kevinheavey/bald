#!/usr/bin/env python3
"""Check late ELF publication, output rollback and patch cache markers in Rust dev MIR."""

import argparse
from pathlib import Path
import re

from link_dispatch import body, digest, paths


def method(data, name, receiver):
    fn, = re.findall(r"^fn ([^\n]+>::" + re.escape(name) + r")\(" + receiver, data, re.M)
    return body(data, fn)


def load(directory):
    native, outcome, io, commit, store, fmt = [(directory / f"{name}.mir").read_text() for name in
        ("native-runtime", "link-outcome", "output-io", "fast-relink-commit", "input-cache-store", "input-cache-format")]
    return {
        "runtime": body(native, "run::{closure#16}"),
        "complete": body(outcome, "complete_link"),
        "rollback": body(outcome, "rollback_output_reporting"),
        "abandon": body(outcome, "disown_failed_commit"),
        "publish": method(io, "publish", "_1: &OutputTransaction"),
        "extend": method(io, "publish::{closure#3}", ""),
        "rename": method(io, "publish::{closure#2}", ""),
        "commit": method(io, "commit", "_1: OutputTransaction"),
        "undo": method(io, "rollback", "_1: OutputTransaction"),
        "phases": method(io, "roll_back", "_1: &mut OutputTransaction"),
        "remove": body(io, "remove_tracked_output"),
        "regular": body(io, "remove_tracked_output::{closure#0}"),
        "nullCommit": body(commit, "commit_null"),
        "openNull": body(commit, "commit_null::{closure#0}"),
        "prepareNull": method(commit, "prepare_null", "_1: Transaction"),
        "publishNull": method(commit, "publish", "_1: PreparedNull"),
        "patch": body(commit, "commit_patch"),
        "open": body(commit, "commit_patch::{closure#0}"),
        "prepare": method(commit, "prepare_patch", "_1: Transaction"),
        "seal": method(commit, "seal", "_1: ReadyToSeal"),
        "marker": method(commit, "seal_identity", "_1: ReadyToSeal"),
        "bestEffort": body(store, "disown_output_best_effort"),
        "disown": body(store, "disown_output"),
        "writeKey": body(store, "disown_output::{closure#1}"),
        **{k: method(fmt, k, "") for k in
           ("withdraw_strict_patch", "withdraw_rename_patch", "args_hash_patch", "rename_args_hash_patch",
            "output_identity_patch", "output_times_patch")},
    }


def iteration(g, header):
    # Project a single iterator step. Stop at its backedge, before the
    # next item. No iterator in these reviewed bodies nests another one.
    start = f"bb{header}"
    code = g.replace("    bb0: {", "    bb998: {", 1)
    code = re.sub(r"\b" + start + r"(?=[,;\]])", "bb999", code)
    return f"    bb0: {{\n        goto -> {start};\n    }}\n" + code + """
    bb999: {
        return;
    }
"""


def runtime(g):
    # bb276 constructs Err on a completion error. Otherwise bb281 sees
    # the commit Result with its payloads mapped on each arm.
    return sorted({word for completion, committed in (("0", "0"), ("0", "1"), ("1", "1"))
                   for word in paths(g, {
                       144: ("::from_residual(", "earlyError"),
                       264: ("::record_cached_dependencies(", "dependencies"),
                       273: (" = complete_link(", "complete"),
                       277: ("OutputTransaction::commit(", "commit"),
                       282: (" = rollback_output_reporting(", "rollback"),
                       285: (" = disown_failed_commit(", "abandon"),
                       287: ("::Err(move _475)", "failure"),
                       328: ("::finish::", "finish"),
                       352: ("::Ok(move _643)", "success"),
                       353: (" = rollback_output_reporting(", "rollback"),
                       355: (" = disown_failed_commit(", "abandon"),
                       367: ("::Err(move _609)", "failure"),
                       387: ("::Err(move _641)", "failure"),
                   }, {257: {"0": "linked", "1": "backendError"},
                       275: {"0": "ok", "1": "err"},
                       281: {"0": "accepted", "1": "refused"}},
                       {275: completion, 281: committed})})


def prepare(g):
    # bb19 assigns false to the shared field status. The code-root
    # writer is the sole remaining source of this status at bb20.
    outcomes = paths(g, {
        2: ("::withdraw_identity(", "withdraw"),
        4: ("::None", "failed"),
        9: ("write_repair_fields", "repairs"),
        11: ("write_patch_fields", "fields"),
        14: ("::is_none_or", "renameIfNeeded"),
        16: ("::reseal_notes", "checksum"),
        18: ("write_code_root", "codeRoot"),
        19: ("_12 = const false", "invalid"),
        21: ("::None", "failed"),
        22: ("::Some(", "ready"),
    }, {1: {"0": "noRoot", "otherwise": "hasRoot"},
        3: {"0": "err", "otherwise": "ok"},
        20: {"0": "badFields", "otherwise": "goodFields"}})
    return [w for w in outcomes if not ("invalid" in w and "goodFields" in w)]


def lower(g):
    return {
        "runtime": runtime(g["runtime"]),
        "complete": paths(g["complete"], {
            0: ("validate_recording(", "validate"),
            5: ("write_side_reports(", "reports"),
            14: ("write_dependency_file(", "dependency"),
            27: ("::Err(", "failure"),
            28: ("OutputTransaction::publish(", "publish"),
            61: ("notify_parent(", "notify"),
            69: ("::Ok(", "success"),
            **{i: ("::from_residual(", "failure") for i in (6, 11, 18, 33, 39, 66)}
        }, {17: {"0": "dependencyOk", "1": "dependencyError"}, 31: {"0": "ok", "1": "err"}}),
        "commit": paths(g["commit"], {
            0: ("OutputTransaction::publish(", "publish"),
            2: ("Box::<OutputTransaction>::new(", "retain"),
            3: ("::Err(", "failure"),
            5: ("take::<TransactionState>", "clear"),
            12: ("::Ok(", "success"),
        }, {1: {"0": "ok", "1": "err"}}),
        "publish": paths(g["publish"], {
            15: ("::Err(", "failure"), 16: ("::with::<Result", "install"),
            20: ("::from_residual(", "failure"), 22: ("::Ok(", "success"),
            33: ("::with::<()", "saveRetractions"), 34: ("::Ok(", "success"),
        }, {18: {"0": "ok", "1": "err"}}),
        "rename": paths(iteration(g["rename"], 4), {
            8: ("::take::<Vec", "takeRecords"), 17: ("::Err(", "failure"),
            22: (" = publish(", "swap"), 25: ("::unstage(", "unstage"),
            33: ("Vec::<DisplacedOutput>::push", "save"),
            28: ("Location::Staged", "restage"), 35: ("::Err(", "failure"), 39: ("::Ok(", "success"),
        }, {5: {"0": "done", "1": "item"}, 26: {"0": "ok", "1": "err"},
            27: {"1": "displaced", "0": "absent"}}),
        "record": paths(iteration(g["publish"], 27), {
            29: ("::call_once(", "record"), 31: ("::push(", "queueRetraction"),
        }, {}, {28: "1"}),
        "retract": paths(iteration(g["phases"], 8), {11: ("::call_once(", "retract")}, {}, {9: "1"}),
        "rollbackItem": paths(iteration(g["phases"], 19), {
            43: ("remove_tracked_output(", "remove"), 46: ("::push(", "report"),
        }, {44: {"0": "ok", "1": "err"}}, {20: "1", 23: "0"}),
        "rollback": paths(g["rollback"], {
            0: ("OutputTransaction::rollback(", "rollback"), 3: ("report_boundary_error", "report")
        }, {1: {"0": "ok", "1": "err"}}),
        "phases": paths(g["phases"], {
            1: ("take::<TransactionState>", "clear"), 5: ("::rev(", "retractReverse"),
            16: ("::rev(", "removeReverse"), 57: ("::rev(", "restoreReverse"),
            116: ("::Ok(", "success"), 125: ("::Err(", "failure"),
        }, {}),
        "remove": paths(g["remove"], {
            4: ("remove_if_same_file(", "removeWorking"), 7: ("entry_identity(", "identity"),
            22: ("remove_file::<", "removeOutput"),
        }, {0: {"1": "staged", "otherwise": "visible"},
            17: {"0": "same", "otherwise": "other"}, 21: {"0": "other", "otherwise": "regular"}}),
        "restore": paths(iteration(g["phases"], 60), {
            98: ("restore_absent(", "restore"),
        }, {64: {"0": "known", "otherwise": "unknown"},
            69: {"0": "same", "otherwise": "other"}, 83: {"0": "statFailed", "otherwise": "occupied"}},
            {61: "1"}),
        "nullCommit": paths(g["nullCommit"], {
            0: ("::open(", "openCache"), 1: ("::and_then", "prepareIfOpen"),
            4: ("touch_modified(", "touch"), 9: ("::from_residual(", "failure"),
            12: ("::publish(", "publish"), 16: ("::mark_null(", "mark"),
            17: ("::Ok(", "success"),
        }, {6: {"0": "ok", "1": "err"}, 8: {"0": "failed", "1": "ready"}}),
        "prepareNull": paths(g["prepareNull"], {
            1: ("write_repair_fields", "repairs"), 5: ("::is_none_or", "renameIfNeeded"),
            15: ("::reseal_notes", "checksum"), 16: ("::then_some", "test"),
        }, {2: {"0": "invalid"}, 6: {"0": "invalid"}, 10: {"0": "changed"},
            13: {"0": "changed", "otherwise": "unchanged"}}),
        "publishNull": paths(g["publishNull"], {
            1: ("patched_identity(", "identity"), 3: ("::output_identity_patch(", "writeMarker"),
            4: ("::write_header::<80>", "write"), 5: ("stat_output(", "stat"),
            7: ("::output_times_patch(", "times"), 8: ("::write_header::<16>", "write"),
        }, {0: {"0": "existing", "otherwise": "restored"}}),
        "patch": paths(g["patch"], {
            0: ("mark_fast_relink_committed(", "mark"),
            3: ("::open(", "openCache"), 4: ("::and_then", "prepareIfOpen"),
            6: ("settle_output_best_effort(", "settle"), 7: ("::seal(", "seal"),
        }, {5: {"0": "failed", "1": "ready"}}),
        "prepare": prepare(g["prepare"]),
        "sealPatch": paths(g["seal"], {
            0: ("patched_identity(", "identity"),
            3: ("_0 = const false", "failed"), 4: ("::seal_identity(", "writeMarker"),
        }, {1: {"0": "absent", "1": "present"}}),
        "marker": paths(g["marker"], {
            0: ("crash_point(", "crashPoint"), 1: ("output_identity_patch(", "identity"),
            4: ("::write_field(", "write"),
        }, {}),
        "abandon": paths(g["abandon"], {
            1: ("fast_relink_committed(", "check"),
            3: ("disown_output_best_effort(", "withdraw"),
        }, {2: {"0": "cold", "otherwise": "fast"}}),
        "disown": paths(g["disown"], {
            5: ("open_loaded_cache(", "openCache"),
            11: ("::withdraw_rename_patch(", "renameKey"),
            13: ("::withdraw_strict_patch(", "strictKey"),
            14: ("::map::<", "writeBoth"),
            16: ("::collect::<", "collect"),
        }, {4: {"0": "absent", "1": "loaded"}, 9: {"0": "ok", "1": "err"}}),
    }


TEMPLATES = {
    "output_times_patch": "f1ce8e9aa6531dad1a5ca7ab992d0cac966d4c117641299580862fecdcd01ddd",
    "output_identity_patch": "3ae9540b44174c19508543c78f27d006d8dec1da14cc743b8b8b337ba320e526",
    "publishNull": "eb946f8c6e6712f217d062d72e58dc75289b920f021d1333e862fbda6e33d85e",
    "prepareNull": "ac6865fd7924b25f5e116b1320409ad9928d711010781eb586e5f5dc9ba123f7",
    "openNull": "c215f1163b1530ebff229dfe1c65879e43fbd264c0a95d62bdbc64ea0e798eff",
    "nullCommit": "6daa7e7296921c2e3a0570c5dbde57f5e2edfda5eb498dc1e9644c92a7ee74ab",
    "runtime": "ca13ac3a2721d6d529f06cd1102ba4c03a1f898987c5b4fb6163956dbab707a9",
    "complete": "cc52247141a111f9afb19c1b4e2d0f129a8370d2bf27287cb90e93843872f11f",
    "rollback": "c8231ac08ee5962a20dde60b85f1cb46be2e619ca9fe2c011e183669fcf994ba",
    "abandon": "a1eab6b78d160fc41662867e535caf045317f63131e41aac53ce71c13f5649f3",
    "publish": "47e5fc39acbe7e60ef00da4450f6448b9ae589d60d6bd7b7c42a78754bc6c227",
    "extend": "86e4639ca8d7907063cfb2b822ea7c690127f97c2035c8e970990a2b90516e89",
    "rename": "551957b37b441c5802527cb7cfd8f92449de8af417091378f025b7538e5be8e9",
    "commit": "5f4bfb33d9750eff4f80a6f09aeedef24fc90954693fa2b0934d908cdab51e71",
    "undo": "2b0a1be1d4a9a7df6ec534dd2a5ba5af7c7814ab2a35be39a7203075c4eb5ebe",
    "phases": "5fee4ed419b2a604f3e12e1977f2e82c4d7b3740310d853521c7619b19649a44",
    "remove": "64d47c898e792004e4366675d776723b6d4b8adffbe494001162082124fd6deb",
    "regular": "86e30fbdcb1a2f236f6f537ce22d67645da4c88c120fd5f0ebda5bc22333100e",
    "patch": "33b715499efcf2feeaeaa0917bd9b9c39364a43d67fd0458b7902a6840a0fa7f",
    "open": "12782b9df29d797a7a4b1926218979faa472b542872534e2108d699b9326504a",
    "prepare": "57aad630c31469b0987a6d6c5307274b14cd88f8a87684d5e4626b0d1dcf811b",
    "seal": "c06558e3387b97cdf4f5da983aeedb5b7eeb8ba9b542286ae92ee78f7e30be94",
    "marker": "676b121f82de773173da8f50a897e940bcd8246d16badad861defa1c7e9ca711",
    "bestEffort": "b78c85973b043907e34ed93cd233fa6ac7572d1b46f6d7c370daf5300e11776a",
    "disown": "8c8e920068a8e581fff39d2ee116e4e91fcd6a06695a2810c96f2173babb4b3c",
    "writeKey": "7685c1507730087ecae5bd196b11175f2ef6f6fdfba6496855ae91f5a74412d7",
    "withdraw_strict_patch": "254fb4d8e8f42e3d8572753c8244c3f67e32f68e29425a0fe84f664953add0a1",
    "withdraw_rename_patch": "27d391ff952900352108849badb47d385923b47a732d23e3574676b5b4707f76",
    "args_hash_patch": "bf882310f38358dfca6419b1a7614d4882aa08768d7b6695d035f85d3022e8d1",
    "rename_args_hash_patch": "7895c609b5424334dcaab077c1c2537d20a0d4bc37988017f9c95006a1cd693b",
}


def review(graphs):
    for name, fingerprint in TEMPLATES.items():
        if digest(graphs[name]) != fingerprint:
            raise ValueError(f"{name}: unsupported transaction MIR")
    for name, call in {
        "extend": "::extend::<", "regular": "Metadata::is_file(", "undo": "OutputTransaction::roll_back(",
        "openNull": "::prepare_null(",
        "open": "::prepare_patch(", "bestEffort": " = disown_output(",
        "writeKey": " = bald_input_cache_io::write_all_at(",
    }.items():
        if call not in graphs[name]:
            raise ValueError(f"{name}: missing call {call}")


def keys(g):
    # Follow the actual two elements passed to Array::map. Constructing
    # patches in one order does not guarantee that they are written in it.
    assignments = dict(re.findall(r"(_\d+) = CacheHeader::withdraw_(rename|strict)_patch\(\)", g["disown"]))
    (array, first, second), = re.findall(r"(_\d+) = \[move (_\d+), move (_\d+)\]", g["disown"])
    if not re.search(r"::map::<[^\n]*>\(move " + array + ",", g["disown"]):
        raise ValueError("disown: expected eager mapping over both command keys")
    items = []
    for key in (assignments[first], assignments[second]):
        field = {"rename": "rename_args_hash_patch", "strict": "args_hash_patch"}[key]
        call = g[f"withdraw_{key}_patch"]
        value, = re.findall(r"::" + field + r"\(const (\d+)_u64\)", call)
        offset, = re.findall(r"CacheHeaderPatch::<8>::new::<(\d+)>", g[field])
        items.append(f"({offset}, {value})")
    return ", ".join(items)


def spans(g):
    items = []
    for field in ("output_identity_patch", "output_times_patch"):
        (size, offset), = re.findall(r"CacheHeaderPatch::<(\d+)>::new::<(\d+)>", g[field])
        items.append(f"({offset}, {size})")
    return ", ".join(items)


def controls(g, tables):
    changes = [
        ("runtime", "[0: bb283, 1: bb282,", "[0: bb282, 1: bb283,"),
        ("complete", "[0: bb19, 1: bb18,", "[0: bb18, 1: bb19,"),
        ("commit", "[1: bb2, 0: bb4,", "[1: bb4, 0: bb2,"),
        ("rename", "[0: bb44, 1: bb29,", "[0: bb29, 1: bb44,"),
        ("phases", "[0: bb95, otherwise: bb84]", "[0: bb84, otherwise: bb95]"),
        ("nullCommit", "[0: bb8, 1: bb9,", "[0: bb9, 1: bb8,"),
        ("publishNull", "[0: bb5, otherwise: bb1]", "[0: bb1, otherwise: bb5]"),
        ("output_identity_patch", "new::<120>", "new::<112>"),
        ("patch", "[1: bb6, 0: bb9,", "[1: bb9, 0: bb6,"),
        ("remove", "[0: bb18, otherwise: bb23]", "[0: bb23, otherwise: bb18]"),
        ("abandon", "[0: bb4, otherwise: bb3]", "[0: bb3, otherwise: bb4]"),
        ("disown", "[move _20, move _21]", "[move _21, move _20]"),
        ("withdraw_rename_patch", "const 0_u64", "const 1_u64"),
        ("args_hash_patch", "new::<32>", "new::<40>"),
    ]
    for name, old, new in changes:
        if g[name].count(old) != 1:
            raise ValueError(f"missing mutation {name} {old}")
        altered = dict(g, **{name: g[name].replace(old, new)})
        if lower(altered) == tables and keys(altered) == keys(g) and spans(altered) == spans(g):
            raise ValueError(f"missed {name} transaction change")
        try:
            review(altered)
        except ValueError:
            continue
        raise ValueError(f"accepted modified {name}")
    print(f"Checked {len(changes)} output and cache transaction MIR mutations")


def generate(tables, writes, ranges):
    events = sorted({e for rows in tables.values() for trace in rows for e in trace})
    out = ["-- Generated by link_transaction_mir.py, Rust 1.100.0 dev MIR.",
           "namespace LinkTransaction", "", "inductive Event where"]
    for i in range(0, len(events), 7):
        out.append("  | " + " | ".join(events[i:i+7]))
    out.extend(["  deriving DecidableEq, Repr", "", "abbrev Trace := List Event", "", "namespace Mir",
                "", f"def keys : List (Nat × Nat) := [{writes}]",
                "", f"def ranges : List (Nat × Nat) := [{ranges}]"])
    for name, words in tables.items():
        rows = ["[" + ", ".join("." + e for e in word) + "]" for word in words]
        out.append(f"\ndef {name} : List Trace :=\n  [" + ",\n   ".join(rows) + "]")
    out.extend(["", "end Mir", "end LinkTransaction", ""])
    return "\n".join(out)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    graphs = load(args.directory)
    review(graphs)
    tables = lower(graphs)
    controls(graphs, tables)
    target = Path(__file__).with_name("LinkTransactionMir.lean")
    generated = generate(tables, keys(graphs), spans(graphs))
    if args.write:
        target.write_text(generated)
    elif target.read_text() != generated:
        raise ValueError(f"stale {target}")


if __name__ == "__main__":
    main()
