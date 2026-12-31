"""Check type-identity and slice-inference evidence against original sources.

The fixtures intentionally target the actual release APIs. These checks have
no part in selecting or generating a translation.
"""
from collections import Counter
import json
import re

import application


def both(levels):
    if [row["mir_opt_level"] for row in levels] != [0, 3]:
        raise ValueError("incomplete MIR optimization levels")
    for row in levels:
        application.check_bodies(row)


def forwarding(source, owner):
    """Accept only the inherited forwarding exports on these three clients."""
    parts = source.split(b'\n#[doc(hidden)]\npub mod __bald_dispatch {\n')
    if len(parts) != 2 or not parts[1].endswith(b"}\n"):
        raise ValueError("unexpected forwarding module")
    symbols = []
    for line in parts[1][:-2].splitlines():
        match = re.fullmatch(rb"pub use ::" + owner + rb"::__bald_dispatch::\{([A-Za-z_, ]+)\};", line)
        if not match:
            raise ValueError("unexpected forwarding origin")
        symbols.extend(match[1].split(b", "))
    expected = [b"AsMutText", b"TextView", b"ForwardClone", b"ForwardIterator",
                b"ForwardDoubleEndedIterator", b"ForwardWrite"]
    if sorted(symbols) != sorted(expected):
        raise ValueError("unexpected forwarding surface")
    return parts[0]


def check_parameters(path, name, unit, edits):
    data = json.loads((path / "identity.json").read_bytes())
    witnesses = [e for e in edits if e.get("rule") == "type identity"]
    parameters = [e["witness"] + "\t" + e["endpoint"] for e in witnesses]
    if (not parameters or len(set(parameters)) != len(parameters)
            or data != dict(unit=name, package_id=unit["package_id"], features=unit["features"],
                            source_sha256=unit["original_sha256"], parameters=sorted(parameters))):
        raise ValueError("type identity inventory does not match the selected dependency")
    levels, = [r["levels"] for r in witnesses if "levels" in r]
    both(levels)
    return witnesses


def check_provider(witnesses):
    if len(witnesses) != 30 or any(e["witness"] != "Any" for e in witnesses):
        raise ValueError("changed error provider")
    targets = [e["endpoint"] for e in witnesses]
    for key in ("::error::{impl#0}::new|0|E", "::error::{impl#0}::context|0|C"):
        if "anyhow|" + key not in targets:
            raise ValueError("missing imported error obligation")


def diagnostics(before, after, witnesses):
    """Replay every bound, preserving the complete implementation."""
    obligations = {
        "::{impl#0}::from_cause|0|impl": ("Any", "direct"),
        "::{impl#0}::invalid_input_cause|0|impl": ("Any", "forwarded"),
        "::caused_by|0|E": ("NotGeneric", "forwarded"),
        "::chain_has|0|E": ("NotGeneric", "direct"),
    }
    for prefix, index, origin in [("InternalErrorExt", 2, "forwarded"), ("{impl#7}", 1, "forwarded"),
                                  ("{impl#8}", 2, "direct")]:
        for method in ["internal_context", "with_internal_context"]:
            obligations[f"::{prefix}::{method}|{index}|C"] = ("Any", origin)
    found = {e["endpoint"]: (e["witness"], e["reason"]) for e in witnesses}
    if len(witnesses) != len(obligations) or found != {"bald_error|" + k: v for k, v in obligations.items()}:
        raise ValueError("different diagnostic parameters")
    syntax = {
        "impl": (b"impl std::error::Error + Send + Sync + 'static", b" + ::core::any::Any"),
        "C": (b"C", b": ::core::any::Any"),
        "E": (b"E: std::error::Error + 'static", b" + crate::__bald_identity::NotGeneric"),
    }
    sites = set()
    out = before
    for row in sorted(witnesses, key=lambda r: r["byte"], reverse=True):
        at = row["byte"]
        parameter = row["endpoint"].rsplit("|", 1)[1]
        original, addition = syntax[parameter]
        if (at in sites or type(at) is not int or at < 0 or row["file"] != "lib.rs"
                or row["parameter"] != parameter or not before.startswith(original, at)
                or row["addition"].encode() != addition):
            raise ValueError("unmatched diagnostic edit")
        sites.add(at)
        end = at + len(original)
        out = out[:end] + addition + out[end:]
    out += b"\nmod __bald_identity { pub use ::core::any::NotGeneric; }\n"
    if out != forwarding(after, b"bald_env"):
        raise ValueError("unexpected diagnostic implementation")


def metadata(before, after, edit):
    both(edit["levels"])
    expected = []
    source = before
    for key in (b"offset", b"index"):
        pattern = b"|" + key + b"| bytes.get(" + key + b").and_then("
        if before.count(pattern) != 1:
            raise ValueError("unexpected slice lookup")
        expected.append(dict(binding=key.decode(), byte=before.index(pattern) + len(key) + 1,
                             callback="and_then", file="lib.rs"))
        source = source.replace(pattern, pattern.replace(b"| bytes.", b": usize| bytes."))
    if sorted(edit["sites"], key=lambda s: s["byte"]) != expected:
        raise ValueError("different percent escape sites")
    if source != forwarding(after, b"bald_args_diagnostics"):
        raise ValueError("changed metadata parser")


def only(entry, expected):
    if Counter(e.get("rule") for e in entry["transformations"]) != Counter(expected):
        raise ValueError("unreviewed changes to the selected source")
