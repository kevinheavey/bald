"""Shared helpers for reading Rust 1.100 MIR."""
import hashlib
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
