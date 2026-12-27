"""Project record_members for a disabled recorder from bald-elf-archive-patch.

The Boolean is the result of CacheRecorder::is_enabled at the call. The
enabled arm may write the file slice and is outside this projection.
"""
import re

from proof_mir import check


def record(mir: str) -> str:
    """Check every operand and follow both normal successors of the cache test."""
    functions = re.findall(r"^fn record_members\(.*?^\}", mir, re.M | re.S)
    check(len(functions) == 1, "expected one record_members")
    header, *blocks = re.split(r"    bb(\d+): \{\n", functions[0][:-1])
    check(" ".join(header.split()) == (
        "fn record_members(_1: &Par, _2: &LinkStorage, _3: CacheRecorder<'_>, _4: &mut [&ObjectFile<'_>]) -> () { "
        "debug par => _1; debug storage => _2; debug cache => _3; debug files => _4; "
        "let mut _0: (); let mut _5: bool; let _6: ();"), "unexpected record_members arguments")
    code = {i: " ".join(body.split()) for i, body in zip(blocks[::2], blocks[1::2])}
    check(len(code) == 4 and len(blocks) == 8, "unexpected record_members blocks")

    def read(i, pattern):
        match = re.fullmatch(re.escape(pattern + " }").replace("NUM", r"(\d+)"), code.get(i, ""))
        check(match, f"unexpected record_members bb{i}")
        return match.groups()

    test, = read("0", "_5 = CacheRecorder::<'_>::is_enabled(copy _3) -> [return: bbNUM, unwind continue];")
    disabled, enabled = read(test, "switchInt(move _5) -> [0: bbNUM, otherwise: bbNUM];")
    read(disabled, "return;")
    done, = read(enabled, "_6 = record_enabled_members(copy _1, copy _2, copy _3, copy _4) "
                          "-> [return: bbNUM, unwind continue];")
    check(done == disabled, "record_members must rejoin the return block")

    return """namespace DriverEagerPopulation

def recordMembers {α : Type} (enabled : Bool) (files : List α) : Option (List α) :=
  if enabled then none else some files

theorem recordMembers_disabled {α : Type} (files : List α) :
    recordMembers false files = some files := rfl

theorem recordMembers_enabled {α : Type} (files : List α) :
    recordMembers true files = none := rfl

end DriverEagerPopulation
"""


def controls(mir: str) -> None:
    """Reject loss of the disabled fast path or a write on it."""
    record(mir)
    start = mir.index("fn record_members(")
    end = mir.index("\n}", start)
    body = mir[start:end]
    for old, new in (
        ("is_enabled(copy _3)", "captures_inputs(copy _3)"),
        ("0: bb3, otherwise: bb2", "0: bb2, otherwise: bb3"),
        ("copy _3, copy _4", "copy _3, copy _1"),
        ("return;", "(*_4)[0 of 1] = copy (*_4)[1 of 2]; return;"),
    ):
        check(body.count(old) == 1, f"stale record_members control: {old}")
        try:
            record(mir[:start] + body.replace(old, new) + mir[end:])
        except ValueError:
            continue
        raise ValueError(f"accepted changed record_members: {new}")
