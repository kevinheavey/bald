"""Extract ordered calls on the two mutable arguments of note_*.

Check all blocks of the iterator producers, consumers and closures. Slice
iteration, filter_map, filter, for_each, Option Try and UTF-8 string operations
have standard semantics. The index plus one of a slice element fits usize in
both modes. ASCII prefixes consume their byte length in characters. Project
out the unused enumeration index and keep every hash operand and push word.
"""
import re

from proof_mir import check


def blocks(mir, name, signature):
    matches = re.findall(r"^fn " + re.escape(name) + r"(\([^\n]+) \{\n(.*?)^\}", mir, re.M | re.S)
    check(len(matches) == 1 and matches[0][0] == signature, f"unexpected MIR signature for {name}")
    normal = re.findall(r"^    bb(\d+): \{\n(.*?)^    \}", matches[0][1], re.M | re.S)
    code = {int(i): " ".join(b.split()) for i, b in normal}
    check(len(code) == len(normal), f"duplicate block in {name}")
    return code


def take(code, i, pattern):
    block = code.pop(i, "")
    regex = re.escape(pattern).replace("TEXT", r'"([a-zA-Z=_-]+)"')
    match = re.fullmatch(regex, block)
    check(match, f"unexpected MIR at bb{i}, expected {pattern}, got {block}")
    return match.groups()


def call(code, i, operation, successor):
    return take(code, i, f"{operation} -> [return: bb{successor}, unwind continue];")


def switch(code, i, reg, no, yes):
    take(code, i, f"switchInt(move _{reg}) -> [0: bb{no}, otherwise: bb{yes}];")


ITER = "std::slice::Iter<'_, &str>"
SLICE = "core::slice::<impl [&str]>"
STR = "core::str::<impl str>"
NAMED = "{closure@crates/bald-args-script-files/src/symbols.rs:13:41: 13:53}"
ALT = "{closure@crates/bald-args-script-files/src/symbols.rs:17:58: 17:60}"
FILTER = "{closure@crates/bald-args-pe-gnu/src/switch.rs:82:24: 82:30}"
PUSH = "{closure@crates/bald-args-pe-gnu/src/switch.rs:82:64: 82:70}"


def ignore(mir):
    code = blocks(mir, "note_ignored", "(_1: &[&str], _2: &mut IgnoredArgs<'_>) -> ()")
    call(code, 0, f"_5 = {SLICE}::iter(copy _1)", 1)
    call(code, 1, f"_4 = <{ITER} as Iterator>::filter::<{FILTER}>(move _5, const ZeroSized: {FILTER})", 2)
    call(code, 2, f"_6 = {PUSH} {{ ignored: copy _2 }}; _3 = <Filter<{ITER}, {FILTER}> as Iterator>"
         f"::for_each::<{PUSH}>(move _4, move _6)", 3)
    take(code, 3, "return;")
    predicate = blocks(mir, "note_ignored::{closure#0}", f"(_1: &mut {FILTER}, _2: &&&str) -> bool")
    call(predicate, 0, "_3 = no_retag copy (*_2); _4 = no_retag copy (*_3); _0 = ignore_in_relink(copy _4)", 1)
    take(predicate, 1, "return;")
    push = blocks(mir, "note_ignored::{closure#1}", f"(_1: &mut {PUSH}, _2: &&str) -> ()")
    call(push, 0, "_3 = no_retag copy ((*_1).0: &mut bald_args_common::IgnoredArgs<'_>); "
         "_4 = no_retag copy (*_2); _0 = IgnoredArgs::<'_>::push(copy _3, copy _4)", 1)
    take(push, 1, "return;")
    tests = blocks(mir, "ignore_in_relink", "(_1: &str) -> bool")
    words = []
    for i, n, no in [(0, 6, 2), (2, 5, 3), (3, 4, 4), (4, 3, 1)]:
        words += call(tests, i, f"_{n} = <str as PartialEq>::eq(copy _1, const TEXT)", n + 2)
        switch(tests, n + 2, n, no, 9)
    take(tests, 1, "_2 = const false; goto -> bb10;")
    take(tests, 9, "_2 = const true; goto -> bb10;")
    switch(tests, 10, 2, 12, 11)
    take(tests, 11, "_0 = const true; goto -> bb13;")
    prefix, = call(tests, 12, f"_0 = {STR}::starts_with::<&str>(copy _1, const TEXT)", 13)
    take(tests, 13, "return;")
    check(not (code or push or predicate or tests), "extra note_ignored block")
    return words, prefix


def directories(mir):
    iterator = f"FilterMap<Enumerate<{ITER}>, {NAMED}>"
    code = blocks(mir, "note_directories", "(_1: &[&str], _2: &mut u64) -> ()")
    call(code, 0, "_4 = named(copy _1)", 1)
    call(code, 1, f"_3 = <{iterator} as IntoIterator>::into_iter(move _4)", 2)
    take(code, 2, "_5 = move _3; goto -> bb3;")
    call(code, 3, f"_7 = &mut _5; _6 = <{iterator} as Iterator>::next(copy _7)", 4)
    take(code, 4, "_8 = discriminant(_6); switchInt(move _8) -> [0: bb7, 1: bb6, otherwise: bb5];")
    take(code, 5, "unreachable;")
    call(code, 6, "_9 = copy (((_6 as Some).0: (usize, &str)).1: &str); _11 = copy (*_2); "
         "_10 = symbols_hash(move _11, copy _9, const false)", 8)
    take(code, 7, "return;")
    take(code, 8, "(*_2) = move _10; goto -> bb3;")
    named = blocks(mir, "named", f"(_1: &[&str]) -> {iterator}")
    call(named, 0, f"_3 = {SLICE}::iter(copy _1)", 1)
    call(named, 1, f"_2 = <{ITER} as Iterator>::enumerate(move _3)", 2)
    call(named, 2, f"_4 = {NAMED} {{ words: copy _1 }}; _0 = <Enumerate<{ITER}> as Iterator>"
         f"::filter_map::<(usize, &str), {NAMED}>(move _2, move _4)", 3)
    take(named, 3, "return;")
    alt = blocks(mir, "named::{closure#0}::{closure#0}", f"(_1: {ALT}) -> Option<&str>")
    call(alt, 0, f"_2 = no_retag copy (_1.0: &str); _0 = {STR}::strip_prefix::<char>(copy _2, const '-')", 1)
    take(alt, 1, "return;")
    check(not (code or named or alt), "extra note_directories block")


def names(mir, checked):
    code = blocks(mir, "named::{closure#0}", f"(_1: &mut {NAMED}, _2: (usize, &&str)) -> Option<(usize, &str)>")
    # Without the checked addition its temporary and continuation are absent.
    if not checked:
        def reindex(match):
            tag, number = match.groups()
            n = int(number)
            return tag + str(n + int(n >= (13 if tag == "_" else 8)))

        code = {i + int(i >= 8): re.sub(r"(_|bb)(\d+)\b", reindex, b) for i, b in code.items()}
    words = []
    for i, n, word, no in [(0, 7, 31, 2), (2, 6, 33, 3), (3, 5, 34, 1)]:
        init = "_3 = copy (_2.0: usize); _4 = copy (_2.1: &&str); " if i == 0 else ""
        words += call(code, i, init + f"_{word} = no_retag copy (*_4); "
                      f"_{n} = <str as PartialEq>::eq(copy _{word}, const TEXT)", n - 1)
        switch(code, n - 1, n, no, 7)
    owner = "_35 = no_retag copy ((*_1).0: &[&str]); "
    get = f"_11 = {SLICE}::get::<usize>(copy _35, move _12)"
    if checked:
        take(code, 7, owner + '_13 = AddWithOverflow(copy _3, const 1_usize); '
             'assert(!move (_13.1: bool), "attempt to compute `{} + {}`, which would overflow", '
             'copy _3, const 1_usize) -> [success: bb8, unwind continue];')
        call(code, 8, "_12 = move (_13.0: usize); " + get, 9)
    else:
        call(code, 7, owner + "_12 = Add(copy _3, const 1_usize); " + get, 9)
    for i, t, a, b, c, ok, bad in [(9, "&&str", 10, 11, 14, 12, 13),
                                 (19, "&str", 20, 21, 24, 21, 22),
                                 (23, "&str", 27, 28, 29, 25, 26)]:
        call(code, i, f"_{a} = <Option<{t}> as Try>::branch(move _{b})", i + 1)
        take(code, i + 1, f"_{c} = discriminant(_{a}); "
             f"switchInt(move _{c}) -> [0: bb{ok}, 1: bb{bad}, otherwise: bb11];")
        call(code, bad, "_0 = <Option<(usize, &str)> as FromResidual<Option<!>>>::"
             "from_residual(const Option::<!>::None)", 27)
    take(code, 11, "unreachable;")
    take(code, 12, "_15 = copy ((_10 as Continue).0: &&str); _9 = copy (*_15); _8 = (copy _3, move _9); "
         "_0 = Option::<(usize, &str)>::Some(move _8); goto -> bb27;")
    short, = call(code, 1, f"_32 = no_retag copy (*_4); _16 = {STR}::starts_with::<&str>(copy _32, const TEXT)", 14)
    switch(code, 14, 16, 16, 15)
    call(code, 15, "_36 = no_retag copy (*_4); _19 = std::ops::RangeFrom::<usize> { start: const 2_usize }; "
         "_18 = <str as Index<std::ops::RangeFrom<usize>>>::index(copy _36, move _19)", 17)
    check(len(short) == 2, "unexpected UTF-8 slice boundary")
    take(code, 17, "_17 = (copy _3, copy _18); _0 = Option::<(usize, &str)>::Some(move _17); goto -> bb27;")
    leader, = call(code, 16, f"_37 = no_retag copy (*_4); _22 = {STR}::strip_prefix::<&str>(copy _37, const TEXT)", 18)
    call(code, 18, f"_38 = no_retag copy (*_4); _23 = {ALT} {{ word: copy _38 }}; "
         f"_21 = Option::<&str>::or_else::<{ALT}>(move _22, move _23)", 19)
    long, = call(code, 21, "_25 = copy ((_20 as Continue).0: &str); "
                 f"_28 = {STR}::strip_prefix::<&str>(copy _25, const TEXT)", 23)
    take(code, 25, "_30 = copy ((_27 as Continue).0: &str); _26 = (copy _3, copy _30); "
         "_0 = Option::<(usize, &str)>::Some(move _26); goto -> bb27;")
    take(code, 27, "return;")
    check(not code, "extra named closure block")
    return words, short, leader, long


def extract(dirs, pe, checked):
    directories(dirs)
    separate, short, leader, long = names(dirs, checked)
    ignored, prefix = ignore(pe)

    def tests(words):
        return " || ".join(f'w == "{w}"' for w in words)

    return f'''import Std

namespace DriverParsedState

def separate (w : String) : Bool := {tests(separate)}

def joined (w : String) : Option String := do
  if w.startsWith "{short}" then some (w.drop 2).toString
  else
    let rest ← if w.startsWith "{leader}" then some (w.drop {len(leader)}).toString
               else if w.startsWith "-" then some (w.drop 1).toString else none
    if rest.startsWith "{long}" then some (rest.drop {len(long)}).toString else none

def dirWord (w : String) (next : Option String) := if separate w then next else joined w

def dirs : List String → List String
  | [] => []
  | w :: ws => (dirWord w ws.head?).toList ++ dirs ws

def ignoreWord (w : String) : Bool :=
  {tests(ignored)} ||
  w.startsWith "{prefix}"

def ignored (ws : List String) : List String := ws.filter ignoreWord

end DriverParsedState
'''


def controls(dirs, pe, checked):
    for name, old, new in [
        ("file instead of directory", "symbols_hash(move _11, copy _9, const false)",
         "symbols_hash(move _11, copy _9, const true)"),
        ("bypass relink filter", "_0 = ignore_in_relink(copy _4)", "_0 = const true"),
        ("directory loop exits early", "(*_2) = move _10;\n        goto -> bb3;",
         "(*_2) = move _10;\n        goto -> bb7;"),
    ]:
        check(dirs.count(old) + pe.count(old) == 1, f"ambiguous note mutation: {name}")
        try:
            extract(dirs.replace(old, new), pe.replace(old, new), checked)
        except ValueError:
            print("rejected", name)
        else:
            raise ValueError(f"accepted note mutation: {name}")
