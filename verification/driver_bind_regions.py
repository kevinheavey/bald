"""Normal serial resolve_mid_exclusions, for driver_bind_regions.sh.

The cut supplies owned, the numbering callback and other captures. The
projection observes walk_shard calls up to their arguments. It trusts
rustc, the MIR reader, normal returns (including the rest of the closure),
allocation and the standard sequential iterator, slice and collection laws.
HashTable.iter_mut visits its entries once in the supplied iteration order.
No parallel, panic, aliasing, diagnostics or finish claim. The word table
trace records the operands, assuming valid windows and normal key updates.
"""
from pathlib import Path as File
import re
import sys
import os
import subprocess

from proof_mir import ROOT, check, emit_mir


def function(mir, name):
    parts = re.findall(r"^fn " + re.escape(name) + r"\(.*?^\}", mir, re.M | re.S)
    check(len(parts) == 1, "unique " + name)
    return parts[0]


def location(body):
    return re.search(r"\{closure@[^}]+\}", body.splitlines()[0])[0]


def blocks(body):
    pairs = re.findall(r"^    bb(\d+): \{\n(.*?)^    \}", body, re.M | re.S)
    result = {n: " ".join(code.split()) for n, code in pairs}
    check(len(result) == len(pairs), "duplicate block")
    return result


class Path:
    """Whole basic blocks. @ unifies locals injectively along all arms.
    ~ elides type/diagnostic text, never locals or extra statements."""
    def __init__(self, body, args):
        self.visited = set()
        self.pc = "0"
        self.code = blocks(body)
        self.locals = {f"arg{i}": f"_{i}" for i in range(args+1)}

    def read(self, pattern):
        self.visited.add(self.pc)
        rx = ""
        new = set()
        for part in re.split(r"((?<!\w)@\w+|~|BB|NUM)", pattern):
            if part.startswith("@"):
                key = part[1:]
                if key in self.locals:
                    rx += re.escape(self.locals[key])
                elif key in new:
                    rx += f"(?P={key})"
                else:
                    rx += rf"(?P<{key}>_\d+)"
                    new.add(key)
            elif part == "~":
                rx += r"(?:(?!\b_\d+\b)[^;=])*?"
            elif part == "BB":
                rx += r"bb(\d+)"
            elif part == "NUM":
                rx += r"(\d+)"
            else:
                rx += re.escape(part)
        text = self.code[self.pc]
        m = re.fullmatch(rx, text)
        check(m, f"bb{self.pc} expected {pattern}\nfound {text}")
        self.locals.update(m.groupdict())
        check(len(set(self.locals.values())) == len(self.locals), f"aliased locals in bb{self.pc}")
        return [s for i, s in enumerate(m.groups(), 1) if i not in m.re.groupindex.values()]

    def no_reentry(self):
        """Normal continuation cannot re-enter an already projected block."""
        pending, seen = [self.pc], set()
        while pending:
            block = pending.pop()
            if block in seen:
                continue
            check(block not in self.visited, f"re-entry at bb{block}")
            seen.add(block)
            text = self.code[block].split(", unwind")[0]
            pending.extend(re.findall(r"\bbb(\d+)\b", text))

    def call(self, pattern):
        *args, self.pc = self.read(pattern + " -> [return: BB, unwind: BB];")[:-1]
        return args

    def assertion(self, pattern):
        *args, self.pc = self.read(pattern + " -> [success: BB, unwind: BB];")[:-1]
        return args

    def go(self, pattern=""):
        self.pc, = self.read((pattern + "; " if pattern else "") + "goto -> BB;")

    def next(self, tag):
        loop = self.pc
        self.call(f"@ref{tag} = &mut @it{tag}; @v{tag} = <~ as Iterator>::next(copy @ref{tag})")
        end, self.pc, bad = self.read(f"@d{tag} = discriminant(@v{tag}); switchInt(move @d{tag})"
                                      " -> [0: BB, 1: BB, otherwise: BB];")
        check(self.code[bad] == "unreachable;" and end != self.pc, "bad option branch")
        return loop, end


MAIN = "resolve_mid_exclusions"
NS = "bald_resolve_types::NSHARDS"
WORD = "bald_resolve_lazy_table::KEY_WORD"
SLICE = "bytemuck::core::slice::<impl "
TABLE = "hashbrown::table::HashTable<ShardEntry, ArenaAlloc>"


def start(mir):
    body = function(mir, MAIN)
    p = Path(body, 6)
    for name in ("serial", "owned", "def_sections", "keyed", "word_bases", "word_bits", "per_file",
                 "wrapped", "unkeyed", "distinct", "real_bindings", "definitions", "demangle", "lld_duplicates"):
        p.locals[name] = re.search(rf"debug {name} => (_\d+);", body)[1]
    p.locals["slots"] = re.findall(r"debug fg_out => (_\d+);", body)[-1]
    # The same serial predicate controls both maps. State between its
    # definition and the cut (including key ownership) is an input.
    test, = re.findall(r"(_\d+) = current_num_threads\(\) -> \[return: bb4,", body)
    check(p.code["4"].startswith(f"{p.locals['serial']} = Eq(move {test}, const 1_usize);"), "serial guard")
    number = location(function(mir, MAIN + "::{closure#4}"))
    p.pc, = [i for i, b in p.code.items() if f"= {number} {{" in b]
    _, p.pc = p.read("@dr = &@distinct; @pr = &@per_file; @wr = &@wrapped; @ur = &@unkeyed; "
                     "@number = " + number + " { seen: copy @seen, distinct: move @dr, storage: copy _2, "
                     "per_file: move @pr, wrapped: move @wr, unkeyed: move @ur, files: copy _3 }; "
                     "switchInt(copy @serial) -> [0: BB, otherwise: BB];")
    p.call("@oflag = const false; @own = move @owned; @oi = <~ as IntoIterator>::into_iter(move @own)")
    p.call("@oe = <~ as Iterator>::enumerate(move @oi)")
    p.call("@on = <~ as Iterator>::map::<~, " + number + ">(move @oe, copy @number)")
    p.call("@ns = <~ as Iterator>::collect::<~>(move @on)")
    p.go("@nflag = const true")
    n, = p.call("@bases = [const 0_u32; NUM]; @nr = &@ns; @slice = <Vec<~> as Deref>::deref(copy @nr)")
    p.call("@br = &mut @bases; @bs = copy @br as &mut [u32] (PointerCoercion(Unsize, Implicit)); "
           f"@out = global_bases::<{TABLE}>(copy @slice, move @bs)")
    p.call('@msg = const "global-symbol count exceeds u32"; @count = Option::<u32>::expect(move @out, move @msg)')
    p.pc, join, bad = p.read("@total = move @count as usize (IntToInt); @kr = &@keyed; @kd = discriminant((*@kr)); "
                             "switchInt(move @kd) -> [1: BB, 0: BB, otherwise: BB];")
    check(p.code[bad] == "unreachable;", "keyed discriminant")
    windows(p, join, n)
    return p, n


def windows(p, join, n):
    p.call("@key = &(((*@kr) as Some).0: ~); @ranges = no_retag copy ((*@key).0: &[usize]); "
           f"@windows = {SLICE}[usize]>::windows(copy @ranges, const 2_usize)")
    p.call("@enum = <~ as Iterator>::enumerate(move @windows)")
    p.call("@begin = <~ as IntoIterator>::into_iter(move @enum)")
    p.go("@itK = move @begin")
    loop, end = p.next("K")
    check(end == join, "keyed join")
    prefix = ("@shard = copy (((@vK as Some).0: (usize, &[usize])).0: usize); "
              "@pair = copy (((@vK as Some).0: (usize, &[usize])).1: &[usize]); ")
    for i in range(2):
        p.assertion(prefix + f"@i{i} = const {i}_usize; @len{i} = PtrMetadata(copy @pair); "
                    f'@lt{i} = Lt(copy @i{i}, copy @len{i}); assert(move @lt{i}, "~", move @len{i}, copy @i{i})')
        p.assertion(f"@item{i} = copy (*@pair)[@i{i}]; @zero{i} = Eq(const {WORD}, const 0_usize); "
                    f'assert(!move @zero{i}, "~", copy @item{i})')
        prefix = f"@w{i} = Div(move @item{i}, const {WORD}); "
    p.call(prefix + "@range = std::ops::Range::<usize> { start: move @w0, end: move @w1 }; @wb = &mut @word_bases; "
           "@words = <Vec<u32> as IndexMut<std::ops::Range<usize>>>::index_mut(move @wb, copy @range)")
    p.assertion(f'@empty = Eq(const {NS}, const 0_usize); assert(!move @empty, "~", copy @shard)')
    p.assertion(f"@mod = Rem(copy @shard, const {NS}); @valid = Lt(copy @mod, const {n}_usize); "
                f'assert(move @valid, "~", const {n}_usize, copy @mod)')
    p.call("@kb = copy @bases[@mod]; @rebased = rebase_keys(copy @words, move @kb)")
    p.go()
    check(p.pc == loop, "key back edge")
    p.pc = join


def arrays(p, checked):
    p.assertion("@wr0 = &@word_bases; @wr1 = &@word_bits; @refs = (move @wr0, move @wr1); "
                "@basesRef = copy (@refs.0: ~); @bitsRef = copy (@refs.1: ~); "
                '@div0 = Eq(const 64_usize, const 0_usize); assert(!move @div0, "~", copy @total)')
    div = "@more = Div(copy @total, const 64_usize); "
    if checked:
        p.assertion(div + '@a = AddWithOverflow(copy @total, copy @more); assert(!move (@a.1: bool), "~", '
                    "copy @total, move @more)")
        p.assertion("@size = move (@a.0: usize); @b = AddWithOverflow(copy @size, const 4096_usize); "
                    'assert(!move (@b.1: bool), "~", move @size, const 4096_usize)')
        prefix = "@cap = move (@b.0: usize); "
    else:
        prefix = div + "@size = Add(copy @total, move @more); @cap = Add(move @size, const 4096_usize); "
    p.call(prefix + "@globals = Vec::<~Global<'_>>::with_capacity(move @cap)")
    p.call(f"@gf = const true; @regionsG = Vec::<~>::with_capacity(const {NS})")
    p.call("@rfG = const true; @gr = &mut @globals; @spare = Vec::<~Global<'_>>::spare_capacity_mut(move @gr)")
    p.call("@to = RangeTo::<usize> { end: copy @total }; @initial = <~ as IndexMut<RangeTo<usize>>>::index_mut"
           "(copy @spare, move @to)")
    split(p, "G", "@restG = copy @initial; ")
    off, p.pc = p.read("switchInt(copy @def_sections) -> [0: BB, otherwise: BB];")
    p.go("@len = copy @total")
    join, p.pc = p.pc, off
    p.go("@len = const 0_usize")
    check(join == p.pc, "sections length")
    zero, = p.call("@sections = std::vec::from_elem::<u32>(const NUM_u32, move @len)")
    p.call(f"@sf = const true; @regionsS = Vec::<&mut [u32]>::with_capacity(const {NS})")
    p.call("@rfS = const true; @sr = &mut @sections; @restS = Vec::<u32>::as_mut_slice(move @sr)")
    split(p, "S", "")
    return zero


def split(p, tag, prefix):
    # Match the cursors independently. Both must read the very same ns.
    def t(s):
        return s.replace("$", tag)
    p.call(prefix + t("@refNs$ = &@ns; @rows$ = <~ as IntoIterator>::into_iter(move @refNs$)"))
    p.go(t("@it$ = move @rows$"))
    loop, end = p.next(tag)
    counts = t("@left$ = no_retag copy ((@v$ as Some).0: ~); @a$ = &((*@left$).0: u32); "
               "@right$ = no_retag copy ((@v$ as Some).0: ~); @b$ = &((*@right$).1: u32); ")
    take = t("@mut$ = &mut @rest$; @old$ = std::mem::take::<~>(copy @mut$)")
    add = t("@sum$ = <&u32 as Add>::add(copy @a$, copy @b$)")
    cast = t("@width$ = move @sum$ as usize (IntToInt)")
    if tag == "G":
        p.call(counts + take)
        p.call(add)
        length = cast + "; "
    else:
        p.call(counts + "@r = &(*@restS); @emptyS = " + SLICE + "[u32]>::is_empty(move @r)")
        full, p.pc = p.read("switchInt(move @emptyS) -> [0: BB, otherwise: BB];")
        p.go("@widthS = const 0_usize")
        joint, p.pc = p.pc, full
        p.call(add)
        p.go(cast)
        check(p.pc == joint, "section split length")
        p.call(take)
        length = "@amount = copy @widthS; "
    p.call(length + t("@pair$ = " + SLICE + "[~]>::split_at_mut(copy @old$, move ") +
           ("@widthG)" if tag == "G" else "@amount)"))
    p.call(t("@region$ = move (@pair$.0: ~); @tail$ = move (@pair$.1: ~); @dst$ = &mut @regions$; "
             "@push$ = Vec::<~>::push(move @dst$, copy @region$)"))
    p.go(t("@rest$ = copy @tail$"))
    check(p.pc == loop, "split back edge")
    p.pc = end


def dispatch(p, resolve):
    p.call("@inputs = Inputs::<'_, '_> { files: copy _3, discarded: copy _4, policy: copy @definitions }; "
           "@pr2 = &@per_file; @a1 = <Vec<(&[Occ], &[u32; 17])> as Deref>::deref(copy @pr2)")
    p.call("@wr2 = &@wrapped; @a2 = <Vec<~> as Deref>::deref(copy @wr2)")
    for i, ref in enumerate(["basesRef", "bitsRef", "slots"], 3):
        p.call(f"@a{i} = <Vec<~> as Deref>::deref(copy @{ref})")
    p.call("@names = Names::<'_, '_> { files: copy _3, per_file: copy @a1, wrapped: copy @a2, word_bases: copy @a3, "
           "word_bits: copy @a4, slots: copy @a5 }; @new = Vec::<~>::new()")
    p.call("@clashed = bald_par::Mutex::<~>::new(move @new)")
    names = ["bases", "names", "lld_duplicates", "inputs", "real_bindings", "demangle", "clashed"]
    refs = "".join(f"@capture{i} = &@{k}; " for i, k in enumerate(names))
    fields = ", ".join(f"{k}: move @capture{i}" for i, k in enumerate(names))
    p.call("@cf = const true; " + refs + "@resolve = " + resolve + " { " + fields + " }; "
           "@nflag = const false; @src = move @ns; @items = <~ as IntoIterator>::into_iter(move @src)")
    p.call("@rfG = const false; @globalsOut = move @regionsG; @zipG = <~ as Iterator>::zip::<~>(move @items, move @globalsOut)")
    p.call("@rfS = const false; @sectionsOut = move @regionsS; @zipS = <~ as Iterator>::zip::<~>(move @zipG, move @sectionsOut)")
    p.call("@indexed = <~ as Iterator>::enumerate(move @zipS)")
    p.call("@work = <~ as Iterator>::collect::<~>(move @indexed)")
    _, p.pc = p.read("switchInt(copy @serial) -> [0: BB, otherwise: BB];")
    p.call("@workIter = <~ as IntoIterator>::into_iter(copy @work)")
    p.call("@mapped = <~ as Iterator>::map::<~, " + resolve + ">(move @workIter, copy @resolve)")
    p.call("@shardOut = <~ as Iterator>::collect::<~>(move @mapped)")


def action(body, n):
    p = Path(body, 2)
    flags = "".join(f"_{i} = const false; " for i in [87, 86, 82, 81, 80, 85, 84, 83])
    p.assertion(flags + "_3 = copy (_2.0: usize); _87 = const true; "
                "_4 = move ((((_2.1: ~).0: ~).0: ~).2: ~); _5 = move (((_2.1: ~).0: ~).1: ~); "
                "_6 = move ((_2.1: ~).1: &mut [u32]); "
                f'_8 = Lt(copy _3, const {n}_usize); assert(move _8, "~", const {n}_usize, copy _3)')
    p.call(f"_71 = no_retag copy ((*_1).0: &[u32; {n}]); _7 = copy (*_71)[_3]; _11 = &mut _4; "
           "_10 = hashbrown::table::HashTable::<ShardEntry, ArenaAlloc>::iter_mut(move _11)")
    p.call("_9 = <~ as IntoIterator>::into_iter(move _10)")
    p.go("@itE = move _9")
    loop, end = p.next("E")
    p.call("_16 = move ((@vE as Some).0: ~); _17 = ShardEntry::rebase(copy _16, copy _7)")
    p.go()
    check(p.pc == loop, "entry back edge")
    p.pc = end
    p.call("_72 = no_retag copy ((*_1).1: ~); _19 = copy (*_72); _73 = no_retag copy ((*_1).2: &bool); "
           "_20 = copy (*_73); _21 = prefetch_ahead()")
    p.call("_18 = Region::<'_, '_, EXCLUDE>::new(move _19, copy _3, copy _7, move _20, copy _5, move _21)")
    p.call("_86 = const true; _22 = <ShardNotes as Default>::default()")
    p.call("_84 = const true; _85 = const true; _74 = no_retag copy ((*_1).3: ~); _75 = no_retag copy ((*_1).1: ~); "
           "_24 = copy (*_75); _76 = no_retag copy ((*_1).4: ~); _77 = no_retag copy ((*_1).5: &bool); "
           "_25 = copy (*_77); _26 = Option::<~>::None; _27 = Vec::<ResolveError>::new()")
    p.call("_28 = Vec::<DefinedTwice>::new()")
    p.call("_83 = const true; _23 = Clashes::<'_, '_> { inputs: copy _74, names: move _24, shard: copy _3, "
           "real_bindings: copy _76, demangle: move _25, unique_sources: move _26, errors: move _27, places: move _28 }; "
           "_78 = no_retag copy ((*_1).3: ~); _30 = &mut _18; _31 = &mut _22; _32 = &mut _23; "
           "_29 = walk_shard::<'_, Region<'_, '_, EXCLUDE>, Clashes<'_, '_>>(copy _78, copy _30, copy _6, copy _31, copy _32)")

    p.no_reentry()

def project(mir, checked):
    p, n = start(mir)
    zero = arrays(p, checked)
    closure = function(mir, MAIN + "::{closure#5}")
    dispatch(p, location(closure))
    p.no_reentry()
    action(closure, n)
    check(mir.count(" = walk_shard::") == 1, "another walk site")
    for crate, line in (
        ("input-types", f"pub const NAME_SHARDS: usize = {n};"),
        ("resolve-types", "pub const NSHARDS: usize = bald_input_types::NAME_SHARDS;"),
        ("resolve-lazy-table", "pub const KEY_WORD: usize = bald_resolve_names::KEY_WORD;"),
        ("resolve-names", "pub const KEY_WORD: usize = 64;"),
    ):
        check(line in (ROOT / f"crates/bald-{crate}/src/lib.rs").read_text().splitlines(), line)
    # The verified iterator loops translate to structural recursion.
    # Infallible u32 widths are used only below the checked prefix bound.
    # G is an arbitrary token for each uninitialized slot, never its value.
    cap = "n + n / 64 + 4096"
    if not checked:
        cap = "((n + n / 64) % 2^64 + 4096) % 2^64"
    add = "LinkReference.Keys.add h" if checked else "lift,LinkReference.Keys.wrap h"
    room = "omega" if checked else ("rw [Nat.mod_eq_of_lt (show n + n / 64 < 2^64 by omega), "
                                      "Nat.mod_eq_of_lt (by omega)]\n  omega")
    return """import LinkKeyBases

open Aeneas Aeneas.Std Result LinkReference.Keys KeyNumbers.bald_resolve_names
namespace DriverBindRegions

abbrev Row := Counts (List ShardEntry)
abbrev RegionWork (G : Type) := ((Row × List G) × List Std.U32) × Nat

def number {A : Type} (owned : List A) (f : Nat → A → Row) :=
  owned.zipIdx.map fun x => f x.2 x.1

def initial : Bases := .from (List.replicate SHARDS 0#u32) (by simp; scalar_tac)
def reserve (n : Nat) := SPACE

def keyCalls (ranges : List Nat) (bs : List Std.U32) :=
  ((ranges.zip (ranges.drop 1)).zipIdx).map fun x =>
    (x.1.1 / 64, x.1.2 / 64, bs[x.2 % SHARDS]?)

def split {A : Type} (sections : Bool) : List Row → List A → Option (List (List A))
  | [], _ => some []
  | r :: rs, rest => do
    let len := if sections && rest.isEmpty then 0 else r.1.val + r.2.1.val
    guard (len ≤ rest.length)
    let tail ← split sections rs (rest.drop len)
    pure (rest.take len :: tail)

def work {G : Type} (rs : List Row) (gs : List (List G)) (ss : List (List Std.U32)) :=
  ((rs.zip gs).zip ss).zipIdx

structure Walk (G : Type) where
  shard : Nat
  base : Std.U32
  globals : List G
  sections : List Std.U32
  entries : List ShardEntry

def entryCall (b : Std.U32) (e : ShardEntry) : Option ShardEntry :=
  match (ShardEntry.impl.rebase e b).match with
  | .ok row => some row
  | _ => none

theorem addEntry (e : ShardEntry) (b id : Std.U32)
    (h : e.global_index.val + b.val = id.val) :
    ShardEntry.impl.rebase e b = ok {e with global_index := id} := by
  simp [ShardEntry.impl.rebase,ADDENTRY]

theorem roomFor {n : Nat} (fit : n < 2^32) : n ≤ reserve n := by
  unfold reserve
  ROOM

def resolveShard {G : Type} (bs : List Std.U32) (w : RegionWork G) : Option (Walk G) := do
  let b ← bs[w.2]?
  let entries ← w.1.1.1.2.2.mapM (entryCall b)
  pure ⟨w.2, b, w.1.1.2, w.1.2, entries⟩

structure Trace (G : Type) where
  total : Std.U32
  bases : Bases
  keys : List (Nat × Nat × Option Std.U32)
  calls : List (Walk G)

def resolveMid {G : Type} (ns : Slice Row) (ranges : List Nat) (enabled : Bool)
    (allocate : Nat → Option (List G)) : Option (Trace G) := do
  let .ok (some count, bs) := (KeyPrefix.global_bases ns initial).match | none
  let keys := keyCalls ranges bs.val
  let spare ← allocate (reserve count.val)
  guard (count.val ≤ spare.length)
  let gs ← split false ns.val (spare.take count.val)
  let secs := List.replicate (if enabled then count.val else 0) ZERO#u32
  let ss ← split true ns.val secs
  let calls ← (work ns.val gs ss).mapM (resolveShard bs.val)
  pure ⟨count,bs,keys,calls⟩

end DriverBindRegions
""".replace("SHARDS", n).replace("SPACE", cap).replace("ZERO", zero).replace("ADDENTRY", add).replace("ROOM", room)


def controls(mir, checked):
    body = function(mir, MAIN)
    act = function(mir, MAIN + "::{closure#5}")
    p, _ = start(mir)
    arrays(p, checked)
    dispatch(p, location(act))
    r = p.locals
    branch = re.findall(r"switchInt\(copy " + r["serial"] + r"\) -> \[0: bb(\d+), otherwise: bb(\d+)\]", body)
    check(len(branch) == 2, "serial branch sites")
    changes = []
    for a, b in branch:
        changes.append((body, f"0: bb{a}, otherwise: bb{b}", f"0: bb{b}, otherwise: bb{a}"))
    for tag in ("G", "S"):
        changes.extend([
            (body, f"{r['right'+tag]}).1: u32", f"{r['right'+tag]}).0: u32"),
            (body, f"{r['rest'+tag]} = copy {r['tail'+tag]}", f"{r['rest'+tag]} = copy {r['region'+tag]}"),
            (body, f"move {r['dst'+tag]}, copy {r['region'+tag]}", f"move {r['dst'+tag]}, copy {r['tail'+tag]}"),
        ])
    changes.extend([
        (body, f"{r['regionsS']};\n        {r['zipS']}", f"{r['regionsG']};\n        {r['zipS']}"),
        (body, f"{r['len']} = copy {r['total']};", f"{r['len']} = const 0_usize;"),
        (body, f"{r['bases']}[{r['mod']}]", f"{r['bases']}[{r['shard']}]"),
        (body, f"move {r['workIter']}, copy {r['resolve']}", f"move {r['workIter']}, copy {r['number']}"),
        (body, f"{r['refNsS']} = &{r['ns']};", f"{r['refNsS']} = &{r['bases']};"),
        (act, "(*_71)[_3]", "(*_71)[0 of 1]"),
        (act, "ShardEntry::rebase(copy _16, copy _7)", "ShardEntry::rebase(copy _16, const 0_u32)"),
        (act, "copy _3, copy _7, move _20", "copy _3, const 0_u32, move _20"),
        (act, "shard: copy _3", "shard: const 0_usize"),
        (act, "copy _30, copy _6, copy _31", "copy _30, copy _5, copy _31"),
        (act, "goto -> bb4;\n    }\n\n    bb62", "goto -> bb8;\n    }\n\n    bb62"),
    ])
    for part, old, new in changes:
        check(part.count(old) == 1, "stale mutation " + old)
        try:
            project(mir.replace(part, part.replace(old, new)), checked)
        except ValueError:
            continue
        raise ValueError("accepted " + new)
    print(f"{len(changes)} operand and control mutations rejected")
    init = f"from_elem::<u32>(const 0_u32, move {r['len']})"
    check(body.count(init) == 1, "stale section initializer")
    return project(mir.replace(body, body.replace(init, init.replace("0_u32", "1_u32"))), checked)


def scalar_prefix(src, out):
    """Prove the wrapping prefix increment and rebase using the Charon output.
    The shared checked proofs also import unrelated bitmap rank computations.
    Select only their scalar prerequisites for this slice.
    """
    def proof(module, declaration):
        text = (src / (module + ".lean")).read_text()
        i = text.index("\n" + declaration + " ") + 1
        return text[i:text.index("\n\n", i)] + "\n\n"

    scalar = """import KeyNumbers

open Aeneas Aeneas.Std Result KeyNumbers
open KeyNumbers.bald_resolve_shard_state KeyNumbers.bald_input_types
namespace LinkReference.Keys

"""
    for module, declarations in [
        ("LinkKeyRank", ["theorem returned"]),
        ("LinkKeyNumbering", ["def narrow", "theorem narrow_val", "theorem following"]),
        ("LinkKeyRebase", ["def rebase", "theorem add"]),
    ]:
        for declaration in declarations:
            scalar += proof(module, declaration)
    scalar += """abbrev Bases := Slice Std.U32

theorem wrap {x y id : Std.U32} (eq : x.val + y.val = id.val) :
    Std.U32.wrapping_add x y = id := by
  apply UScalar.eq_of_val_eq
  rw [Std.U32.wrapping_add_val_eq, eq]
  exact Nat.mod_eq_of_lt (by rw [UScalar.size_def]; scalar_tac)

theorem rebased {base n id : Std.U32} (eq : base.val + n.val = id.val) :
    rebase n base = ok id := by
  simp [rebase,ShardGlobalId.impl.from_u32,ShardGlobalId.impl.rebase,
    GlobalId.impl.from_u32,GlobalId.impl.get,lift,wrap eq]

end LinkReference.Keys
"""
    (out / "DriverBindRegionsScalar.lean").write_text(scalar)
    prefix = (src / 'LinkKeyPrefix.lean').read_text()
    anchor = "  have lt : i < Slice.len ns"
    check(prefix.count(anchor) == 1, "missing increment proof input")
    prefix = prefix.replace("import LinkKeyNumbering", "import DriverBindRegionsScalar")
    prefix = prefix.replace(anchor, """  have inc : Std.Usize.wrapping_add i 1#usize = j := by
    obtain ⟨z,step,val⟩ := following i (inside.trans_le ns.property)
    rw [inc,Result.ok.injEq] at step
    cases step
    apply UScalar.eq_of_val_eq
    rw [Std.Usize.wrapping_add_val_eq, show (1#usize : Std.Usize).val = 1 from rfl, ← val]
    exact Nat.mod_eq_of_lt (by rw [UScalar.size_def]; scalar_tac)
""" + anchor)
    (out / 'LinkKeyPrefix.lean').write_text(prefix)
    (out / 'LinkKeyBases.lean').write_bytes((src / 'LinkKeyBases.lean').read_bytes())


def audit(log):
    names = ("cuts workAt mapCalls entry entries serial handoff Bound.order Bound.apart Bound.once "
             "Bound.keyWindow Bound.region Bound.assigned Controls.inhabited Controls.rejectCuts "
             "Controls.rejectEntry Controls.rejectShort Controls.rejectOverflow").split()
    for name in names:
        match = re.search(r"'DriverBindRegions\." + re.escape(name) +
                          r"' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])", log)
        check(match, "missing audit " + name)
        if match[1]:
            check({a.strip() for a in match[1].split(",")} <= {"propext", "Classical.choice", "Quot.sound"},
                  "unexpected axioms " + name)
    print(f"{len(names)} axiom checks passed")


if __name__ == "__main__":
    out = File.cwd()
    if sys.argv[1] == "audit":
        audit((out / "proof.log").read_text())
    else:
        mode = os.environ["CARGO_PROFILE_DEV_OVERFLOW_CHECKS"]
        check(mode in ("true", "false") and mode == os.environ["CARGO_PROFILE_DEV_DEBUG_ASSERTIONS"], "profile")
        os.environ.pop("BALD_MIR_DIR", None)
        rust = subprocess.check_output(["rustc", "-vV"], cwd=ROOT, text=True)
        print(rust)
        pin = re.search(r'channel = "(.*?)"', (ROOT / "rust-toolchain.toml").read_text())[1]
        check(f"release: {pin}\n" in rust and "host: x86_64-unknown-linux-gnu" in rust and
              not os.getenv("CARGO_BUILD_TARGET"), "use the pinned native compiler")
        path = out / "shards.mir"
        emit_mir("bald-resolve-shards", path)
        mir = path.read_text()
        checked = mode == "true"
        source = "DriverBindRegionsMir.lean"
        (out / source).write_text(project(mir, checked))
        (out / "mutation").mkdir()
        (out / "mutation" / source).write_text(controls(mir, checked))
        if not checked:
            scalar_prefix(ROOT / "verification/aeneas", out)
