#!/usr/bin/env python3
"""Check the Ordered, Rela::encode and rebuild MIR slices against a small grammar.

Use a separate compiler instantiation of slice::partition_point to expose
the standard library loop hidden behind the call in the crate MIR. Its
optimized LLVM IR determines the branchless window updates. Valid Rust
values, stable sort, the library primitives and tag setters are trusted.
"""

import argparse
from pathlib import Path
import re
import subprocess
import tempfile


ROOT = Path(__file__).resolve().parents[1]
DEST = ROOT / "verification" / "RelrOrderMir.lean"


def function(mir, name):
    names = re.findall(r"^fn " + name + r"\([^\n]+\{\n(.*?)\n\}", mir, re.M | re.S)
    if len(names) != 1:
        raise ValueError(f"expected one function {name}")
    return names[0]


def blocks(body, indices=None):
    matches = re.findall(r"^    bb(\d+)(?: \(cleanup\))?: \{\n(.*?)^    \}", body, re.M | re.S)
    if indices is not None:
        lookup = dict(matches)
        if not all(str(i) in lookup for i in indices):
            raise ValueError("incomplete rebuild blocks")
        matches = [(str(i), lookup[str(i)]) for i in indices]
    lines = []
    for idx, instr in matches:
        x = " ".join(instr.split())
        x = x.replace("bald_elf_replace_spans::cursor::", "")
        x = x.replace("bald_elf_replace_elf::", "").replace("bald_elf_types::", "")
        x = re.sub(r"\{closure@[^}]+\}", "Closure", x)
        x = re.sub(r"\b(?:move |no_retag |copy )", "", x)
        x = re.sub(r" -> \[(?:return|success): bb([0-9]+), unwind(?: continue|: bb[0-9]+)\];", r" → \1", x)
        x = x.replace("std::slice::<impl [Rela]>::", "").replace("core::slice::<impl [Rela]>::", "")
        lines.append(f"{idx}: {x}")
    return "\n".join(lines)


def llvm_body(ir):
    body = re.findall(r'^define [^\n]*orderproof5split\(ptr [^\n]+\{\n(.*?)\n}', ir, re.M | re.S)
    if len(body) != 1:
        raise ValueError("missing split probe")
    body = re.sub(r'(?:, !|;).*', '', body[0])
    body = re.sub(r'_R\w+15partition_point\w+\.exit', 'exit', body)
    # Alpha-rename SSA definitions in order, preserving every use and phi input.

    ids = {"%records.1": "len", "%records.0": "records", "%0": "kind"}
    parameters = len(ids)
    for ref in re.findall(r'^  (%[^ ]+) = ', body, re.M):
        if ref in ids:
            raise ValueError(f'duplicate SSA definition {ref}')
        ids[ref] = f'v{len(ids) - parameters}'
    body = re.sub(r'%[\w.]+', lambda m: ids.get(m[0], m[0]), body)
    return '\n'.join(s.strip() for s in body.splitlines() if s.strip())


# Normal forms after resolving SSA references or erasing MIR move/copy and cleanup edges.
ORDER = """0: _5 = &_2; _4 = Closure { relative: _5 }; _3 = sort_by_key::<bool, Closure>(_1, _4) → 1
1: _7 = &(*_1); _9 = &_2; _8 = Closure { relative: _9 }; _6 = partition_point::<Closure>(_7, _8) → 2
2: _10 = &(*_1); _0 = Ordered::<'_> { records: _10, split: _6 }; return;"""

KEY = """0: _3 = ((*_2).@field: u32); _5 = ((*_1).0: &u32); _4 = (*_5); _0 = @cmp(_3, _4); return;"""

PREFIX = """0: _4 = ((*_1).0: &[Rela]); _3 = ((*_1).1: usize); _2 = RangeTo::<usize> { end: _3 }; _0 = <[Rela] as Index<RangeTo<usize>>>::index(_4, _2) → 1
1: return;"""

FLATTEN = """0: _3 = (*_2); _0 = Rela::encode(_3) → 1
1: return;"""

ENCODE = """0: _2 = [const 0_u8; 24]; _5 = &mut _2; _4 = _5 as &mut [u8] (PointerCoercion(Unsize, Implicit)); _6 = (_1.0: u64); _3 = <Order<false> as ByteOrder>::put_at::<u64>(_4, const 0_usize, _6) → 1
1: _10 = (_1.@high: u32); _9 = <u64 as From<u32>>::from(_10) → 2
2: _11 = const 32_i32 as u32 (IntToInt); _12 = Lt(_11, const 64_u32); assert(_12, "attempt to shift left by `{}`, which would overflow", const 32_i32) → 3
3: _8 = Shl(_9, const 32_i32); _14 = (_1.@low: u32); _13 = <u64 as From<u32>>::from(_14) → 4
4: _7 = BitOr(_8, _13); _17 = &mut _2; _16 = _17 as &mut [u8] (PointerCoercion(Unsize, Implicit)); _15 = <Order<false> as ByteOrder>::put_at::<u64>(_16, const 8_usize, _7) → 5
5: _20 = &mut _2; _19 = _20 as &mut [u8] (PointerCoercion(Unsize, Implicit)); _21 = (_1.3: i64); _18 = <Order<false> as ByteOrder>::put_at::<i64>(_19, const 16_usize, _21) → 6
6: _0 = _2; return;"""

REBUILD = """145: _261 = &mut _219; _260 = <Vec<Rela> as DerefMut>::deref_mut(_261) → 151
151: _262 = (_204.0: u32); _259 = Ordered::<'_>::new(_260, _262) → 152
152: _315 = (_259.0: &[Rela]); _265 = iter(_315) → 153
153: _264 = <std::slice::Iter<'_, Rela> as Iterator>::flat_map::<[u8; 24], Closure>(_265, const ZeroSized: Closure) → 154
154: _263 = <std::iter::FlatMap<std::slice::Iter<'_, Rela>, [u8; 24], Closure> as Iterator>::collect::<Vec<u8>>(_264) → 155
155: _316 = const true; _268 = &_263; _267 = Vec::<u8>::len(_268) → 156
156: _266 = _267 as u64 (IntToInt); _272 = ((*_3).8: Area); _271 = Area::with_used(_272, _266) → 157
157: _270 = Option::<Area>::ok_or::<&str>(_271, const "the moved .rela.dyn is full") → 158
158: _269 = <Result<Area, &str> as Try>::branch(_270) → 159
159: _273 = discriminant(_269); switchInt(_273) -> [0: bb160, 1: bb161, otherwise: bb5];
160: _275 = ((_269 as Continue).0: Area); ((*_3).8: Area) = _275; _278 = ((*_3).8: Area); _277 = Area::offset(_278) → 162
162: _316 = const false; _279 = _263; _276 = Writes::put(_7, _277, _279) → 163
163: _282 = &_12; _285 = ((*_3).8: Area); _284 = Area::vaddr(_285) → 164
164: _283 = (_7, const DT_RELA, _284); _281 = <Closure as Fn<(&mut Writes, i64, u64)>>::call(_282, _283) → 165
165: _280 = <Result<(), String> as Try>::branch(_281) → 166
166: _286 = discriminant(_280); switchInt(_286) -> [0: bb167, 1: bb168, otherwise: bb5];
167: _290 = &_12; _291 = (_7, const DT_RELASZ, _266); _289 = <Closure as Fn<(&mut Writes, i64, u64)>>::call(_290, _291) → 169
169: _288 = <Result<(), String> as Try>::branch(_289) → 170
170: _292 = discriminant(_288); switchInt(_292) -> [0: bb171, 1: bb172, otherwise: bb5];
171: _297 = const DT_RELACOUNT as u64 (IntToInt); _296 = Dynamic::get(_196, _297) → 173
173: _295 = &_296; _294 = Option::<(u64, u64)>::is_some(_295) → 174
174: switchInt(_294) -> [0: bb180, otherwise: bb175];
175: _300 = &_12; _305 = &_259; _304 = Ordered::<'_>::prefix(_305) → 176
176: _303 = PtrMetadata(_304); _302 = _303 as u64 (IntToInt); _301 = (_7, const DT_RELACOUNT, _302); _299 = <Closure as Fn<(&mut Writes, i64, u64)>>::call(_300, _301) → 177
177: _298 = <Result<(), String> as Try>::branch(_299) → 178
178: _306 = discriminant(_298); switchInt(_306) -> [0: bb180, 1: bb179, otherwise: bb5];"""

SEARCH = """start:
switch i64 len, label %bb4.i.i [
i64 0, label %exit
i64 1, label %bb10.i.i
]
bb4.i.i:
v0 = phi i64 [ v10, %bb4.i.i ], [ len, %start ]
v1 = phi i64 [ v9, %bb4.i.i ], [ 0, %start ]
v2 = lshr i64 v0, @shift
v3 = add nuw i64 v2, v1
v4 = icmp ult i64 v3, len
tail call void @llvm.assume(i1 v4)
v5 = getelementptr inbounds nuw [24 x i8], ptr records, i64 v3
v6 = getelementptr i8, ptr v5, i64 20
v7 = load i32, ptr v6, align 4
v8 = icmp eq i32 v7, kind
v9 = select i1 v8, i64 @yes, i64 @no
v10 = sub i64 v0, v2
v11 = icmp ugt i64 v10, 1
br i1 v11, label %bb4.i.i, label %bb10.i.i
bb10.i.i:
v12 = phi i64 [ 0, %start ], [ v9, %bb4.i.i ]
v13 = getelementptr inbounds nuw [24 x i8], ptr records, i64 v12
v14 = getelementptr i8, ptr v13, i64 20
v15 = load i32, ptr v14, align 4
v16 = icmp eq i32 v15, kind
v17 = zext i1 v16 to i64
v18 = add nuw nsw i64 v12, v17
v19 = icmp ule i64 v18, len
tail call void @llvm.assume(i1 v19)
br label %exit
exit:
v20 = phi i64 [ len, %start ], [ v18, %bb10.i.i ]
ret i64 v20"""

LEAN = """-- Generated by verification/relr_order_mir.py using rustc 1.100.0.
import RelrDualWriter
import RelrRustDecodeTables

namespace Relr.RustOrder.Mir
open RustTables Store FileHistory

def key (relative : Nat) (r : Rela) := r.@field @cmp relative
def member (relative : Nat) (r : Rela) := r.kind == relative

abbrev Sorter := (Rela → Bool) → List Rela → List Rela

-- Checked accesses replace inbounds loads. A failed assumption, exhausted
-- fuel or out-of-range load returns none. The proof eliminates all three.
def final (pred : Rela → Bool) (rows : List Rela) (base : Nat) : Option Nat := do
  let r ← rows[base]?
  let result := base + (if pred r then 1 else 0)
  if result ≤ rows.length then some result else none

def loop (pred : Rela → Bool) (rows : List Rela) : Nat → Nat → Nat → Option Nat
  | 0, _, _ => none
  | fuel+1, base, size => do
    let half := size / @divisor
    let mid := half + base
    let r ← rows[mid]?
    let next := if pred r then @yes else @no
    let left := size - half
    if left > 1 then loop pred rows fuel next left else final pred rows next

def search (pred : Rela → Bool) (rows : List Rela) : Option Nat :=
  match rows.length with
  | 0 => some 0
  | 1 => final pred rows 0
  | n+2 => loop pred rows (n+2) 0 (n+2)

structure Ordered where
  records : List Rela
  split : Nat
  deriving DecidableEq, Repr

def new (sort : Sorter) (relative : Nat) (input : List Rela) : Option Ordered :=
  let rows := sort (key relative) input
  (search (member relative) rows).map fun k => ⟨rows, k⟩

def prefixOf (o : Ordered) : Option (List Rela) :=
  if o.split ≤ o.records.length then some (o.records.take o.split) else none

def info (r : Rela) := (r.@high <<< 32) ||| r.@low

def encode (r : Rela) :=
  octets 8 r.offset ++ octets 8 (info r) ++ octets 8 (r.addend % 2^64).toNat

def table (o : Ordered) := o.records.bind encode

def countKey : Nat := @tag

-- The caller resolves the three tag destinations and supplies the area.
-- Outer none indicates an invalid primitive. Inner none means no room.
def rebuild (sort : Sorter) (relative : Nat) (input : List Rela) (l : Layout)
    (address capacity : Nat) (idx : Option Nat) : Option (Option (List Write)) := do
  let o ← new sort relative input
  let bytes := table o
  if bytes.length > capacity then return none
  let before := [⟨l.offset address, bytes⟩, FileHistory.word 8 false l.addrTag address,
      FileHistory.word 8 false l.sizeTag bytes.length]
  match idx with
  | none => return some (putAll before)
  | some dest =>
    let run ← prefixOf o
    return some (putAll (before ++ [FileHistory.word 8 false dest run.length]))

end Relr.RustOrder.Mir
"""


def probe():
    elf = (ROOT / "crates/bald-elf-replace-elf/src/lib.rs").read_text()
    row = re.search(r"pub struct Rela \{[^}]+}", elf)[0]
    if row.split() != "pub struct Rela { pub offset: u64, pub sym: u32, pub kind: u32, pub addend: i64, }".split():
        raise ValueError("unexpected Rela declaration")
    # Instantiate the predicate validated against new::{closure#1} below.
    src = row + """
pub fn split(records: &[Rela], relative: u32) -> usize {
    records.partition_point(|r| r.kind == relative)
}
const _: () = assert!(std::mem::offset_of!(Rela, kind) == 20 && std::mem::size_of::<Rela>() == 24);
"""
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp) / "search.ll"
        subprocess.run(["rustc", "--edition=2024", "--crate-name", "orderproof", "--crate-type=lib",
                        "-C", "opt-level=3", "--emit=llvm-ir", "-o", path, "-"],
                       input=src, text=True, check=True)
        return path.read_text()


def match(name, expected, got, **choices):
    # Require the entire instruction sequence. Only explicit holes may vary.
    pattern = re.escape(expected)
    for key, options in choices.items():
        pattern = pattern.replace("@" + key, f"(?P<{key}>{'|'.join(options)})")
    m = re.fullmatch(pattern, got)
    if m is None:
        raise ValueError(f"unsupported {name} program:\n{got}")
    return {key: choices[key][value] for key, value in m.groupdict().items()}


def lower(tables, elf, ir):
    impl = r"<impl at [^>]+>::"
    new = function(tables, impl + "new")
    match("Ordered::new", ORDER, blocks(new))
    fields = {"1": "sym", "2": "kind"}
    tags = re.findall(r"\{closure@[^}]+\} \{ relative:", new)
    if len(tags) != 2 or tags[0] == tags[1]:
        raise ValueError("expected two distinct closure sites")
    for i, tag in enumerate(tags):
        loc = tag.partition("}")[0] + "}"
        if f"::new::{{closure#{i}}}(_1: &mut {loc}," not in tables or new.count(loc) != 3:
            raise ValueError("unexpected classifier binding")
    params = match("sort key", KEY, blocks(function(tables, impl + "new::{closure#0}")),
                   field=fields, cmp={"Ne": "!=", "Eq": "=="})
    match("search predicate", KEY.replace("@field", "2").replace("@cmp", "Eq"),
          blocks(function(tables, impl + "new::{closure#1}")))
    match("Ordered::prefix", PREFIX, blocks(function(tables, impl + "prefix")))
    params.update(match("row encoding", ENCODE, blocks(function(elf, impl + r"encode(?=\(_1: Rela\))")),
                        high=fields, low=fields))
    # Start with the candidate Vec after filtering and renumbering. Stop
    # after the last set() call. Follow Ok returns of the tag setters.
    body = function(tables, "rela_dyn")
    route = [145, *(j for j in range(151, 179) if j not in (161, 168, 172))]
    match("full-table publication", REBUILD, blocks(body, route))
    encoder = re.search(r"^fn rela_dyn::\{closure#17\}\(_1: &mut (\{closure@[^}]+\}),", tables, re.M)
    if not encoder or body.count(encoder[1]) < 3:
        raise ValueError("unrecognized flat_map closure")
    match("flat_map", FLATTEN, blocks(function(tables, "rela_dyn::{closure#17}")))
    arch = (ROOT / "crates/bald-elf-replace-arch/src/lib.rs").read_text()
    if not re.search(r"pub struct Kinds \{\s*(?://[^\n]*\s*)*pub relative: u32,", arch):
        raise ValueError("unknown machine kind projection")
    types = (ROOT / "crates/bald-elf-types/src/lib.rs").read_text()
    keys = {k: int(v.replace("_", ""), 0) for k, v in
            re.findall(r"pub const (DT_RELA(?:SZ|COUNT)?): i64 = (\w+);", types)}
    if keys["DT_RELA"] != 7 or keys["DT_RELASZ"] != 8:
        raise ValueError("unsupported address/size keys")
    params["tag"] = hex(keys["DT_RELACOUNT"])
    values = {"v3": "mid", "v1": "base"}
    params.update(match("optimized search", SEARCH, llvm_body(ir), yes=values, no=values,
                        shift={str(n): str(2**n) for n in range(1, 64)}))
    params["divisor"] = params.pop("shift")
    return re.sub(r"@(\w+)", lambda m: params[m[1]], LEAN)


def controls(tables, elf, ir, baseline):
    changes = [
        (0, "sort_by_key::<bool", "sort_unstable_by_key::<bool"),
        (0, "_0 = Ne(move _3, move _4);", "_0 = Eq(move _3, move _4);"),
        (0, "_3 = copy ((*_2).2: u32);", "_3 = copy ((*_2).1: u32);"),
        (0, "_0 = Eq(move _3, move _4);", "_0 = Ne(move _3, move _4);"),
        (0, "split: copy _6", "split: const 0_usize"),
        (0, "_2 = RangeTo::<usize> { end: move _3 }", "_2 = RangeTo::<usize> { end: const 0_usize }"),
        (0, "_301 = (copy _7, const bald_elf_types::DT_RELACOUNT, move _302)",
            "_301 = (copy _7, const bald_elf_types::DT_RELASZ, move _302)"),
        (0, "_303 = PtrMetadata(copy _304)", "_303 = PtrMetadata(copy _315)"),
        (0, "0: bb180, otherwise: bb175", "0: bb175, otherwise: bb180"),
        (0, "_276 = Writes::put(copy _7, move _277", "_276 = Writes::put(copy _7, move _266"),
        (0, "_271 = Area::with_used(move _272, copy _266)", "_271 = Area::with_used(move _272, const 0_u64)"),
        (1, "_10 = copy (_1.1: u32)", "_10 = copy (_1.2: u32)"),
        (1, "_14 = copy (_1.2: u32)", "_14 = copy (_1.1: u32)"),
        (1, "Shl(move _9, const 32_i32)", "Shl(move _9, const 31_i32)"),
        (1, "BitOr(move _8, move _13)", "BitAnd(move _8, move _13)"),
        (1, "_19, const 16_usize, move _21", "_19, const 8_usize, move _21"),
        (1, "Order<false> as ByteOrder", "Order<true> as ByteOrder"),
        (2, "lshr i64 %size.sroa.0.019.i.i, 1", "lshr i64 %size.sroa.0.019.i.i, 2"),
        (2, "i64 %mid.i.i, i64 %base.sroa.0.018.i.i", "i64 %base.sroa.0.018.i.i, i64 %mid.i.i"),
        (2, "i64 1, label %bb10", "i64 2, label %bb10"),
        (2, "i64 20", "i64 16"),
        (2, "icmp ugt i64", "icmp uge i64"),
        (2, "add nuw nsw i64", "sub nuw nsw i64"),
        (2, "icmp ule i64", "icmp ult i64"),
        (2, "icmp eq i32", "icmp ne i32"),
    ]
    changed = 0
    for arg, old, new in changes:
        inputs = [tables, elf, ir]
        # Mutate one operation at a time even when another closure or
        # another row encoder happens to contain the same expression.
        if arg == 0:
            start = tables.index("::new(_1: &mut [bald_elf_replace_elf::Rela]") if (
                old.startswith(("_3 =", "_0 =", "_2 =", "sort_", "split:"))) else tables.index("fn rela_dyn(")
        elif arg == 1:
            start = elf.index("::encode(_1: Rela)")
        else:
            start = ir.index("orderproof5split(")
        if old not in inputs[arg][start:]:
            raise ValueError(f"missing mutation {old}")
        inputs[arg] = inputs[arg][:start] + inputs[arg][start:].replace(old, new, 1)
        try:
            alternate = lower(*inputs)
        except ValueError:
            continue
        if alternate == baseline:
            raise ValueError(f"ignored mutation {old}")
        changed += 1
    if changed != 6:
        raise ValueError(f"expected six changed programs, got {changed}")
    print(f"Checked {changed} changed order programs and rejected {len(changes)-changed} unsupported IR changes")



def replay():
    # Reuse the exact production method bodies. Encode expected words
    # separately from Rela::encode so a bad projection is observable.
    elf = (ROOT / "crates/bald-elf-replace-elf/src/lib.rs").read_text()
    row = re.search(r"pub struct Rela \{[^}]+}", elf)[0]
    tables = (ROOT / "crates/bald-elf-replace-tables/src/lib.rs").read_text()
    start = tables.index("struct Ordered<'a>")
    code = row + "\n" + tables[start:tables.index("#[test]", start)] + r"""
fn show(n:usize, mask:u64, relative:u32) {
    let mut xs:Vec<Rela> = (0..n).map(|i| {
        let sym = if i % 2 == 0 {0} else {u32::MAX};
        let offset = u64::MAX - i as u64;
        let kind = if mask.rotate_right(i as u32) & 1 == 1 {relative} else {relative ^ (1 << 31)};
        let addend = [i64::MIN, -1, i64::MAX, 0][i % 4];
        Rela {offset, sym, kind, addend}
    }).collect();
    let input = xs.iter().map(|r| format!("{},{},{},{}",r.offset,r.sym,r.kind,r.addend as u64))
        .collect::<Vec<_>>().join(",");
    let ordered = Ordered::new(&mut xs, relative);
    let words = ordered.records.iter().map(|r| format!("{},{},{}", r.offset,
        u64::from(r.sym) * (1 << 32) + u64::from(r.kind), r.addend as u64))
        .collect::<Vec<_>>().join(",");
    println!("{relative}|{input}|{}|{words}",ordered.prefix().len());
}
fn main() {
    for n in 0..=8 {
        for mask in 0..(1 << n) {
            show(n,mask,8);
        }
    }
    for n in [19,20,21,31,32,33,64,257] {
        show(n,0,0);
        show(n,u64::MAX,u32::MAX);
        show(n,0x74d78329e46153c2,1027);
    }
}
"""
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp) / "ordered"
        subprocess.run(["rustc", "--edition=2024", "-O", "-o", path, "-"],
                       input=code, text=True, check=True)
        rows = subprocess.check_output([path])
        subprocess.run(["lean", "-DwarningAsError=true", "--run",
                        ROOT / "verification/RelrOrderMirExamples.lean"], input=rows, check=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--tables", type=Path, required=True)
    parser.add_argument("--elf", type=Path, required=True)
    group = parser.add_mutually_exclusive_group(required=True)
    group.add_argument("--check", action="store_true")
    group.add_argument("--write", action="store_true")
    args = parser.parse_args()
    inputs = (args.tables.read_text(), args.elf.read_text(), probe())
    program = lower(*inputs)
    if args.check:
        if DEST.read_text() != program:
            raise ValueError("Generated order program changed, review the IR and regenerate")
        controls(*inputs, program)
        replay()
    else:
        DEST.write_text(program)


if __name__ == "__main__":
    main()
