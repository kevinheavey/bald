#!/usr/bin/env python3
"""Lift MIR of the helpers behind offset_of, span, Dynamic::get and the ELF64 dynamic row reader."""

import argparse
from pathlib import Path
import re
import subprocess
import tempfile

from relr_decode_mir import altered, projection, require
from relr_decode_tables import function

DEST = Path(__file__).with_name("RelrRustDecodeImageMir.lean")


def closure(mir, name, branch, label):
    pattern = (rf"^fn <impl at [^\n]*?>::{name}::\{{closure#{branch}\}}\(_1: "
               r"(?:&(?:mut )?)?(\{closure@[^}]+\}), ")
    keys = re.findall(pattern, mir, re.M)
    require(len(keys) == 1, f"missing closure {name} {branch}")
    return mir.replace(keys[0], label)


def span(elf):
    flow = function(elf, "span(_1: &[u8], _2: u64, _3: u64) -> Option<&[u8]>", "_data", "_at", "_len")
    reject = "_out = <Option<&[u8]> as FromResidual<Option<!>>>::from_residual(const Option::<!>::None)"
    start, bad = flow.region(
        "bb0", "_a = <usize as TryFrom<u64>>::try_from(copy _at)",
        "_b = Result::<usize, TryFromIntError>::ok(move _a)", "_c = <Option<usize> as Try>::branch(move _b)",
        "_d = discriminant(_c)", "switchInt(move _d)")
    flow.region(bad, reject, "return")
    add, bad = flow.region(
        start, "_start = copy ((_c as Continue).0: usize)", "_e = <usize as TryFrom<u64>>::try_from(copy _len)",
        "_f = Result::<usize, TryFromIntError>::ok(move _e)", "_g = <Option<usize> as Try>::branch(move _f)",
        "_h = discriminant(_g)", "switchInt(move _h)")
    flow.region(bad, reject, "return")
    read, bad = flow.region(
        add, "_length = copy ((_g as Continue).0: usize)",
        "_opt = core::num::<impl usize>::checked_add(copy _start, copy _length)",
        "_sum = <Option<usize> as Try>::branch(move _opt)", "_tag = discriminant(_sum)", "switchInt(move _tag)")
    flow.region(bad, reject, "return")
    flow.region(read, "_end = copy ((_sum as Continue).0: usize)",
                "_range = std::ops::Range::<usize> { start: copy _start, end: copy _end }",
                "_out = core::slice::<impl [u8]>::get::<std::ops::Range<usize>>(copy _data, move _range)",
                "return")


def read_word(elf, bits):
    flow = function(elf, f"u{bits}_at(_1: &[u8], _2: usize) -> Option<u{bits}>", "_data", "_at")
    reject = f"_out = <Option<u{bits}> as FromResidual<Option<!>>>::from_residual(const Option::<!>::None)"
    start, bad = flow.region(
        "bb0", "_add = core::num::<impl usize>::checked_add(copy _at, const $stride_usize)",
        "_opt = <Option<usize> as Try>::branch(move _add)", "_a = discriminant(_opt)", "switchInt(move _a)")
    flow.region(bad, reject, "return")
    cast, bad = flow.region(
        start, "_end = copy ((_opt as Continue).0: usize)",
        "_range = std::ops::Range::<usize> { start: copy _at, end: copy _end }",
        "_bytes = core::slice::<impl [u8]>::get::<std::ops::Range<usize>>(copy _data, move _range)",
        "_check = <Option<&[u8]> as Try>::branch(move _bytes)", "_b = discriminant(_check)", "switchInt(move _b)")
    flow.region(bad, reject, "return")
    ty = f"[u8; {bits // 8}]"
    convert, bad = flow.region(
        cast, "_slice = copy ((_check as Continue).0: &[u8])",
        f"_raw = <&[u8] as TryInto<{ty}>>::try_into(copy _slice)",
        f"_array = Result::<{ty}, TryFromSliceError>::ok(move _raw)",
        f"_ok = <Option<{ty}> as Try>::branch(move _array)", "_c = discriminant(_ok)", "switchInt(move _c)")
    flow.region(bad, reject, "return")
    flow.region(convert, f"_word = copy ((_ok as Continue).0: {ty})",
                f"_le = core::num::<impl u{bits}>::from_le_bytes(copy _word)",
                f"_out = Option::<u{bits}>::Some(move _le)", "return")
    return flow.values["$stride"]


def offset(elf):
    projection("elf", "Segment", "kind flags offset vaddr filesz memsz align")
    projection("elf", "Elf", "data header segments sections extended")
    elf = closure(closure(elf, "offset_of", 0, "Matches"), "offset_of", 1, "Project")
    f = function(elf, "offset_of(_1: &Elf<'_>, _2: u64) -> Option<u64>", "_elf", "_addr")
    f.region("bb0", "_vec = &((*_elf).2: std::vec::Vec<Segment>)",
             "_slice = <Vec<Segment> as Deref>::deref(move _vec)",
             "_iter = core::slice::<impl [Segment]>::iter(copy _slice)", "_it = &mut _iter",
             "_a = &_addr", "_test = Matches { vaddr: move _a }",
             "_seg = <std::slice::Iter<'_, Segment> as Iterator>::find::<Matches>(move _it, move _test)",
             "_b = &_addr", "_make = Project { vaddr: move _b }",
             "_out = Option::<&Segment>::map::<u64, Project>(move _seg, move _make)", "return")
    test = function(elf, "offset_of::{closure#0}(_1: &mut Matches, _2: &&Segment) -> bool", "_env", "_s")
    wrong, load = test.region(
        "bb0", "_ref = no_retag copy (*_s)", "_k = copy ((*_ref).0: u32)",
        "_pt = Eq(move _k, const bald_elf_types::PT_LOAD)", "bool switchInt(move _pt)")
    test.region(wrong, "_out = const false", "return")
    small, large = test.region(
        load, "_v = no_retag copy (*_s)", "_b = copy ((*_v).$start: u64)",
        "_refa = no_retag copy ((*_env).0: &u64)", "_p = copy (*_refa)", "_le = Le(move _b, move _p)",
        "bool switchInt(move _le)")
    test.region(small, "_out = const false", "return")
    test.region(large, "_refb = no_retag copy ((*_env).0: &u64)", "_q = copy (*_refb)",
                "_w = no_retag copy (*_s)", "_c = copy ((*_w).$base: u64)", "_u = no_retag copy (*_s)",
                "_size = copy ((*_u).$size: u64)",
                "_end = core::num::<impl u64>::saturating_add(move _c, move _size)",
                "_out = Lt(move _q, move _end)", "return")
    project = function(elf, "offset_of::{closure#1}(_1: Project, _2: &Segment) -> u64", "_env", "_s")
    project.region(
        "bb0", "_o = copy ((*_s).$offset: u64)", "_ptr = no_retag copy (_env.0: &u64)", "_p = copy (*_ptr)",
        "_v = copy ((*_s).$vaddr: u64)", "_diff = SubWithOverflow(copy _p, copy _v)",
        'assert(!move (_diff.1: bool), "attempt to compute `{} - {}`, which would overflow", move _p, move _v)',
        "_d = move (_diff.0: u64)", "_sum = AddWithOverflow(copy _o, copy _d)",
        'assert(!move (_sum.1: bool), "attempt to compute `{} + {}`, which would overflow", move _o, move _d)',
        "_out = move (_sum.0: u64)", "return")
    fields = {"2": "offset", "3": "vaddr", "4": "filesz", "5": "memsz"}
    return [fields[m.values["$" + k]] for m, keys in ((test, ("start", "base", "size")),
                                                      (project, ("offset", "vaddr"))) for k in keys]


def dynamic(image):
    projection("elf", "Dyn", "tag value")
    projection("image", "Image", "parsed")
    projection("image", "Dynamic", "entries")
    projection("image", "ParsedImage", "elf symtab dynsym pie machine pads dynamic tls tls_calls")
    deref = function(image, "deref(_1: &Image<'_>) -> &ParsedImage<'_>", "_img")
    deref.region("bb0", "_out = &((*_img).0: ParsedImage<'_>)", "return")
    image = closure(closure(image, "get", 0, "Test"), "get", 1, "Pair")
    get = function(image, "get(_1: &Dynamic, _2: u64) -> Option<(u64, u64)>", "_self", "_tag")
    get.region("bb0", "_vec = &((*_self).0: std::vec::Vec<(u64, bald_elf_replace_elf::Dyn)>)",
               "_slice = <Vec<(u64, Dyn)> as Deref>::deref(move _vec)",
               "_iter = core::slice::<impl [(u64, Dyn)]>::iter(copy _slice)",
               "_it = &mut _iter", "_ptr = &_tag", "_match = Test { tag: move _ptr }",
               "_found = <std::slice::Iter<'_, (u64, Dyn)> as Iterator>::find::<Test>(move _it, move _match)",
               "_out = Option::<&(u64, Dyn)>::map::<(u64, u64), Pair>(move _found, const ZeroSized: Pair)", "return")
    test = function(image, "get::{closure#0}(_1: &mut Test, _2: &&(u64, Dyn)) -> bool", "_env", "_row")
    test.region("bb0", "_rec = no_retag copy (*_row)", "_entry = &((*_rec).1: bald_elf_replace_elf::Dyn)",
                "_key = copy ((*_entry).$key: u64)", "_ptr = no_retag copy ((*_env).0: &u64)",
                "_tag = copy (*_ptr)", "_out = Eq(move _key, move _tag)", "return")
    pair = function(image, "get::{closure#1}(_1: Pair, _2: &(u64, Dyn)) -> (u64, u64)", "_env", "_row")
    pair.region("bb0", "_at = copy ((*_row).0: u64)", "_entry = copy ((*_row).1: bald_elf_replace_elf::Dyn)",
                "_value = copy (_entry.$val: u64)", "_out = (copy _at, move _value)", "return")
    fields = {"0": "tag", "1": "payload"}
    return fields[test.values["$key"]], fields[pair.values["$val"]]


def segment(elf):
    f = function(elf, "read(_1: &[u8], _2: usize) -> Option<Segment>", "_data", "_at")
    start = "bb0"
    ops = []
    for field in ("kind", "flags", "offset", "vaddr", "filesz", "memsz", "align"):
        ty = "u32" if field in ("kind", "flags") else "u64"
        pos = "copy _at"
        if field != "kind":
            ops.extend([
                f"_sum{field} = AddWithOverflow(copy _at, const ${field}_usize)",
                f'assert(!move (_sum{field}.1: bool), "attempt to compute `{{}} + {{}}`, which would overflow", '
                f'copy _at, const ${field}_usize)',
                f"_pos{field} = move (_sum{field}.0: usize)",
            ])
            pos = f"move _pos{field}"
        start, bad = f.region(
            start, *ops, f"_read{field} = {ty}_at(copy _data, {pos})",
            f"_try{field} = <Option<{ty}> as Try>::branch(move _read{field})",
            f"_disc{field} = discriminant(_try{field})", f"switchInt(move _disc{field})")
        f.region(bad, "_out = <Option<Segment> as FromResidual<Option<!>>>::from_residual(const Option::<!>::None)",
                 "return")
        ops = [f"_{field} = copy ((_try{field} as Continue).0: {ty})"]
    f.region(start, *ops, "_s = Segment { kind: copy _kind, flags: copy _flags, offset: copy _offset, "
             "vaddr: copy _vaddr, filesz: copy _filesz, memsz: copy _memsz, align: copy _align }",
             "_out = Option::<Segment>::Some(move _s)", "return")
    return f.values.values()


def directory(image):
    image = closure(closure(image, "parse_with_rewrites", 2, "DynamicSegment"),
                    "parse_with_rewrites", 3, "Scan")
    selector = function(image, "parse_with_rewrites::{closure#2}(_1: &mut DynamicSegment, _2: &&Segment) -> bool",
                        "_env", "_s")
    selector.region("bb0", "_row = no_retag copy (*_s)", "_tag = copy ((*_row).0: u32)",
                    "_out = Eq(move _tag, const bald_elf_types::PT_DYNAMIC)", "return")
    scan = function(image, "parse_with_rewrites::{closure#3}(_1: Scan, _2: &Segment) -> Option<Dynamic>",
                    "_env", "_seg")
    start = scan.region("bb0", "_rows = Vec::<(u64, Dyn)>::new()", "_at = copy ((*_seg).2: u64)", "back")
    done, body = scan.region(
        start, "_pos = copy _at", "_width = const bald_elf_replace_elf::DYN_SIZE as u64 (IntToInt)",
        "_n = AddWithOverflow(copy _pos, copy _width)",
        'assert(!move (_n.1: bool), "attempt to compute `{} + {}`, which would overflow", move _pos, move _width)',
        "_next = move (_n.0: u64)", "_o = copy ((*_seg).2: u64)", "_len = copy ((*_seg).4: u64)",
        "_e = AddWithOverflow(copy _o, copy _len)",
        'assert(!move (_e.1: bool), "attempt to compute `{} + {}`, which would overflow", move _o, move _len)',
        "_end = move (_e.0: u64)", "_le = Le(move _next, move _end)", "bool switchInt(move _le)")
    scan.region(done, "_vec = move _rows", "_res = Dynamic { entries: move _vec }",
                "_out = Option::<Dynamic>::Some(move _res)", "return")
    fail = "_out = <Option<Dynamic> as FromResidual<Option<!>>>::from_residual(const Option::<!>::None)"
    key, bad = scan.region(
        body, "_atcopy = copy _at", "_cast = <usize as TryFrom<u64>>::try_from(move _atcopy)",
        "_size = Result::<usize, TryFromIntError>::ok(move _cast)",
        "_try = <Option<usize> as Try>::branch(move _size)", "_disc = discriminant(_try)", "switchInt(move _disc)")
    scan.region(bad, fail, "drop(_rows)", "return")
    value, bad = scan.region(
        key, "_field = copy ((_try as Continue).0: usize)", "_a = no_retag copy (_env.0: &[u8])",
        "_tag = u64_at(copy _a, copy _field)", "_t = <Option<u64> as Try>::branch(move _tag)",
        "_dt = discriminant(_t)", "switchInt(move _dt)")
    scan.region(bad, fail, "drop(_rows)", "return")
    insert, bad = scan.region(
        value, "_tagval = copy ((_t as Continue).0: u64)", "_b = no_retag copy (_env.0: &[u8])",
        "_sum = AddWithOverflow(copy _field, const $delta_usize)",
        'assert(!move (_sum.1: bool), "attempt to compute `{} + {}`, which would overflow", '
        'copy _field, const $delta_usize)', "_p = move (_sum.0: usize)", "_word = u64_at(copy _b, move _p)",
        "_w = <Option<u64> as Try>::branch(move _word)", "_dw = discriminant(_w)", "switchInt(move _dw)")
    scan.region(bad, fail, "drop(_rows)", "return")
    push, stop = scan.region(
        insert, "_v = copy ((_w as Continue).0: u64)", "_entry = Dyn { tag: copy _tagval, value: copy _v }",
        "_key = copy (_entry.$key: u64)", "_null = const bald_elf_types::DT_NULL as u64 (IntToInt)",
        "_isnull = Eq(move _key, move _null)", "bool switchInt(move _isnull)")
    require(stop == done, "DT_NULL no longer ends scan")
    next_row = scan.region(
        push, "_dst = &mut _rows", "_off = copy _at", "_pair = (move _off, copy _entry)",
        "_put = Vec::<(u64, Dyn)>::push(move _dst, move _pair)",
        "_stride = const bald_elf_replace_elf::DYN_SIZE as u64 (IntToInt)",
        "_add = AddWithOverflow(copy _at, copy _stride)",
        'assert(!move (_add.1: bool), "attempt to compute `{} + {}`, which would overflow", copy _at, move _stride)',
        "_at = move (_add.0: u64)", "back")
    require(next_row == start, "unexpected row loop back edge")
    return scan.values["$delta"], {"0": "tag", "1": "payload"}[scan.values["$key"]]


def translate(elf, image):
    consts = Path("crates/bald-elf-types/src/lib.rs").read_text()
    require(re.findall(r"^pub const PT_LOAD: u32 = (\d+);$", consts, re.M) == ["1"], "PT_LOAD")
    require(re.findall(r"^pub const DT_NULL: i64 = (\d+);$", consts, re.M) == ["0"], "DT_NULL")
    strides = re.findall(r"^const DYN_SIZE: usize = const (\d+)_usize;$", elf, re.M)
    require(len(strides) == 1, "missing dynamic row size")
    stride = strides[0]
    span(elf)
    require(re.findall(r"^pub const PT_DYNAMIC: u32 = (\d+);$", consts, re.M) == ["2"], "PT_DYNAMIC")
    half = read_word(elf, 16)
    short, long = read_word(elf, 32), read_word(elf, 64)
    flags, off, va, fsize, msize, align = segment(elf)
    start, base, size, offset_field, addr = offset(elf)
    test, project = dynamic(image)
    delta, key = directory(image)
    return f"""-- Generated by verification/relr_decode_image.py using cargo rustc.
import RelrDirectory
import RelrRustDecodeTablesMir

namespace Relr.RustImage

open Store Mapping Directory

-- A slice is represented by its length and byte function. Three checks
-- precede the standard half-open range read on this 64-bit target.
def spanMir (size : Nat) (f : File) (o n : Nat) : Option (List Nat) :=
  if o < 2^64 then
    if n < 2^64 then
      if o + n < 2^64 then
        if o + n ≤ size then some (Store.read f o n) else none
      else none
    else none
  else none

def readAt (n bytes size : Nat) (f : File) (o : Nat) : Option Nat :=
  if o + n < 2^64 then
    if o + n ≤ size then
      let bs := Store.read f o n
      if bs.length = bytes then some (value bs) else none
    else none
  else none

def u16Mir := readAt {half} 2
def u32Mir := readAt {short} 4
def u64Mir := readAt {long} 8

-- Segment::read projects away the two unused values only after checking
-- their reads. The caller supplies a position with room for a full header.
def segmentMir (size : Nat) (f : File) (o : Nat) : Option Segment := do
  let kind ← u32Mir size f o
  let _ ← u32Mir size f (o + {flags})
  let offset ← u64Mir size f (o + {off})
  let vaddr ← u64Mir size f (o + {va})
  let filesz ← u64Mir size f (o + {fsize})
  let memsz ← u64Mir size f (o + {msize})
  let _ ← u64Mir size f (o + {align})
  return ⟨kind, offset, vaddr, filesz, memsz⟩

def matchesMir (p : Nat) (s : Segment) : Bool :=
  s.kind == 1 && decide (s.{start} ≤ p) && decide (p < min (s.{base} + s.{size}) (2^64-1))

-- As in the decoder, outer none denotes an assertion failure.
def offsetMir (ss : List Segment) (p : Nat) : Option (Option Nat) :=
  match ss.find? (matchesMir p) with
  | none => some none
  | some s =>
    if s.{addr} ≤ p then
      let n := s.{offset_field} + (p - s.{addr})
      if n < 2^64 then some (some n) else none
    else none

def isDynamic (s : Segment) := s.kind == 2

structure Row where
  pos : Nat
  tag : Nat
  payload : Nat

def getMir (rows : List Row) (k : Nat) : Option (Nat × Nat) :=
  (rows.find? (fun row => row.{test} == k)).map fun row => (row.pos, row.{project})

def scanMir (size : Nat) (f : File) (stop : Nat) :
    Nat → Nat → List Row → Option (Option (List Row))
  | 0, _, _ => none
  | n+1, o, acc =>
    if o + {stride} < 2^64 ∧ stop < 2^64 then
      if o + {stride} ≤ stop then
        if o < 2^64 then
          match u64Mir size f o with
          | none => some none
          | some tag =>
            if o + {delta} < 2^64 then
              match u64Mir size f (o + {delta}) with
              | none => some none
              | some payload =>
                let row := Row.mk o tag payload
                if row.{key} = 0 then some (some acc)
                else scanMir size f stop n (o + {stride}) (acc ++ [row])
            else none
        else some none
      else some (some acc)
    else none

def imageMir (z : Region) (d : MappedHistory.Map) (f : File) :
    Option (Option RustTables.Image) :=
  (scanMir d.size f (z.start + z.length) (z.length / {stride} + 1) z.start []).map fun result =>
    result.map fun rows =>
      ⟨some (getMir rows), fun p => (offsetMir d.segments p).join, spanMir d.size f⟩

end Relr.RustImage
"""


def controls(elf, image, lean):
    # Restrict the operation to its function, since several word readers
    # have isomorphic MIR. A changed field index must change the right
    # Lean projection, not merely cause a parser error.
    def mutant(name, old, new):
        def change(s):
            start = s.index(name)
            end = s.index("\n}", start)
            return s[:start] + altered(s[start:end], old, new) + s[end:]
        if name in elf:
            return change(elf), image
        return elf, change(image)

    segment_read = "read(_1: &[u8], _2: usize) -> Option<Segment>"
    dynamic = "parse_with_rewrites::{closure#3}"
    checks = [
        ("fn u64_at(", "const 8_usize", "const 4_usize", "readAt 4 8"),
        ("fn u32_at(", "const 4_usize", "const 8_usize", "readAt 8 4"),
        ("fn u16_at(", "const 2_usize", "const 1_usize", "readAt 1 2"),
        ("offset_of::{closure#0}", "((*_17).4: u64)", "((*_17).5: u64)", "s.vaddr + s.memsz"),
        ("offset_of::{closure#1}", "((*_2).2: u64)", "((*_2).3: u64)", "s.vaddr + (p - s.vaddr)"),
        ("get::{closure#0}", "((*_3).0: u64)", "((*_3).1: u64)", "row.payload == k"),
        ("get::{closure#1}", "(_4.1: u64)", "(_4.0: u64)", "row.pos, row.tag"),
        (dynamic, "(_20.0: u64)", "(_20.1: u64)", "if row.payload = 0"),
    ]
    for name, old, new, expected in checks:
        code = translate(*mutant(name, old, new))
        require(expected in code and expected not in lean, f"mutation did not change translation: {new}")
    changed = translate(elf.replace("const 32_usize", "const 40_usize"), image)
    require("let filesz ← u64Mir size f (o + 40)" in changed, "lost program header field")
    invalid = [
        ("fn span(", "checked_add", "checked_sub"),
        ("fn span(", "start: copy _8, end: copy _18", "start: copy _18, end: copy _8"),
        (segment_read, "kind: copy _7", "kind: copy _13"),
        ("fn u16_at(", "::from_le_bytes", "::from_be_bytes"),
        ("::offset_of(", "as Iterator>::find", "as Iterator>::rfind"),
        ("offset_of::{closure#0}", "saturating_add", "wrapping_add"),
        ("offset_of::{closure#1}", "AddWithOverflow", "SubWithOverflow"),
        ("get::{closure#0}", "Eq(move _4", "Ne(move _4"),
        ("parse_with_rewrites::{closure#2}", "PT_DYNAMIC", "PT_LOAD"),
        (dynamic, "Le(move _6, move _10)", "Lt(move _6, move _10)"),
        (dynamic, "tag: copy _24, value: copy _30", "tag: copy _30, value: copy _24"),
        (dynamic, "0: bb21, otherwise: bb24", "0: bb24, otherwise: bb21"),
    ]
    for name, old, new in invalid:
        changed = mutant(name, old, new)
        try:
            translate(*changed)
        except (ValueError, StopIteration):
            continue
        raise ValueError(f"unexpected acceptance of {new}")
    print(f"Checked {len(checks)+1} changed programs and rejected {len(invalid)} unsupported MIR changes")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--elf", type=Path, help="dev MIR for bald-elf-replace-elf")
    parser.add_argument("--image", type=Path, help="dev MIR for bald-elf-replace-image")
    parser.add_argument("--mutations", action="store_true", help="run translation controls")
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--check", action="store_true")
    mode.add_argument("--write", action="store_true")
    args = parser.parse_args()

    def compile_mir(crate, given):
        if given:
            return given.read_text()
        with tempfile.TemporaryDirectory(prefix="image-") as work:
            out = Path(work, "crate.mir")
            subprocess.run(["cargo", "rustc", "--locked", "--lib", "-p", f"bald-elf-replace-{crate}",
                            "--", f"--emit=mir={out}"], check=True)
            return out.read_text()

    elf, image = compile_mir("elf", args.elf), compile_mir("image", args.image)
    lean = translate(elf, image)
    if args.write:
        DEST.write_text(lean)
    else:
        require(lean == DEST.read_text(), "image MIR differs from RelrRustDecodeImageMir.lean")
    if args.mutations:
        controls(elf, image, lean)
    print("Translated fourteen ELF image functions and closures from Rust MIR")


if __name__ == "__main__":
    main()
