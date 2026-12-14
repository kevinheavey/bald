#!/usr/bin/env python3
"""Lift the MIR around the RELR decoder to directory and record operations.

Match the Option, Result and iterator combinators together with their
operands, closure identities/captures, both Try successors and returns.
The slice, address translation and directory lookup interfaces are explicit
parameters of the Lean program.
"""

import argparse
from pathlib import Path
import re

from relr_decode_mir import Flow, altered, compile_mir, graph, projection, require

DEST = Path(__file__).with_name("RelrRustDecodeTablesMir.lean")


def function(mir, signature, *args):
    flow = Flow(graph(mir, signature))
    flow.names = {name: f"_{i}" for i, name in enumerate(("_out", *args))}
    return flow


def tag_values(mir):
    # rustc names these constants in MIR but the definitions belong to
    # another crate. Require literal pub const definitions there.
    source = Path("crates/bald-elf-types/src/lib.rs").read_text()
    signature = "read(_1: &Dynamic) -> Option<(Tags, u64, u64)>"
    ops = (op for block in graph(mir, signature).values() for op in block)
    labels = [m[1] for op in ops if (m := re.search(r"= const bald_elf_types::(DT_RELR\w*) as u64", op))]
    require(len(labels) == 2, "missing or additional RELR tag constants")
    keys = []
    for label in labels:
        definitions = re.findall(rf"^pub const {label}: i64 = (0x[0-9a-f]+|[0-9]+);$", source, re.M)
        require(len(definitions) == 1, f"expected literal value for {label}")
        keys.append(int(definitions[0], 0))
    f = function(mir, signature, "_dynamic")
    reject = ("_out = <Option<(Tags, u64, u64)> as FromResidual<Option<!>>>::"
              "from_residual(const Option::<!>::None)")
    addr, missing = f.region(
        "bb0", f"_key = const bald_elf_types::{labels[0]} as u64 (IntToInt)",
        "_lookup = Dynamic::get(copy _dynamic, move _key)",
        "_found = <Option<(u64, u64)> as Try>::branch(move _lookup)",
        "_tag = discriminant(_found)", "switchInt(move _tag)")
    f.region(missing, reject, "return")
    size, missing = f.region(
        addr, "_addr = copy ((_found as Continue).0: (u64, u64))",
        "_pos = copy (_addr.$aslot: u64)", "_value = copy (_addr.$aval: u64)",
        f"_skey = const bald_elf_types::{labels[1]} as u64 (IntToInt)",
        "_second = Dynamic::get(copy _dynamic, move _skey)",
        "_have = <Option<(u64, u64)> as Try>::branch(move _second)",
        "_discr = discriminant(_have)", "switchInt(move _discr)")
    f.region(missing, reject, "return")
    f.region(
        size, "_len = copy ((_have as Continue).0: (u64, u64))",
        "_offset = copy (_len.$sslot: u64)", "_n = copy (_len.$sval: u64)",
        "_tags = Tags { address: copy _pos, size: copy _offset }",
        "_triple = (move _tags, copy _value, copy _n)",
        "_out = Option::<(Tags, u64, u64)>::Some(move _triple)", "return")
    projections = [{"0": "1", "1": "2"}[f.values["$" + name]]
                   for name in ("aslot", "aval", "sslot", "sval")]
    return (*keys, *projections)


def closures(mir):
    # Resolve anonymous closure types by signature, retaining their identity.
    for name, label in (("table::{closure#0}", "Span"),
                        ("relatives::{closure#0}", "Select"),
                        ("relatives::{closure#1}", "Value"),
                        ("relatives::{closure#1}::{closure#0}", "Word"),
                        ("relatives::{closure#2}", "Record")):
        pattern = rf"^fn {re.escape(name)}\(_1: (?:&(?:mut )?)?(\{{closure@[^}}]+\}}), "
        matches = re.findall(pattern, mir, re.M)
        require(len(matches) == 1, f"unrecognised closure {name}")
        mir = mir.replace(matches[0], label)
    return mir


def table(mir):
    f = function(mir, "table(_1: &Image<'_>) -> Result<Option<Table>, String>", "_image")
    absent, extent = f.region(
        "bb0", "_old = <Image<'_> as Deref>::deref(copy _image)",
        "_dyn = &((*_old).6: std::option::Option<bald_elf_replace_image::Dynamic>)",
        "_ref = Option::<Dynamic>::as_ref(move _dyn)",
        "_opt = Option::<&Dynamic>::and_then::<(Tags, u64, u64), for<'a> fn(&'a Dynamic) -> "
        "Option<(Tags, u64, u64)> {Tags::read}>(move _ref, Tags::read)",
        "_tag = discriminant(_opt)", "switchInt(move _tag)")
    f.region(absent, "_none = Option::<Table>::None", "_out = Result::<Option<Table>, String>::Ok(move _none)",
             "return")
    success, malformed = f.region(
        extent, "_tags = move (((_opt as Some).0: (Tags, u64, u64)).0: Tags)",
        "_addr = copy (((_opt as Some).0: (Tags, u64, u64)).1: u64)",
        "_size = copy (((_opt as Some).0: (Tags, u64, u64)).2: u64)",
        "_parsed = <Image<'_> as Deref>::deref(copy _image)",
        "_elf = &((*_parsed).0: bald_elf_replace_elf::Elf<'_>)",
        "_offset = Elf::<'_>::offset_of(move _elf, copy _addr)",
        "_length = &_size", "_span = Span { image: copy _image, size: move _length }",
        "_data = Option::<u64>::and_then::<&[u8], Span>(move _offset, move _span)",
        "_places = Option::<&[u8]>::and_then::<Vec<u64>, for<'a> fn(&'a [u8]) -> "
        "Option<Vec<u64>> {decode}>(copy _data, decode)",
        '_result = Option::<Vec<u64>>::ok_or::<&str>(move _places, const "the packed relocations are malformed")',
        "_check = <Result<Vec<u64>, &str> as Try>::branch(move _result)",
        "_disc = discriminant(_check)", "switchInt(move _disc)")
    f.region(success, "_sites = move ((_check as Continue).0: std::vec::Vec<u64>)",
             "_table = Table { places: copy _sites, tags: copy _tags }",
             "_some = Option::<Table>::Some(move _table)",
             "_out = Result::<Option<Table>, String>::Ok(move _some)", "return")
    f.region(malformed, "_err = copy ((_check as Break).0: std::result::Result<!, &str>)",
             "_out = <Result<Option<Table>, String> as FromResidual<Result<!, &str>>>::from_residual(copy _err)",
             "return")
    span = function(mir, "table::{closure#0}(_1: Span, _2: u64) -> Option<&[u8]>", "_env", "_at")
    span.region("bb0", "_img = no_retag copy (_env.0: &bald_elf_replace_image::Image<'_>)",
                "_parsed = <Image<'_> as Deref>::deref(copy _img)",
                "_data = no_retag copy (((*_parsed).0: bald_elf_replace_elf::Elf<'_>).0: &[u8])",
                "_n = no_retag copy (_env.1: &u64)", "_size = copy (*_n)",
                "_out = span(copy _data, copy _at, move _size)", "return")


def value(mir):
    f = function(mir, "relatives::{closure#1}(_1: &Value, _2: u64) -> Option<i64>", "_env", "_place")
    reject = "_out = <Option<i64> as FromResidual<Option<!>>>::from_residual(const Option::<!>::None)"
    convert, missing = f.region(
        "bb0", "_img = no_retag copy ((*_env).0: &bald_elf_replace_image::Image<'_>)",
        "_parsed = <Image<'_> as Deref>::deref(copy _img)",
        "_elf = &((*_parsed).0: bald_elf_replace_elf::Elf<'_>)",
        "_offset = Elf::<'_>::offset_of(move _elf, copy _place)",
        "_saved = no_retag copy ((*_env).0: &bald_elf_replace_image::Image<'_>)",
        "_word = Word { image: copy _saved }",
        "_slice = Option::<u64>::and_then::<&[u8], Word>(move _offset, move _word)",
        "_check = <Option<&[u8]> as Try>::branch(move _slice)",
        "_disc = discriminant(_check)", "switchInt(move _disc)")
    f.region(missing, reject, "return")
    good, wrong = f.region(
        convert, "_bytes = copy ((_check as Continue).0: &[u8])",
        "_array = <&[u8] as TryInto<[u8; 8]>>::try_into(copy _bytes)",
        "_opt = Result::<[u8; 8], TryFromSliceError>::ok(move _array)",
        "_try = <Option<[u8; 8]> as Try>::branch(move _opt)",
        "_tag = discriminant(_try)", "switchInt(move _tag)")
    f.region(wrong, reject, "return")
    f.region(good, "_eight = copy ((_try as Continue).0: [u8; 8])",
             "_i = core::num::<impl i64>::from_le_bytes(copy _eight)",
             "_out = Option::<i64>::Some(move _i)", "return")
    w = function(mir, "relatives::{closure#1}::{closure#0}(_1: Word, _2: u64) -> Option<&[u8]>", "_env", "_at")
    w.region("bb0", "_img = no_retag copy (_env.0: &bald_elf_replace_image::Image<'_>)",
             "_parsed = <Image<'_> as Deref>::deref(copy _img)",
             "_data = no_retag copy (((*_parsed).0: bald_elf_replace_elf::Elf<'_>).0: &[u8])",
             "_out = span(copy _data, copy _at, const $width_u64)", "return")
    return w.values["$width"]


def relatives(mir):
    f = function(mir, "relatives(_1: &Image<'_>, _2: u32) -> Vec<Rela>", "_img", "_kind")
    f.region(
        "bb0", "_table = table(copy _img)", "_ok = Result::<Option<Table>, String>::ok(move _table)",
        "_opt = Option::<Option<Table>>::flatten(move _ok)",
        "_chosen = Option::<Table>::map::<Vec<u64>, Select>(move _opt, const ZeroSized: Select)",
        "_places = Option::<Vec<u64>>::unwrap_or_default(move _chosen)",
        "_get = Value { image: copy _img }", "_iter = <Vec<u64> as IntoIterator>::into_iter(copy _places)",
        "_key = &_kind", "_ref = &_get", "_make = Record { kind: move _key, value: move _ref }",
        "_records = <std::vec::IntoIter<u64> as Iterator>::filter_map::<Rela, Record>(move _iter, move _make)",
        "_out = <FilterMap<std::vec::IntoIter<u64>, Record> as Iterator>::collect::<Vec<Rela>>(move _records)",
        "return")
    select = function(mir, "relatives::{closure#0}(_1: Select, _2: Table) -> Vec<u64>", "_env", "_table")
    select.region("bb0", "_out = move (_table.0: std::vec::Vec<u64>)", "return")
    make = function(mir, "relatives::{closure#2}(_1: &mut Record, _2: u64) -> Option<Rela>", "_env", "_place")
    some, none = make.region(
        "bb0", "_key = no_retag copy ((*_env).0: &u32)", "_kind = copy (*_key)",
        "_value = no_retag copy ((*_env).1: &Value)", "_arg = (copy _place,)",
        "_addend = <Value as Fn<(u64,)>>::call(copy _value, move _arg)",
        "_check = <Option<i64> as Try>::branch(move _addend)",
        "_tag = discriminant(_check)", "switchInt(move _tag)")
    make.region(none, "_out = <Option<Rela> as FromResidual<Option<!>>>::from_residual(const Option::<!>::None)",
                "return")
    make.region(some, "_a = copy ((_check as Continue).0: i64)",
                "_r = Rela { offset: copy _place, sym: const $sym_u32, kind: move _kind, addend: copy _a }",
                "_out = Option::<Rela>::Some(move _r)", "return")
    return make.values["$sym"]


def translate(mir):
    projection("relr", "Table", "places tags")
    mir = closures(mir)
    a, b, slot, addr, pos, size = tag_values(mir)
    table(mir)
    width = value(mir)
    sym = relatives(mir)
    return f"""-- Generated by verification/relr_decode_tables.py using cargo rustc.
import RelrRustDecodeMir

namespace Relr.RustTables

abbrev Lookup := Nat → Option (Nat × Nat)

structure Image where
  dynamic : Option Lookup
  offsetOf : Nat → Option Nat
  span : Nat → Nat → Option (List Nat)

structure Rela where
  offset : Nat
  sym : Nat
  kind : Nat
  addend : Int
  deriving DecidableEq, Repr

inductive Result where
  | missing
  | malformed
  | found (slots : Nat × Nat) (sites : List Nat)
  deriving DecidableEq, Repr

def tagsMir (lookup : Lookup) : Option ((Nat × Nat) × Nat × Nat) := do
  let a ← lookup {a}
  let b ← lookup {b}
  return ((a.{slot}, b.{pos}), a.{addr}, b.{size})

def tableMir (img : Image) : Option Result :=
  match img.dynamic.bind tagsMir with
  | none => some .missing
  | some (slots, addr, size) =>
    match (img.offsetOf addr).bind (fun o => img.span o size) with
    | none => some .malformed
    | some bytes =>
      (RustDecode.decodeMir bytes).map fun result =>
        match result with
        | none => .malformed
        | some sites => .found slots sites

def signed (x : Nat) : Int :=
  if x < 2^63 then ↑x else (x : Int) - 2^64

def valueMir (img : Image) (place : Nat) : Option Int := do
  let o ← img.offsetOf place
  let data ← img.span o {width}
  if data.length = 8 then return signed (value data) else none

def recordMir (img : Image) (kind place : Nat) : Option Rela := do
  let a ← valueMir img place
  return ⟨place, {sym}, kind, a⟩

def relativesMir (img : Image) (kind : Nat) : Option (List Rela) :=
  (tableMir img).map fun result =>
    let places := match result with
      | .found _ sites => sites
      | _ => []
    places.filterMap (recordMir img kind)

end Relr.RustTables
"""


def controls(mir, lean):
    # Distinguish wrong input tags from wrong destinations, including
    # errors where the locators are correct but their values are swapped.
    checks = [
        ("DT_RELR as u64", "DT_RELRSZ as u64", "let a ← lookup 35"),
        ("DT_RELRSZ as u64", "DT_RELRENT as u64", "let b ← lookup 37"),
        ("copy (_8.0: u64)", "copy (_8.1: u64)", "((a.2, b.1)"),
        ("copy (_15.1: u64)", "copy (_15.0: u64)", "a.2, b.1)"),
        ("span(copy _5, copy _2, const 8_u64)", "span(copy _5, copy _2, const 4_u64)", "img.span o 4"),
        ("sym: const 0_u32", "sym: const 1_u32", "⟨place, 1, kind, a⟩"),
    ]
    for old, new, expected in checks:
        code = translate(altered(mir, old, new))
        require(expected in code and expected not in lean, f"mutation did not change translation: {new}")
    invalid = [
        ("Tags { address: copy _2", "Tags { address: copy _3"),
        ("_16 = &_5;", "_16 = &_4;"),
        ("Elf::<'_>::offset_of(move _13, copy _4)", "Elf::<'_>::offset_of(move _13, copy _5)"),
        ("span(copy _6, copy _2, move _4)", "span(copy _6, copy _4, move _2)"),
        ("as Iterator>::filter_map::<Rela", "as Iterator>::map::<Rela"),
        ("core::num::<impl i64>::from_le_bytes", "core::num::<impl i64>::from_be_bytes"),
        ("_11 = no_retag copy ((*_1).1: &{closure", "_11 = no_retag copy ((*_1).0: &{closure"),
        ("_0 = Result::<Option<Table>, String>::Ok(move _23)",
         "_0 = Result::<Option<Table>, String>::Ok(move _2)"),
    ]
    for old, new in invalid:
        mutant = altered(mir, old, new)
        try:
            translate(mutant)
        except (ValueError, StopIteration):
            continue
        raise ValueError(f"unexpected acceptance of {new}")
    print(f"Checked {len(checks)} changed programs and rejected {len(invalid)} unsupported MIR changes")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--mir", type=Path, help="use previously generated dev MIR for bald-elf-replace-relr")
    parser.add_argument("--mutations", action="store_true", help="run translation controls")
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--check", action="store_true", help="compare against the definition compiled by Lean")
    mode.add_argument("--write", action="store_true", help="regenerate the Lean functions")
    args = parser.parse_args()
    mir = args.mir.read_text() if args.mir else compile_mir()
    lean = translate(mir)
    if args.write:
        DEST.write_text(lean)
    else:
        require(lean == DEST.read_text(), "reader MIR differs from RelrRustDecodeTablesMir.lean")
    if args.mutations:
        controls(mir, lean)
    print("Translated eight RELR table functions from Rust MIR")


if __name__ == "__main__":
    main()
