import LinkOccGuardControl
import Control_bald_input_types

/-! Validation operands and no-wrap FileRows construction. Check complete
normal blocks by reflexivity, including destinations and the operands of
the switches. The two subtraction profiles have different temporary layouts.
The long generic map_err and with_arena calls are checked separately. -/
namespace LinkReference.Occurrence.Guard
open Aeneas.Control Control_bald_resolve_shards Control_bald_input_types
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

private def blocks (p : Program) (pcs : List Nat) := pcs.map fun pc => p[pc]?.join

private def ops (p : Program) (pc : Nat) := ((p[pc]?).join.map Block.ops).getD []

private def invokes (p : Program) (pc : Nat) (dst callee args : String) : Bool :=
  match (ops p pc).getLast? with
  | some (.call d s) => d == dst && s.startsWith callee && s.endsWith args
  | _ => false

#guard invokes fn_phase 213 "_38" "core::result::{core::result::Result<T, E>}::map_err<" "(move _39, move _42)"
#guard invokes fn_collect 4 "_0" "bald_input_storage::{bald_input_storage::LinkStorage}::with_arena<" "(move _14, move _15)"

theorem accessor : fn_metas = #[some ⟨[.assign "_0" "copy (*_1).gsym_meta"],.ret⟩] := by rfl

def header (p : Program) : Prop :=
  blocks p [14,15,16,17,211,212,214,215,217,218,219] =
  [some ⟨[.assign "_28" "const 0usize",
      .assign "_30" "copy _3",
      .call "_29" "core::slice::iter::{impl core::iter::traits::collect::IntoIterator<&'a T, core::slice::iter::Iter<'a, T>> for &'a [T]}::into_iter<'2916, &'2917 bald_input_types::ObjectFile<'2918>>(move _30)"], .jump 15⟩,
   some ⟨[.assign "_31" "move _29"], .jump 16⟩,
   some ⟨[.assign "_34" "&mut _31",
      .assign "_33" "&two-phase-mut (*_34)",
      .call "_32" "core::slice::iter::{impl core::iter::traits::iterator::Iterator<&'a T> for core::slice::iter::Iter<'a, T>}::next<'2936, '2944, &'2937 bald_input_types::ObjectFile<'2938>>(move _33)"], .jump 17⟩,
   some ⟨[],
      .switch (.variant "_32") [("core::option::Option::None", 18), ("core::option::Option::Some", 211)] none⟩,
   some ⟨[.assign "_35" "copy (_32 as variant core::option::Option::Some)._0",
      .assign "_41" "&(*(*(*_35)).symbols) with_metadata(read (*(*_35)).symbols.metadata)",
      .call "_40" "core::slice::{[T]}::len<'2971, bald_elf_abi::Sym>(move _41)"], .jump 212⟩,
   some ⟨[.call "_39" "core::convert::num::ptr_try_from_impls::{impl core::convert::TryFrom<usize, core::num::error::TryFromIntError> for u32}::try_from(move _40)"], .jump 213⟩,
   some ⟨[.call "_37" "core::result::{impl core::ops::try_trait::Try for core::result::Result<T, E>}::branch<u32, anyhow::Error>(move _38)"], .jump 215⟩,
   some ⟨[],
      .switch (.variant "_37") [("core::ops::control_flow::ControlFlow::Continue", 216), ("core::ops::control_flow::ControlFlow::Break", 251)] none⟩,
   some ⟨[.assign "_49" "&(*(*(*_35)).symbols) with_metadata(read (*(*_35)).symbols.metadata)",
      .call "_48" "core::slice::{[T]}::len<'3672, bald_elf_abi::Sym>(move _49)"], .jump 218⟩,
   some ⟨[.assign "_51" "copy (*(*_35)).first_global",
      .assign "_53" "&(*(*(*_35)).symbols) with_metadata(read (*(*_35)).symbols.metadata)",
      .call "_52" "core::slice::{[T]}::len<'3841, bald_elf_abi::Sym>(move _53)"], .jump 219⟩,
   some ⟨[.call "_50" "core::cmp::impls::{impl core::cmp::Ord for usize}::min(move _51, move _52)"], .jump 220⟩]

def guardSites (p : Program) (debug : Bool) : Prop :=
  (ops p 244).head? = some (.assign "_0" (if debug then "core::result::Result::Err { _0: move _80 }"
    else "core::result::Result::Err { _0: move _79 }")) ∧
  blocks p [220,221,222,234,235,236,237,238] =
  if debug then
  [some ⟨[.assign "_54" "copy _48 panic.- copy _50",
      .assign "_47" "move _54",
      .assign "_59" "&(*(*_35))",
      .call "_58" "bald_input_types::{bald_input_types::ObjectFile<'link>}::gsym_meta_all<'3928, '3932>(move _59)"], .jump 221⟩,
   some ⟨[.assign "_57" "&(*_58) with_metadata(read _58.metadata)",
      .call "_56" "core::slice::{[T]}::len<'4200, bald_input_facts::member::GsymMeta>(move _57)"], .jump 222⟩,
   some ⟨[.assign "_60" "copy _47",
      .assign "_55" "move _56 != move _60"],
      .switch (.value "move _55") [("true", 223), ("false", 234)] none⟩,
   some ⟨[.assign "_76" "&(*(*(*_35)).strtab) with_metadata(read (*(*_35)).strtab.metadata)",
      .call "_75" "core::slice::{[T]}::len<'4788, u8>(move _76)"], .jump 235⟩,
   some ⟨[.assign "_79" "&(*(*_35))",
      .call "_78" "bald_input_types::{bald_input_types::ObjectFile<'link>}::gsym_meta_all<'4954, '4958>(move _79)"], .jump 236⟩,
   some ⟨[.assign "_77" "&(*_78) with_metadata(read _78.metadata)",
      .call "_74" "bald_resolve_occ::original_lengths_fit<'4989>(move _75, move _77)"], .jump 237⟩,
   some ⟨[],
      .switch (.value "move _74") [("true", 238), ("false", 239)] none⟩,
   some ⟨[.assign "_93" "copy _47", .assign "_94" "copy _28 panic.+ copy _93",
      .assign "_28" "move _94"], .jump 16⟩]
  else
  [some ⟨[.assign "_47" "move _48 wrap.- move _50",
      .assign "_58" "&(*(*_35))",
      .call "_57" "bald_input_types::{bald_input_types::ObjectFile<'link>}::gsym_meta_all<'3882, '3886>(move _58)"], .jump 221⟩,
   some ⟨[.assign "_56" "&(*_57) with_metadata(read _57.metadata)",
      .call "_55" "core::slice::{[T]}::len<'3936, bald_input_facts::member::GsymMeta>(move _56)"], .jump 222⟩,
   some ⟨[.assign "_59" "copy _47",
      .assign "_54" "move _55 != move _59"],
      .switch (.value "move _54") [("true", 223), ("false", 234)] none⟩,
   some ⟨[.assign "_75" "&(*(*(*_35)).strtab) with_metadata(read (*(*_35)).strtab.metadata)",
      .call "_74" "core::slice::{[T]}::len<'4676, u8>(move _75)"], .jump 235⟩,
   some ⟨[.assign "_78" "&(*(*_35))",
      .call "_77" "bald_input_types::{bald_input_types::ObjectFile<'link>}::gsym_meta_all<'4798, '4802>(move _78)"], .jump 236⟩,
   some ⟨[.assign "_76" "&(*_77) with_metadata(read _77.metadata)",
      .call "_73" "bald_resolve_occ::original_lengths_fit<'4966>(move _74, move _76)"], .jump 237⟩,
   some ⟨[],
      .switch (.value "move _73") [("true", 238), ("false", 239)] none⟩,
   some ⟨[.assign "_92" "copy _47", .assign "_28" "copy _28 wrap.+ move _92"], .jump 16⟩]

def captured (p : Program) : Prop :=
  (ops p 0).dropLast =
    [.assign "_3" "noretag move _2.0",
      .assign "_4" "noretag move _2.1",
      .assign "_5" "copy _4.0",
      .assign "_6" "copy _4.1",
      .assign "_12" "&(*(*_1)._0)"] ∧
  (ops p 4).dropLast =
    [.assign "_14" "&(*(*_1)._1)",
      .assign "_16" "&(*(*_6))",
      .assign "_17" "&(*(*_1)._2)",
      .assign "_18" "&_7",
      .assign "_19" "&(*(*_1)._3)",
      .assign "_20" "&(*(*_1)._4)",
      .assign "_21" "&(*(*_1)._5)",
      .assign "_22" "&(*_3)",
      .assign "_23" "&(*(*_1)._6)",
      .assign "_24" "&(*(*_1)._7)",
      .assign "_15" "bald_resolve_shards::resolve_phase1::{closure#13}::{closure} { _0: move _16, _1: move _17, _2: move _18, _3: move _19, _4: move _20, _5: move _21, _6: move _22, _7: move _23, _8: move _24 }"]

def entry (p : Program) : Prop :=
  blocks p [0,1,2] =
  [some ⟨[.assign "_3" "noretag move _2.0",
      .assign "_5" "copy (*_1._0).first_global",
      .assign "_7" "&(*(*_1._0).symbols) with_metadata(read (*_1._0).symbols.metadata)",
      .call "_6" "core::slice::{[T]}::len<'2036, bald_elf_abi::Sym>(move _7)"], .jump 1⟩,
   some ⟨[.call "_4" "core::cmp::impls::{impl core::cmp::Ord for usize}::min(move _5, move _6)"], .jump 2⟩,
   some ⟨[.assign "_10" "&(*(*_1._0).symbols) with_metadata(read (*_1._0).symbols.metadata)",
      .call "_9" "core::slice::{[T]}::len<'2043, bald_elf_abi::Sym>(move _10)"], .jump 3⟩]

def aggregate (p : Program) (debug : Bool) : Prop :=
  blocks p [3,5,6,7] =
  if debug then
  [some ⟨[.assign "_11" "copy _4",
      .assign "_12" "copy _9 panic.- copy _11",
      .assign "_8" "move _12",
      .assign "_14" "&(*_1._0)",
      .call "_13" "bald_input_types::{bald_input_types::ObjectFile<'link>}::gsym_meta_all<'2049, '2053>(move _14)"], .jump 4⟩,
   some ⟨[.assign "_19" "&(*_1._1)",
      .assign "_20" "&(*_1._2)",
      .assign "_18" "bald_resolve_shards::resolve_phase1::{closure#13}::{closure}::{closure} { _0: move _19, _1: move _20 }",
      .assign "_22" "&(*_1._3)",
      .call "_21" "bald_resolve_types::{bald_resolve_types::WrapRenames<'link>}::is_empty<'2145, '2149>(move _22)"], .jump 6⟩,
   some ⟨[],
      .switch (.value "move _21") [("true", 7), ("false", 25)] none⟩,
   some ⟨[.assign "_24" "&(*_13) with_metadata(read _13.metadata)",
      .assign "_25" "copy (*_1._4)",
      .assign "_26" "copy _4",
      .assign "_27" "copy _18",
      .assign "_23" "bald_resolve_shards::FileRows { metas: move _24, sketches: move _25, first: move _26, key_of: move _27 }",
      .assign "_32" "copy (*_1._5)"],
      .switch (.value "move _32") [("true", 13), ("false", 8)] none⟩]
  else
  [some ⟨[.assign "_11" "copy _4",
      .assign "_8" "move _9 wrap.- move _11",
      .assign "_13" "&(*_1._0)",
      .call "_12" "bald_input_types::{bald_input_types::ObjectFile<'link>}::gsym_meta_all<'2049, '2053>(move _13)"], .jump 4⟩,
   some ⟨[.assign "_18" "&(*_1._1)",
      .assign "_19" "&(*_1._2)",
      .assign "_17" "bald_resolve_shards::resolve_phase1::{closure#13}::{closure}::{closure} { _0: move _18, _1: move _19 }",
      .assign "_21" "&(*_1._3)",
      .call "_20" "bald_resolve_types::{bald_resolve_types::WrapRenames<'link>}::is_empty<'2145, '2149>(move _21)"], .jump 6⟩,
   some ⟨[],
      .switch (.value "move _20") [("true", 7), ("false", 25)] none⟩,
   some ⟨[.assign "_23" "&(*_12) with_metadata(read _12.metadata)",
      .assign "_24" "copy (*_1._4)",
      .assign "_25" "copy _4",
      .assign "_26" "copy _17",
      .assign "_22" "bald_resolve_shards::FileRows { metas: move _23, sketches: move _24, first: move _25, key_of: move _26 }",
      .assign "_31" "copy (*_1._5)"],
      .switch (.value "move _31") [("true", 13), ("false", 8)] none⟩]

theorem operands :
    header fn_phase ∧ captured fn_collect ∧ entry fn_arena ∧
    ∃ debug, guardSites fn_phase debug ∧ aggregate fn_arena debug := by
  refine ⟨rfl,⟨rfl,rfl⟩,rfl,?_⟩
  first | exact ⟨true,⟨rfl,rfl⟩,rfl⟩ | exact ⟨false,⟨rfl,rfl⟩,rfl⟩

#print axioms accessor
#print axioms operands
end LinkReference.Occurrence.Guard
