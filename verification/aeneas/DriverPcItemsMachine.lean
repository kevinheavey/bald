import Control_bald_layout_bin_serial

/-! The normal ULLBC slice in bald-layout-bin-serial/src/lib.rs, bin_impl's
classify closure, lines 229–400. Enter on Some(shndx) and stop on the
back edge to next or at the *call* to the sink. No outcome is assigned to
the sink. Unsupported operands, calls, edges and exhaustion all fail.

Only plain x86-64, GNU final, COMMON = ROUTING = false, merge enabled,
no script, unique patterns, preserved groups or deletions. This is the
typed control projection. Borrow/reference spellings below identify
places, they do not prove Rust aliasing or the foreign call contracts. -/
open Aeneas.Control Aeneas.Control.Data Control_bald_layout_bin_serial
namespace DriverPcItems

structure Row where
  file : Nat
  index : Nat
  name : List Nat
  flags : Nat
  kind : Nat
  stride : Nat
  size : Nat
  align : Nat
  named : Bool
  dropped : Bool := false
  deriving Repr, DecidableEq

/-- Declaration order of bin_impl's Place. None is ContribRank::ORPHAN. -/
structure Payload where
  index : Nat
  inName : List Nat
  name : List Nat
  rank : Option Nat
  unique : Bool
  deferred : Bool
  priority : Bool
  textGroup : Nat
  flags : Nat
  kind : Nat
  stride : Nat
  geometry : Nat × Nat
  deriving Repr, DecidableEq

namespace Mir

/-- External calls kept separate from the local writes and branch choices. -/
structure Readers where
  metadata : Option Bool
  buildId : Option Bool
  placed : Option Bool
  debugName : Option (Option (List Nat))
  discarded : Option Bool
  scriptPlacement : Option (Option Unit)
  short : Option (Bool × Bool × Bool × Nat)
  orphan : Option (List Nat)
  defaultPriority : Option Bool
  deriving DecidableEq

def ascii (s : String) := s.toByteArray.data.toList.map UInt8.toNat

inductive Val
  | num (n : Nat)
  | bit (b : Bool)
  | bytes (xs : List Nat)
  | pair (x y : Nat)
  | ident (file index : Nat)
  | pow (n : Nat)
  | success (v : Val)
  | cont (v : Val)
  | place (p : Payload)
  | item (p : Payload)
  | arg (p : Payload)
  | sinkCall (p : Payload)
  | obj | header | mode | naming | noScript | claims | storage | warnings | debug
  | noValue | discard | emptyPair | orphan | placed | groups | policy | patterns
  | mask | closure | deferred | deletions | sink
  deriving Repr

/-- Encode each local spelling injectively (base 256, leading 1).
Using Nat for the many register comparisons keeps kernel reduction small. -/
def keyOf (key : String) : Nat :=
  key.toByteArray.data.toList.foldl (fun n b => n * 256 + b.toNat) 1

abbrev Store := List (Nat × Val)
def load (s : Store) (key : String) := s.lookup (keyOf key)

private def begins (s t : String) :=
  t.toByteArray.data.toList.isPrefixOf s.toByteArray.data.toList

/-- The live captures are indexed as in the generated Fn::call. The
section and class borrows must use the iteration index. -/
def read (r : Row) (s : Store) (key : String) : Option Val := do
  match key with
  | "(_79 as variant core::option::Option::Some)._0" => return .num r.index
  | "(*_429)" => load s "_429"
  | "_3" => return .num r.file
  | "_10" => return .warnings
  | "_15" => return .mask
  | "(*(*_1)._1)" | "&(*(*_1)._1)" => return .noScript
  | "(*(*_1)._2)" | "&(*(*_1)._2)" => return .mode
  | "&(*(*_1)._4)" => return .patterns
  | "(*(*_1)._5)" => return .policy
  | "&(*(*_1)._8)" => return .storage
  | "(*(*_1)._9)" | "&(*(*_1)._9)" => return .bit false
  | "(*(*_1)._10)" => return .naming
  | "(*(*_1)._10).0" => return .bit true
  | "(*(*_1)._10).2" => return .bit false
  | "(*(*_1)._11)" => return .debug
  | "&(*(*_1)._12)" => return .closure
  | "&(*(*_1)._13)" => return .deletions
  | "&(*_5)" => return .obj
  | "(*_5).e_machine" => return .num 62
  | "&_18" => return .groups
  | "&_62" => return .deferred
  | "&mut _7" => return .claims
  | "&mut (*_4) with_metadata(read _4.metadata)" => return .sink
  | "&(*(*_5).sections)[copy _84]" =>
    let .num i ← load s "_84" | none
    guard (i == r.index)
    return .header
  | "(*(*_5).sec_class)[copy _91]" =>
    let .num i ← load s "_91" | none
    guard (i == r.index)
    return .bit r.named
  | "(*_83).sh_flags" | "(*_83).sh_entsize" | "(*_83).sh_type" =>
    let .header ← load s "_83" | none
    return .num (if key == "(*_83).sh_flags" then r.flags else
      if key == "(*_83).sh_type" then r.kind else r.stride)
  | "_463.0" | "_463.1" =>
    let .pair x y ← load s "_463" | none
    return .num (if key == "_463.0" then x else y)
  | "(_107 as variant core::ops::control_flow::ControlFlow::Continue)._0"
  | "(_190 as variant core::ops::control_flow::ControlFlow::Continue)._0" =>
    let .cont x ← load s (if ("(_107".toByteArray.data.toList.isPrefixOf key.toByteArray.data.toList) then "_107" else "_190") | none
    return x
  | "(_491 as variant core::option::Option::Some)._0"
  | "(_490 as variant core::option::Option::Some)._0" =>
    let .pow a ← load s (if ("(_491".toByteArray.data.toList.isPrefixOf key.toByteArray.data.toList) then "_491" else "_490") | none
    return .pow a
  | "bald_elf_types::SHF_MERGE" => return .num 16
  | "bald_layout_bin_script::{bald_layout_bin_script::ContribRank}::ORPHAN" => return .orphan
  | _ =>
    if ("bald_layout_bin_serial::bin_impl::{closure#6}::{promoted_const#4}<".toByteArray.data.toList.isPrefixOf key.toByteArray.data.toList) then
      return .discard
    if ("bald_layout_bin_serial::bin_impl::{closure#6}::{promoted_const#3}<".toByteArray.data.toList.isPrefixOf key.toByteArray.data.toList) then
      return .emptyPair
    if ("bald_layout_bin_serial::bin_impl::{closure#6}::{promoted_const}<".toByteArray.data.toList.isPrefixOf key.toByteArray.data.toList) then
      return .bytes (ascii ".text")
    load s key

def operand (r : Row) (s : Store) : Arg → Option Val
  | .move k _ => load s k
  | .copy k _ => if begins k "_" && k != "_463.0" && k != "_463.1" &&
      k != "_3" && k != "_10" && k != "_15" then load s k else read r s k
  | .read k _ => read r s k
  | .int _ (.ofNat n) => some (.num n)
  | .bool b => some (.bit b)
  | .constant "const ROUTING" | .constant "const COMMON" => some (.bit false)
  | _ => none

/-- References that are reborrowed in the selected ordinary path. -/
def borrow (r : Row) (s : Store) (k : String) : Option Val :=
  match k with
  | "&(*_123) with_metadata(read _123.metadata)" => load s "_123"
  | "&(*_126) with_metadata(read _126.metadata)" => load s "_126"
  | "&(*_319) with_metadata(read _319.metadata)" => load s "_319"
  | "&(*_321) with_metadata(read _321.metadata)" => load s "_321"
  | "&(*_403) with_metadata(read _403.metadata)" => load s "_403"
  | "&(*_447) with_metadata(read _447.metadata)" => load s "_447"
  | "&(*_457) with_metadata(read _457.metadata)" => load s "_457"
  | "&(*_502)" => load s "_502"
  | "&(*_503)" => load s "_503"
  | "&(*_521)" => load s "_521"
  | "&(*_522)" => load s "_522"
  | "&(*_524)" => load s "_524"
  | "&(*_525)" => load s "_525"
  | "&(*_526)" => load s "_526"
  | "&(*_83)" => load s "_83"
  | "&_189" => load s "_189"
  | "&_214" => load s "_214"
  | "&_248" => load s "_248"
  | "&_319" => load s "_319"
  | "&_82" => load s "_82"
  | "&two-phase-mut (*_193)" => load s "_193"
  | "&two-phase-mut _445" => load s "_445"
  | "&two-phase-mut _455" => load s "_455"
  | _ => read r s k

def make (ty : String) (tag : Option Nat) (vs : List Val) : Option Val := do
  if ("bald_layout_bin_serial::bin_impl::{closure#6}::{closure#".toByteArray.data.toList.isPrefixOf ty.toByteArray.data.toList) then return .closure
  match tag, vs with
  | some 0, [] =>
    guard (("core::option::Option<".toByteArray.data.toList.isPrefixOf ty.toByteArray.data.toList))
    return .noValue
  | none, [.noValue,.bit false] =>
    guard (("()<core::option::Option<".toByteArray.data.toList.isPrefixOf ty.toByteArray.data.toList))
    return .emptyPair
  | none, [.num x,.pow y] =>
    guard (ty == "()<u64, bald_arithmetic::Pow2Alignment>")
    return .pair x y
  | none, [.num i,.bytes raw,.bytes name,.orphan,.bit unique,.bit later,.bit priority,
      .num group,.num flags,.num kind,.num stride,.pair size align] =>
    guard (("bald_layout_bin_serial::Place<".toByteArray.data.toList.isPrefixOf ty.toByteArray.data.toList))
    return .place ⟨i,raw,name,none,unique,later,priority,group,flags,kind,stride,size,align⟩
  | some 5, [.place p] =>
    guard (("bald_layout_bin_serial::Item<".toByteArray.data.toList.isPrefixOf ty.toByteArray.data.toList))
    return .item p
  | none, [.item p] =>
    guard (("()<bald_layout_bin_serial::Item<".toByteArray.data.toList.isPrefixOf ty.toByteArray.data.toList))
    return .arg p
  | none, [.num i] =>
    guard (("()<&".toByteArray.data.toList.isPrefixOf ty.toByteArray.data.toList))
    return .num i
  | _, _ => none

end Mir
end DriverPcItems
