import Control_bald_script_gc_roots
import Control_bald_resolve_defsym

/-! Normal ULLBC, including the operands of every assignment and call.
Charon --preset=aeneas --no-doc-comments --ullbc, starting from
crate::discarded_alias_values and crate::resolve_defsym_aliases in
their respective crates. Use -lean-control with -control-data for
each selector below.
  aliases=bald_script_gc_roots::discarded_alias_values
  bit=discarded_alias_values::{impl * for *::{closure}<*>}::call_once
  producer=bald_resolve_defsym::resolve_defsym_aliases

Read straight-line fragments through actual jumps. Stop at a switch,
return or the loop header. The decoder recognizes only the typed writes
used here. Unknown writes, missing blocks and exhaustion fail closed. -/
namespace bald_script_gc_roots.DriverAliasState
open Aeneas.Control Aeneas.Control.Data
open Control_bald_script_gc_roots Control_bald_resolve_defsym

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def readBlock (p : Program) (t : Table) (stop : Option Nat) :
    Nat → Nat → Option (List Write × Exit)
  | 0, _ => none
  | n+1, pc => do
    let some block ← p[pc]? | none
    let writes ← t.row? pc
    match block.exit with
    | .jump dest =>
      if some dest = stop then return (writes, block.exit)
      let (more, e) ← readBlock p t stop n dest
      return (writes ++ more, e)
    | e => return (writes, e)

inductive Instruction where
  | lld (yes no : Nat)
  | intoIter (dest : Nat)
  | next (empty item : Nat)
  | indexMut (direct : Nat)
  | realSection (found : Nat)
  | isSomeAnd (yes no : Nat)
  | absoluteZero (dest : Nat)
  | jump (dest : Nat)
  | ret
  | readBit
  | isEmpty (yes : Nat)
  | emptyPair
  deriving DecidableEq

/-- Each instruction binds its own operand places. Branch destinations
are taken from the extracted exit, independently of block numbering. -/
def decode (fragment : Option (List Write × Exit)) : Option Instruction := do
  let (ws,e) ← fragment
  match e with
  | .switch (.value "move _5") [("true",y),("false",n)] none =>
    guard (ws = [⟨"_5", .use (.copy "_4" .bool)⟩])
    return .lld y n
  | .switch (.variant "_9") [("core::option::Option::None",n),("core::option::Option::Some",y)] none =>
    guard (ws = [⟨"_11", .other "&mut _8"⟩,
        ⟨"_10", .other "&two-phase-mut (*_11)"⟩,
        ⟨"_9", .call "core::slice::iter::{impl core::iter::traits::iterator::Iterator<&'a T> for core::slice::iter::Iter<'a, T>}::next" [(.move "_10" .other)]⟩])
    return .next n y
  | .switch (.variant "(*_13).2") [("bald_resolve_types::Definition::Section",y)] (some _) =>
    guard (ws = [⟨"_12", .use (.copy "(*(_9 as variant core::option::Option::Some)._0)" .other)⟩,
        ⟨"_15", .other "&mut (*_1).globals"⟩,
        ⟨"_17", .use (.copy "_12" .other)⟩,
        ⟨"_16", .call "bald_input_types::{bald_input_types::GlobalId}::index" [(.move "_17" .other)]⟩,
        ⟨"_14", .call "alloc::vec::{impl core::ops::index::IndexMut<I, Clause0_Output> for alloc::vec::Vec<T>}::index_mut" [(.move "_15" .other), (.move "_16" .usize)]⟩,
        ⟨"_13", .other "&mut (*_14)"⟩])
    return .indexMut y
  | .switch (.variant "_19") [("core::option::Option::Some",y)] (some _) =>
    guard (ws = [⟨"_18", .use (.copy "((*_13).2 as variant bald_resolve_types::Definition::Section)._0" .other)⟩,
        ⟨"_22", .use (.copy "_18.file" .other)⟩,
        ⟨"_21", .call "bald_input_types::{bald_input_types::FileId}::index" [(.move "_22" .other)]⟩,
        ⟨"_20", .other "&(*(*_2)[copy _21])"⟩,
        ⟨"_24", .use (.copy "_18.sym" .other)⟩,
        ⟨"_23", .call "bald_input_types::{bald_input_types::SymbolId}::index" [(.move "_24" .other)]⟩,
        ⟨"_19", .call "bald_input_types::{bald_input_types::ObjectFile<'link>}::sym_real_section" [(.move "_20" .other), (.move "_23" .usize)]⟩])
    return .realSection y
  | .switch (.value "move _26") [("true",y),("false",n)] none =>
    guard (ws = [⟨"_25", .use (.copy "(_19 as variant core::option::Option::Some)._0" .other)⟩,
        ⟨"_30", .use (.copy "_18.file" .other)⟩,
        ⟨"_29", .call "bald_input_types::{bald_input_types::FileId}::index" [(.move "_30" .other)]⟩,
        ⟨"_28", .other "&(*_3)[copy _29]"⟩,
        ⟨"_27", .call "core::option::{core::option::Option<T>}::as_ref" [(.move "_28" .other)]⟩,
        ⟨"_32", .other "&_25"⟩,
        ⟨"_31", .construct "bald_script_gc_roots::discarded_alias_values::{closure}<'137, '138, '139, '140, '141, '142, '143>" none [(.move "_32" .other)]⟩,
        ⟨"_26", .call "core::option::{core::option::Option<T>}::is_some_and" [(.move "_27" .other), (.move "_31" .other)]⟩])
    return .isSomeAnd y n
  | .switch (.value "move _15") [("true",y),("false",_)] none =>
    guard (ws = [⟨"_8", .use (.copy "_3.aliases" .other)⟩,
        ⟨"_9", .use (.copy "_3.relocatable" .bool)⟩,
        ⟨"_10", .use (.copy "_3.allocate_common" .bool)⟩,
        ⟨"_11", .use (.copy "_3.inherit_visibility" .bool)⟩,
        ⟨"_12", .use (.move "_5.0" .other)⟩,
        ⟨"_13", .use (.move "_5.1" .other)⟩,
        ⟨"_14", .call "alloc::vec::{alloc::vec::Vec<T>}::new" []⟩,
        ⟨"_16", .other "&(*_8) with_metadata(read _8.metadata)"⟩,
        ⟨"_15", .call "core::slice::{[T]}::is_empty" [(.move "_16" .other)]⟩])
    return .isEmpty y
  | .jump d =>
    if ws = [⟨"_7", .other "&(*_1).defsym_aliases"⟩,
        ⟨"_6", .call "alloc::vec::{impl core::iter::traits::collect::IntoIterator<&'a T, core::slice::iter::Iter<'a, T>> for &'a alloc::vec::Vec<T>}::into_iter" [(.move "_7" .other)]⟩,
        ⟨"_8", .use (.move "_6" .other)⟩] then return .intoIter d
    if ws = [⟨"_33", .construct "bald_resolve_types::Definition" (some 3) [(.int .u64 (0)), (.int .u64 (0)), (.int .u8 (0)), (.bool false)]⟩,
        ⟨"(*_13).2", .use (.move "_33" .other)⟩] then return .absoluteZero d
    if ws = [] then return .jump d
    none
  | .ret =>
    if ws = [⟨"_0", .construct "()" none []⟩] then return .ret
    if ws = [⟨"_3", .use (.move "_2.0" .other)⟩,
        ⟨"_5", .other "&(*_3)"⟩,
        ⟨"_7", .use (.copy "(*_1._0)" .other)⟩,
        ⟨"_6", .call "bald_input_types::{bald_input_types::SectionId}::index" [(.move "_7" .other)]⟩,
        ⟨"_4", .call "alloc::vec::{impl core::ops::index::Index<I, Clause0_Output> for alloc::vec::Vec<T>}::index" [(.move "_5" .other), (.move "_6" .usize)]⟩,
        ⟨"_0", .use (.copy "(*_4)" .bool)⟩] then return .readBit
    if ws = [⟨"_17", .use (.move "_14" .other)⟩,
        ⟨"_18", .call "alloc::vec::{alloc::vec::Vec<T>}::new" []⟩,
        ⟨"_0", .construct "()<alloc::vec::Vec<(&'174 [u8], &'175 [u8])>, alloc::vec::Vec<bald_input_types::GlobalId>>" none [(.move "_17" .other), (.move "_18" .other)]⟩] then return .emptyPair
    none
  | _ => none

def code (pc : Nat) := decode (readBlock fn_aliases data_fn_aliases (some 4) 8 pc)
def closureCode := decode (readBlock fn_bit data_fn_bit none 3 0)
def producerCode (pc : Nat) := decode (readBlock fn_producer data_fn_producer none 9 pc)

theorem at0 : code 0 = some (.lld 1 2) := by decide
theorem at1 : code 1 = some (.ret) := by decide
theorem at2 : code 2 = some (.intoIter 4) := by decide
theorem at4 : code 4 = some (.next 6 8) := by decide
theorem at6 : code 6 = some (.ret) := by decide
theorem at8 : code 8 = some (.indexMut 11) := by decide
theorem at11 : code 11 = some (.realSection 15) := by decide
theorem at15 : code 15 = some (.isSomeAnd 19 20) := by decide
theorem at19 : code 19 = some (.absoluteZero 4) := by decide
theorem at20 : code 20 = some (.jump 4) := by decide

theorem bitCode : closureCode = some .readBit := by decide
theorem producerTest : producerCode 0 = some (.isEmpty 3) := by decide
theorem producerResult : producerCode 3 = some .emptyPair := by decide

#print axioms at4
#print axioms at19
#print axioms bitCode
#print axioms producerResult
end bald_script_gc_roots.DriverAliasState
