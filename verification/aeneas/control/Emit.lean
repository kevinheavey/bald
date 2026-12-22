import RelaFields
import Observe

open Aeneas.Control.Data Control_bald_output_dyn_tables Control_bald_output_dyn_relocs
open Control_bald_output_dyn_records Control_bald_output_plt Control_bald_elf_types
open Relr.Dynamic.Emit Observe Observe.Math ElfExpr RelaFields
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

namespace Lifecycle

def tag (t : Table) (pc i : Nat) (name : String) (source : Table)
    (e : Env) : Option (Nat × Nat) := do
  let .call "bald_output_dyn_tables::table::push" [_,.read key .i64,v] ← at? t pc (reg i) | none
  guard (key == "bald_elf_types::DT_" ++ name)
  return (← constant source .i64, ← operand e v)

def tags (t : Table) (init fini : Nat) (pre ctors dtors : Nat × Nat) : Option (List (Nat × Nat)) := do
  guard (writes t [
    (86,"_178",.call "bald_input_types::{bald_input_types::SymbolValue}::resolved_value" [.move "_179" .other]),
    (91,"_186",.call "bald_input_types::{bald_input_types::SymbolValue}::resolved_value" [.move "_187" .other])])
  let e ← trace t [("_178",init), ("_186",fini),
      ("(*_195).addr",pre.1), ("(*_203).size",pre.2),
      ("(*_212).addr",ctors.1), ("(*_220).size",ctors.2),
      ("(*_229).addr",dtors.1), ("(*_237).size",dtors.2)]
    [(96,[194]), (98,[202]), (102,[211]), (104,[219]), (108,[228]), (110,[236])]
  return [← tag t 87 175 "INIT" data_fn_init e, ← tag t 92 183 "FINI" data_fn_fini e,
    ← tag t 96 191 "PREINIT_ARRAY" data_fn_pre e, ← tag t 98 199 "PREINIT_ARRAYSZ" data_fn_preSize e,
    ← tag t 102 208 "INIT_ARRAY" data_fn_initArray e, ← tag t 104 216 "INIT_ARRAYSZ" data_fn_initSize e,
    ← tag t 108 225 "FINI_ARRAY" data_fn_finiArray e, ← tag t 110 233 "FINI_ARRAYSZ" data_fn_finiSize e]

theorem hooks (a b p c d) : tags data_fn_emitTags a b p c d =
    some (Mir.hooks ⟨some a, some b, some p, some c, some d⟩) := by rfl

def pair (k v : Nat) : Option (List Nat) := do
  let e ← trace data_fn_pushTag [("_2",k), ("_3",v)] [(0,[7,8])]
  let args ← fieldArgs data_fn_pushTag 0 "_6" "bald_elf_abi::Dyn"
  args.mapM (operand e)

theorem dynamic (k v : Nat) : pair k v = some [k,v] := by rfl

def stride (t : Table) : Bool :=
  writes t [
    (8,"_15",.binary (.add .panic) (.copy "_14" .usize) (.int .usize 24)),
    (11,"_20",.binary (.add .panic) (.copy "(*_3)" .usize) (.int .usize 24)),
    (11,"(*_3)",.use (.move "_20" .usize))]

theorem widths : stride data_fn_put && writes data_fn_fast [
    (4,"_18",.call "core::num::{usize}::checked_mul" [.move "_19" .usize,.int .usize 24])] := by
  decide +kernel

end Lifecycle

private def matchesRow (s : Sources) (r : Request) := RelaFields.read s r == some (Mir.fields r)

private def call (name x : String) := Rhs.call ("bald_elf_arch_dynamic::r_" ++ name) [.move x .other]
private def zero := Rhs.use (.int .i64 0)
private def base (i : Nat) (x : String) :=
  Rhs.binary (.add .panic) (.int .u64 i) (.copy x .u64)

def main : IO Unit := do
  require fn_fast [(19,"u8, 24usize>"), (30,"::bytes_of"), (31,"::copy_from_slice")]
  require fn_put [(8,"::index_mut"), (9,"::bytes_of"), (10,"::copy_from_slice")]
  rejectChanges data_fn_copyRel (fun t => matchesRow {copy := t} (.copy 11 7))
    [(0,"_10",call "glob_dat" "_11")]
  rejectChanges data_fn_iplt (fun t => matchesRow {iplt := t} (.iplt 11 7 15)) [(32,"_69",zero)]
  rejectChanges data_fn_ifunc (fun t => matchesRow {ifunc := t} (.indirect 11 7 15)) [(77,"_119",zero)]
  rejectChanges data_fn_dynamic (fun t => matchesRow {dynamic := t} (.relative 11 7))
    [(183,"_277",call "relative" "_278")]
  rejectChanges data_fn_jump (fun t => matchesRow {jump := t} (.jump 11 7 3))
    [(2,"_8",.binary (.shl .panic) (.move "_9" .u64) (.int .i32 31))]
  rejectChanges data_fn_classic (fun t => matchesRow {classic := t} (.jumpMarked 11 7 3 19) &&
    gotWord {classic := t} 11 19 7 false == some (Mir.gotWord 11 19 7 false))
    [(25,"_118",base 2 "_116"), (36,"_198",.binary (.add .panic) (.copy "_197" .u64) (.int .u64 5))]
  rejectChanges data_fn_ibt (fun t => matchesRow {ibt := t} (.ibtMarked 11 7 3 19) &&
    gotWord {ibt := t} 11 19 7 true == some (Mir.gotWord 11 19 7 true))
    [(39,"_220",.binary (.add .panic) (.copy "_218" .i64) (.int .i64 8)), (35,"_213",base 2 "_211")]
  rejectChanges data_fn_tls (fun t =>
      [.tp 11 7 3 19, .moduleOff 11 7 3, .moduleId 11 7 3, .descLocal 11 7 23 17].all
        (matchesRow {tls := t}))
    [(58,"_62",call "dtpoff" "_63"), (130,"_187",call "dtpmod" "_188"),
     (120,"_147",call "dtpoff" "_148"), (273,"_263",call "tpoff64" "_264"),
     (264,"_246",.call "core::num::{u64}::wrapping_add" [.move "_247" .u64,.move "_251" .u64]),
     (63,"_82",zero), (129,"_180",.binary (.add .panic) (.copy "_177" .u64) (.int .u64 4))]
  rejectChanges data_fn_fast (fun t => matchesRow {fast := t} (.fast 11 7 3))
    [(29,"_70",.binary (.shl .panic) (.move "_71" .u64) (.int .i32 24))]
  rejectChanges data_fn_put Lifecycle.stride
    [(8,"_15",.binary (.add .panic) (.copy "_14" .usize) (.int .usize 16)),
     (11,"_20",.binary (.add .panic) (.copy "(*_3)" .usize) (.int .usize 16))]
  let push (x y : String) := Rhs.call "bald_output_dyn_tables::table::push"
    [.move x .other, .read "bald_elf_types::DT_INIT" .i64, .move y .u64]
  rejectChanges data_fn_emitTags (fun t => (Lifecycle.tags t 1 2 (3,4) (5,6) (7,8)).isSome)
    [(96,"_191",push "_192" "_194"), (104,"_219",.use (.copy "(*_220).addr" .u64)),
     (92,"_183",push "_184" "_186")]
  IO.println "Checked 20 RELA constructors, lifecycle tags, GOT stores and 22 mutations."
