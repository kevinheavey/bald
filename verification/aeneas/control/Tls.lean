import Control_bald_arithmetic
import Control_bald_layout_segments
import Control_bald_output_apply_x86_64
import Control_bald_output_program_headers
import DynTlsLayoutMir
import Decision
import ElfExpr

/-! Check the TLS header constructor, script template clipping and the
successful x86-64 offset paths. The scan itself has an independent functional
proof in DynTlsRefines. The weak-base lookup and symbol resolution are
inputs to the expressions checked here. -/
open Aeneas.Control.Data Control_bald_arithmetic Control_bald_layout_segments
open Control_bald_output_apply_x86_64 Control_bald_output_program_headers Control_bald_elf_types
open Observe Observe.Math ElfExpr Relr Relr.Dynamic.TlsLayout.Mir
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

namespace Tls

def put (e : Env) (a : Arg) : Option (List Nat) := do
  let (ty,x) ← arg e a
  match ty with
  | .u32 => return octets 4 x
  | .u64 => return octets 8 x
  | _ => none

def flag (t : Table) : Option Nat := do
  let .binary (.shl .panic) (.int _ (.ofNat x)) (.int .i32 (.ofNat y)) ← at? t 0 "_0" | none
  return x <<< y

def header (t : Table) (h : Header) : Option (List Nat) := do
  let e ← trace t [("bald_elf_types::PT_TLS",← constant data_fn_ptTls .u32),
    ("bald_elf_types::PF_R",← flag data_fn_pfR), ("_2.offset",h.offset), ("_2.vaddr",h.vaddr),
    ("_2.paddr",h.paddr), ("_2.filesz",h.filesz), ("_2.memsz",h.memsz), ("_2.align",h.align)]
    [(2,[9,10,11,12,13,14])]
  let args ← fieldArgs t 2 "_8" "bald_elf_abi::Phdr"
  return (← args.mapM (put e)).flatten

theorem bytes (h : Header) : header data_fn_phdr h = some (programHeader h) := by rfl

def clip (t : Table) (hi : Nat) (s : Section) : Option Nat := do
  let e ← Math.run t [("_4",s.offset), ("(*(*_1)._0)",hi), ("(*_3).addr",s.addr),
    ("(*_3).size",s.size)] [(1,["_7","_9","_10","_11","_8"])]
  let .call "core::cmp::impls::{impl core::cmp::Ord for u64}::min" [x,y] ← at? t 1 "_6" | none
  let e ← Math.run t (("_6",min (← operand e x) (← operand e y)) :: e) [(2,["_12","_0"])]
  e.lookup "_0"

theorem fileEnd (hi : Nat) (s : Section) : clip data_fn_clip hi s = some (clippedEnd hi s) := by rfl

def offset (tp : Bool) (symbol addend base : Nat) : Option Nat := do
  let e ← if tp then
      trace data_fn_tpOffset [("_3",symbol), ("_1.addend",addend), ("_1.thread_pointer",base)]
        [(1,[5,2]), (2,[6,0])]
    else
      trace data_fn_dtpOffset [("_1.symbol",symbol), ("_1.addend",addend), ("_5",base)]
        [(0,[3,4,2]), (2,[0])]
  e.lookup "_0"

theorem offsets (s a b : Nat) :
    offset true s a b = some (tpOff s a b) ∧ offset false s a b = some (dtpOff s a b) :=
  ⟨rfl, rfl⟩

def localValue (t : Table) (symbol addend tp : Nat) : Option Nat := do
  let e ← trace t [("_2",addend)] [(1,[4,0])]
  let e ← trace data_fn_localOffset [("_3",symbol), ("_1.thread_pointer",tp), ("_6",← e.lookup "_0")]
    [(1,[5,2]), (3,[0])]
  e.lookup "_0"

theorem relaxed (s a b : Nat) : localValue data_fn_bias s a b = some (relaxedLld s a b) := by rfl

def compareOps (t : Table) := writes t [
  (3,"_7",.use (.copy "(*(*_3)).size" .u64)),
  (3,"_6",.binary .ne (.move "_7" .u64) (.int .u64 0)),
  (4,"_10",.use (.copy "(*(*_3)).flags" .u64)),
  (4,"_9",.binary .and (.move "_10" .u64) (.read "bald_elf_types::SHF_ALLOC" .u64)),
  (4,"_8",.binary .ne (.move "_9" .u64) (.int .u64 0)),
  (5,"_12",.use (.copy "(*(*_3)).addr" .u64)), (5,"_13",.use (.copy "(*(*_1)._0)" .u64)),
  (5,"_11",.binary .ge (.move "_12" .u64) (.move "_13" .u64)),
  (6,"_14",.use (.copy "(*(*_3)).addr" .u64)), (6,"_15",.use (.copy "(*(*_1)._1)" .u64)),
  (6,"_0",.binary .lt (.move "_14" .u64) (.move "_15" .u64)),
  (10,"_0",.use (.bool false))]

def layoutOps (t : Table) := writes t [
  (33,"_36",.binary .lt (.move "_37" .u64) (.move "_38" .u64)),
  (38,"_44",.call "core::cmp::impls::{impl core::cmp::Ord for u64}::max" [.move "_45" .u64,.move "_46" .u64]),
  (18,"_87",.use (.copy "_18.align" .u64))]

def subtract (t : Table) := writes t [
  (3,"_10",.binary (.sub .panic) (.copy "_9" .u64) (.int .u64 1))]

/-- LLD's relaxed code counts from the block, unless the block needs more than
a signed 32-bit immediate. -/
def countOps (t : Table) := writes t [
  (0,"_2",.use (.copy "(*_1.layout).36" .bool)),
  (1,"_3",.call "core::num::{i64}::wrapping_sub" [.move "_4" .i64,.move "_5" .i64]),
  (1,"_4",.use (.copy "_1.thread_pointer" .i64)),
  (1,"_5",.use (.copy "_1.dynamic_thread_pointer" .i64)),
  (2,"_6",.call "core::convert::num::{impl core::convert::From<i32> for i64}::from"
    [.read "core::num::{i32}::MAX" .i32]),
  (3,"_0",.binary .gt (.move "_3" .i64) (.move "_6" .i64)), (5,"_0",.use (.bool true))]

theorem flags : flag data_fn_shfAlloc = some 2 ∧ flag data_fn_shfTls = some 1024 ∧
    flag data_fn_execFlag = some 4 ∧ compareOps data_fn_includeFile ∧ layoutOps data_fn_layout ∧
    subtract data_fn_align ∧ writes data_fn_dtpBase [
      (0,"_2",.use (.copy "(*_1.layout).23" .bool)),
      (5,"_6",.binary .and (.move "_7" .u64) (.read "bald_elf_types::SHF_EXECINSTR" .u64)),
      (5,"_5",.binary .ne (.move "_6" .u64) (.int .u64 0)),
      (6,"_0",.use (.copy "_1.thread_pointer" .i64)),
      (10,"_16",.use (.copy "_1.dynamic_thread_pointer" .i64))] ∧
    countOps data_fn_counts ∧
    writes data_fn_dtpOffset [
      (1,"_5",.call "bald_output_apply_x86_64::tls::dtp_base" [.move "_6" .other])] ∧
    writes data_fn_localOffset [
      (2,"_7",.use (.copy "(*_1.layout).36" .bool)), (2,"_8",.use (.copy "_1.addend" .i64)),
      (2,"_6",.call "bald_output_apply_x86_64::tls::tls_bias" [.move "_7" .bool,.move "_8" .i64])] ∧
    writes data_fn_applyTls [
      (2,"_0",.call "bald_output_apply_x86_64::tls::put_i32"
        [.move "_4" .other,.move "_5" .other,.move "_6" .i64,.move "_8" .other]),
      (5,"_19",.cast .u64 (.move "_20" .i64)),
      (8,"_0",.call "bald_output_apply_x86_64::tls::put_i32"
        [.move "_10" .other,.move "_11" .other,.move "_12" .i64,.move "_14" .other]),
      (11,"_26",.cast .u64 (.move "_27" .i64))] := by
  decide +kernel

end Tls

def main : IO Unit := do
  require fn_size [(1,"::position"), (3,"RangeToInclusive"), (5,"::map"), (6,"::filter"),
    (7,"::map"), (8,"::max"), (9,"::unwrap_or"), (10,"::saturating_sub")]
  require fn_clip [(0,"::get")]
  require fn_localOffset [(0,"::tls_symbol"), (2,"::tls_bias")]
  decisions "PT_TLS file template" fn_includeFile 4
    (fun b => [(1,bit (b 0)), (3,bit (b 1)), (4,bit (b 2)), (5,bit (b 3))])
    (fun b => includeFile 1 2 ⟨if b 2 then 2 else 0, if b 3 then 1 else 0, 0, 0,
      if b 1 then 1 else 0, 1, b 0, false⟩)
    [(6,"move _14 < move _15",true), (10,"const false",false)] {} [1,3,4,5]
  require fn_tpOffset [(0,"::tls_symbol")]
  decisions "DTP base" fn_dtpBase 3
    (fun b => [(0,bit (b 0)),(2,bit (b 1)),(5,bit (b 2))])
    (fun b => dtpBase (!b 1) (b 0) (b 2) 1 0)
    [(6,"copy _1.thread_pointer",1),(10,"::weak_dtp_base",0)] {} [0,2,5]
  decisions "relaxed code counts from the thread pointer" fn_counts 1
    (fun b => [(0,bit (b 0))]) (fun b => !b 0)
    [(3,"move _3 > move _6",false),(5,"const true",true)] {} [0]
  for (kind,n) in ["Tp32","Tp64","Dtp32","Dtp64"].zip widths do
    check "TLS offset source" fn_applyTls [[kind.startsWith "Tp"]]
      [(1,"::tp_offset",true),(4,"::tp_offset",true),(7,"::dtp_offset",false),(10,"::dtp_offset",false)] []
      {choices := [[(0,kind)]]}
    check "TLS store width" fn_applyTls [[n]]
      [(2,"::put_i32",4),(8,"::put_i32",4),(5,"::write64_at_off",8),(11,"::write64_at_off",8)] []
      {choices := [[(0,kind)]]}
  rejectChanges data_fn_counts Tls.countOps [
    (0,"_2",.use (.copy "(*_1.layout).23" .bool)),
    (3,"_0",.binary .ge (.move "_3" .i64) (.move "_6" .i64))]
  rejectChanges data_fn_layout Tls.layoutOps [
    (33,"_36",.binary .ge (.move "_37" .u64) (.move "_38" .u64)),
    (38,"_44",.call "core::cmp::impls::{impl core::cmp::Ord for u64}::min" [.move "_45" .u64,.move "_46" .u64]),
    (18,"_87",.use (.copy "_18.memsz" .u64))]
  let h : Header := ⟨11,12,13,14,15,16⟩
  rejectChanges data_fn_phdr (fun t => Tls.header t h == some (programHeader h))
    [(2,"_12",.use (.copy "_2.memsz" .u64))]
  rejectChanges data_fn_includeFile Tls.compareOps
    [(3,"_6",.binary .ne (.move "_7" .u64) (.int .u64 1))]
  rejectChanges data_fn_bias (fun t => Tls.localValue t 5 19 33 == some (relaxedLld 5 19 33))
    [(1,"_0",.call "core::num::{i64}::wrapping_add" [.move "_4" .i64, .int .i64 8])]
  let s : Section := ⟨2,10,10,16,8,1,false,true⟩
  rejectChanges data_fn_clip (fun t => Tls.clip t 13 s == some (clippedEnd 13 s))
    [(1,"_6",.call "core::cmp::impls::{impl core::cmp::Ord for u64}::max" [.move "_7" .u64,.move "_8" .u64])]
  rejectChanges data_fn_align Tls.subtract
    [(3,"_10",.binary (.sub .panic) (.copy "_9" .u64) (.int .u64 2))]
  IO.println "Checked PT_TLS writer, clipping, x86-64 TP/DTP offsets and branch mutations."
