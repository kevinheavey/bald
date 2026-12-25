import Control_bald_output_dyn_relocs
import Control_bald_output_dyn_records
import Control_bald_output_plt
import ElfExpr
import DynEmitMir

/-! Successful x86-64 RELA constructors. A path names the writes to read
in dependency order. Inputs are produced by layout, symbol resolution or
the enclosing iterator. -/
open Aeneas.Control.Data Control_bald_output_dyn_relocs
open Control_bald_output_dyn_records Control_bald_output_plt
open Relr.Dynamic.Emit Observe Observe.Math ElfExpr
namespace RelaFields

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

structure Sources where
  copy := data_fn_copyRel
  ifunc := data_fn_ifunc
  dynamic := data_fn_dynamic
  jump := data_fn_jump
  tls := data_fn_tls
  fast := data_fn_fast

/-- The record of a slot that the loader fills at the first call (`PltSymbols::jump_slot`). -/
def slot (s : Sources) (site sym addend : Nat) : Option (List Nat) :=
  fields s.jump [("_4",site), ("_5",addend), ("_10",sym)] [(0,[6]), (2,[9,8,15]), (3,[14,7,17])] 3 0

theorem slots (site sym addend : Nat) : slot {} site sym addend = some [site,(sym <<< 32) ||| 7,addend] := rfl

/-- `PltWriter` in the catalog of small crates has the relocations of the x86-64 PLT. The form with IBT in one section, which `.ibt` describes, is gone.
`TlsRecords` there has the relocations of thread-local entries, and `FlowSlots` the loop that writes them. `IpltRecords` has the ones for the stubs of indirect functions, and
`stubs` below what the loops ask for. -/
def elsewhere : Request → Bool
  | .jump .. | .jumpMarked .. | .ibt .. | .ibtMarked .. | .tp .. | .tpLocal .. | .dtp .. | .moduleId .. | .moduleOff .. | .own .. | .ld .. | .desc .. | .descLocal ..
  | .iplt .. | .ifunc .. => true
  | _ => false

def read (s : Sources) : Request → Option (List Nat)
  | .copy site sym => fields s.copy [("_2.0",site), ("_2.1",sym)]
      [(0,[3,4,5,8,7,10]), (1,[9,6])] 1 0
  | .indirect got offset resolver => fields s.ifunc
      [("_3.got_addr",got), ("_61",offset), ("(*_3.iplt_resolvers)[copy _110]",resolver)]
      [(68,[99,100,101,98]), (71,[106]), (72,[102]), (74,[109,108])] 74 97
  | .relative site resolver => fields s.dynamic [("_269",site), ("_270",resolver)]
      [(180,[272]), (183,[277]), (184,[273]), (185,[279])] 185 271
  | .tpWord site a => fields s.dynamic [("_231",site), ("_232",a)]
      [(210,[234,236]), (211,[235,238])] 211 233
  | .jump .. | .jumpMarked .. | .ibt .. | .ibtMarked .. | .tp .. | .tpLocal .. | .dtp .. | .moduleId .. | .moduleOff .. | .own .. | .ld .. | .desc .. | .descLocal ..
  | .iplt .. | .ifunc .. => none
  | .fast got offset sym => do
    let e ← trace s.tls [("_3.got_addr",got)] [(9,[23,24])]
    let some [base,kind] := fieldArgs s.tls 10 "_22" "()<u64, u32>" | none
    fields s.fast [("_7",← operand e base), ("_55",offset), ("_72",sym), ("_8",← operand e kind)]
      [(26,[66,67,68,65]), (28,[71]), (29,[70,77,76]), (30,[69])] 30 64

theorem constructors (r : Request) (here : elsewhere r = false) : read {} r = some (Mir.fields r) := by
  cases r <;> first | rfl | cases here

private def record (at_ : Nat) (dest igot index kind resolver : String) : Definition :=
  (at_,dest,.call "bald_iplt_table::{bald_iplt_table::Igot}::record" [.move igot .other,.move index .usize,.move kind .u32,.move resolver .u64])

private def item (at_ : Nat) (from_ index resolver : String) : List Definition :=
  [(at_,index,.use (.copy s!"({from_} as variant core::option::Option::Some)._0.0" .usize)), (at_,resolver,.use (.copy s!"(*({from_} as variant core::option::Option::Some)._0.1)" .u64))]

/-- Both loops ask for the record of each resolver with its number in the list. The words begin at the section, and each is as large as one of the GOT, or as a descriptor of ELFv1. -/
def stubLoops (iplt ifunc igot : Table) : Bool :=
  writes iplt (item 26 "_46" "_49" "_50" ++ [(26,"_58",.use (.copy "_24" .other)), (26,"_59",.use (.copy "_49" .usize)), (26,"_60",.call "bald_elf_arch_dynamic::r_irelative" [.move "_61" .other]),
    (27,"_62",.use (.copy "_50" .u64)), record 27 "_57" "_58" "_59" "_60" "_62"]) &&
  writes ifunc (item 13 "_20" "_23" "_24" ++ [(13,"_31",.use (.copy "_12" .other)), (13,"_32",.use (.copy "_23" .usize)), (13,"_33",.call "bald_elf_arch_dynamic::r_irelative" [.move "_34" .other]),
    (14,"_35",.use (.copy "_24" .u64)), record 14 "_30" "_31" "_32" "_33" "_35"]) &&
  writes igot [(2,"_3",.use (.read "bald_elf_ppc64::V1_DESCRIPTOR" .u64)), (3,"_3",.call "bald_elf_types::{bald_elf_types::Arch}::got_entry_size" [.move "_7" .other]),
    (6,"_8",.use (.copy "(*_9).addr" .u64)), (6,"_12",.use (.copy "_3" .u64)), (6,"_0",.construct "bald_iplt_table::Igot" none [.move "_8" .u64,.move "_12" .u64])]

theorem stubs : stubLoops data_fn_iplt data_fn_ifunc data_fn_igot = true := by decide +kernel

end RelaFields
