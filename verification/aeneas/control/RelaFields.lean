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
  iplt := data_fn_iplt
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
`TlsRecords` there has the relocations of thread-local entries, and `FlowSlots` the loop that writes them. -/
def elsewhere : Request → Bool
  | .jump .. | .jumpMarked .. | .ibt .. | .ibtMarked .. | .tp .. | .tpLocal .. | .dtp .. | .moduleId .. | .moduleOff .. | .own .. | .ld .. | .desc .. | .descLocal .. => true
  | _ => false

def read (s : Sources) : Request → Option (List Nat)
  | .copy site sym => fields s.copy [("_2.0",site), ("_2.1",sym)]
      [(0,[3,4,5,8,7,10]), (1,[9,6])] 1 0
  | .iplt got i resolver => fields s.iplt [("(*_29).addr",got), ("_55",i), ("_56",resolver)]
      [(17,[22]), (31,[59,62,61,63,64,60,65,58,67]), (32,[66,70,69])] 32 57
  | .ifunc got i resolver => fields s.ifunc [("(*_12).addr",got), ("_26",i), ("_27",resolver)]
      [(8,[16]), (17,[35,38,37,39,40,36,41,34,43]), (18,[42,46,45])] 18 33
  | .indirect got offset resolver => fields s.ifunc
      [("_3.got_addr",got), ("_72",offset), ("(*_3.iplt_resolvers)[copy _121]",resolver)]
      [(71,[110,111,112,109]), (74,[117]), (75,[113]), (77,[120,119])] 77 108
  | .relative site resolver => fields s.dynamic [("_269",site), ("_270",resolver)]
      [(180,[272]), (183,[277]), (184,[273]), (185,[279])] 185 271
  | .tpWord site a => fields s.dynamic [("_231",site), ("_232",a)]
      [(210,[234,236]), (211,[235,238])] 211 233
  | .jump .. | .jumpMarked .. | .ibt .. | .ibtMarked .. | .tp .. | .tpLocal .. | .dtp .. | .moduleId .. | .moduleOff .. | .own .. | .ld .. | .desc .. | .descLocal .. => none
  | .fast got offset sym => do
    let e ← trace s.tls [("_3.got_addr",got)] [(9,[23,24])]
    let some [base,kind] := fieldArgs s.tls 10 "_22" "()<u64, u32>" | none
    fields s.fast [("_7",← operand e base), ("_55",offset), ("_72",sym), ("_8",← operand e kind)]
      [(26,[66,67,68,65]), (28,[71]), (29,[70,77,76]), (30,[69])] 30 64

theorem constructors (r : Request) (here : elsewhere r = false) : read {} r = some (Mir.fields r) := by
  cases r <;> first | rfl | cases here

end RelaFields
