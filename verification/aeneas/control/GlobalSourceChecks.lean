import GlobalOverrides
import GlobalFallback

/-! Count the inputs to both resolvers by deleting operands one
by one. Also substitute plausible wrong inputs and exercise every
combination of fast dispatch and result flags. -/
open Aeneas.Control.Data Observe Control_bald_layout_assign_values
namespace GlobalEffects.Inputs

def sensitive (t : Table) (last : Nat) (accept : Table → Bool) : IO Nat := do
  unless accept t do throw (IO.userError "original resolver check failed")
  let mut n := 0
  for pc in [:last+1] do
    let some row := t.row? pc | continue
    for i in [:row.length] do
      unless accept (t.withRow pc (row.eraseIdx i)) do n := n+1
  return n

def changes : IO Unit := do
  rejectChanges data_fn_general lookup [
    (0,"_4",.use (.move "_3.1" .other)), (0,"_5",.use (.move "_3.0" .other)),
    (2,"_12",.other "&(*(*_1).files)[copy _16]"), (3,"_22",.use (.copy "_11.file" .other)),
    (5,"_25",.other "&_11.sym"), (12,"_38",.use (.copy "(_18 as variant core::option::Option::Some)._0.0" .other))]
  rejectChanges data_fn_placed placed [
    (0,"_9",.use (.copy "(*_1._0)" .other)),
    (3,"_4",.call "core::slice::{[T]}::get" [.move "_5" .other,.move "_8" .usize])]
  rejectChanges data_fn_discard (constant "DROPPED") [
    (0,"_1",.use (.read "bald_layout_placement::EH_FRAME_SEC" .other))]
  rejectChanges data_fn_general sources [
    (15,"_49",.use (.copy "(*_15).st_size" .u64)), (34,"_58",.use (.copy "_19" .other)),
    (45,"_81",.use (.copy "_52" .u64)), (50,"_94",.use (.copy "(*(*_1).layout).synthetic.igot_addr" .u64)),
    (51,"_90",resolved "_36"), (186,"_224",.use (.read (symbolValue ++ "ZERO") .other)),
    (411,"_238",.use (.copy "_235" .u64)), (445,"_292",.construct "bald_resolve_types::Definition" (some 4) []),
    (445,"_294",.use (.int .usize 0)), (445,"_297",.other "&mut (*_4)")]
  rejectChanges data_fn_general overrides [
    (259,"_610",.use (.int .usize 0)), (274,"_632",.binary .and (.move "_633" .u64) (.move "_634" .u64)),
    (276,"_648",.use (.copy "_622" .u64)), (377,"_803",.use (.copy "_797" .u64)),
    (378,"_803",.use (.copy "_796" .u64)), (579,"_468",.use (.copy "_448" .u64)),
    (590,"_489",.use (.copy "(*_487).size" .u64))]
  rejectChanges data_fn_isCopy isCopy [(0,"_4",.other "&(*(*_3)).address")]

def counts : IO (List Nat) := do
  return [← sensitive data_fn_general 12 lookup, ← sensitive data_fn_placed 4 placed,
    ← sensitive data_fn_pair 0 pair, ← sensitive data_fn_dropped 0 dropped,
    ← sensitive data_fn_discard 0 (constant "DROPPED"), ← sensitive data_fn_eh 0 (constant "EH_FRAME_SEC"),
    ← sensitive data_fn_general 615 sources, ← sensitive data_fn_general 591 overrides,
    ← sensitive data_fn_thumb 0 thumb, ← sensitive data_fn_stub 0 stub, ← sensitive data_fn_isCopy 0 isCopy]

end GlobalEffects.Inputs

open Aeneas.Control Observe.Contract GlobalEffects.Inputs
namespace GlobalEffects.Fast

def sample (k : Kind) (bits : Nat) : Tests where
  kind := k
  answer
    | .value "move _14" => bits.testBit 0
    | .value "move _16" => bits.testBit 1
    | .value "move _18" => bits.testBit 2
    | .variant "_21" => bits.testBit 3
    | .value "move _30" => bits.testBit 4
    | .value "move _90" => bits.testBit 5
    | .variant "_93" => bits.testBit 6
    | .variant "_113" => bits.testBit 7
    | _ => false

def casesAll : IO Unit := do
  for k in [Kind.section,.common,.linker,.absolute,.weak,.deferred,.dynamic,.discarded] do
    for bits in [:256] do
      let q := sample k bits
      let result : List Signal :=
        if k == .section && bits % 32 == 31 then
          if bits % 128 == 63 then [.direct,.error] else [.direct,.success]
        else if bits < 128 then [.delegate,.error] else [.delegate,.compact,.success]
      unless expected q == result && execute actual q.ask 91 0 == some result do
        throw (IO.userError s!"failed fast path for {repr k}, {bits}")

def changes : IO Unit := do
  rejectChanges data_fn_fast guards [
    (0,"_5",.use (.move "_3.0" .other)), (3,"_13",.use (.copy "(*_10).st_name" .u16)),
    (4,"_16",.binary .le (.move "_17" .u16) (.read "bald_elf_types::SHN_LORESERVE" .u16)),
    (6,"_18",.binary .eq (.move "_19" .u8) (.read "bald_elf_types::STT_GNU_IFUNC" .u8)),
    (9,"_28",.use (.copy "_17" .u16)), (11,"_33",.use (.copy "(*_29).offset" .other)),
    (38,"_90",.binary .ne (.move "_91" .u8) (.read "bald_elf_types::STT_TLS" .u8))]
  rejectChanges data_fn_fast fallback [
    (70,"_116",.use (.int .usize 0)), (70,"_118",.other "&mut (*_5)"), (70,"_119",.other "&mut (*_4)"),
    (73,"_111",.call (resolver ++ "resolve_fast::compact") [.move "_114" .other]),
    (76,"_121",.use (.move "_122" .other))]
  rejectChanges data_fn_compact compact [
    (2,"_9",.use (.copy "_2.name" .other)), (2,"_10",.other "&_2.symbol")]
  let counts := [← sensitive data_fn_fast 42 guards, ← sensitive data_fn_fast 76 fallback,
    ← sensitive data_fn_compact 3 compact]
  unless counts == [44,14,11] do
    throw (IO.userError s!"changed operand coverage in fast assignment: {counts}")
  IO.println s!"Rejected {counts.sum} typed deletions and 14 changed fast operands."

end GlobalEffects.Fast

def main : IO Unit := do
  GlobalEffects.Inputs.changes
  let ns ← GlobalEffects.Inputs.counts
  unless ns == [30,12,4,6,2,2,71,82,5,7,4] do
    throw (IO.userError s!"changed operand coverage in resolve_general: {ns}")
  IO.println s!"Rejected {ns.sum} typed deletions and 27 changed operands in resolve_general."
  GlobalEffects.Fast.changes
  GlobalEffects.Fast.casesAll
  IO.println "Checked all 2048 combinations of fast dispatch and result flags."
