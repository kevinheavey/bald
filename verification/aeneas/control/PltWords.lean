import PltFields
import Control_bald_output_plt
import Control_bald_output_plt_ppc64
import Control_bald_elf_ppc32
import Control_bald_elf_sparc64

/-! Address-forming instructions and literals outside the functional
patchers. Evaluate both sides of the TOC and PIC choices. -/
open Aeneas.Control.Data Observe Relr.Dynamic.PltArch PltFields
open Control_bald_output_plt Control_bald_output_plt_ppc64 Control_bald_elf_ppc32
namespace PltWords
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

def p32 (t scratch : Table) := addresses.all fun (pc,slot) => Id.run do
  let some rd := literal scratch 0 "_0" .u32 | return false
  return wordsAt t [("_1",pc),("_2",slot),("_8",rd)]
    [(0,[4,6,7,5,3]),(3,[30,29,28,33,32]),(4,[31]),(5,[27,38,37,36,40,39,35,43,42]),
     (6,[41]),(7,[34])] [27,34] == some (Rust.p32 pc slot)

def toc (t : Table) (descriptor : Bool) := addresses.all fun (base,slot) =>
  let e := [("_4",slot),("_5",base)]
  let path := if descriptor then
      [(0,[8,9,7]),(1,[20,19]),(2,[18]),(3,[17,24,23]),(4,[22]),(5,[21])]
    else [(0,[8,9,7]),(2,[21,20]),(3,[19]),(4,[18]),(5,[31,30]),(6,[29,28]),(7,[27])]
  wordsAt t e path (if descriptor then [17,21] else [18,27]) == some (Rust.toc descriptor base slot)

def power10 (t : Table) := addresses.all fun (pc,slot) =>
  wordsAt t [("_3",pc),("_4",slot)]
    [(8,[39,40,38]),(9,[48,47,46,45,44]),(10,[57,56,55,54])] [44,54] ==
    some (Rust.power10 pc slot)

def sparc (t : Table) := writes t [(3,"_15",.binary .or (.int .u32 0x30680000) (.move "_16" .u32))]

def power : IO Unit := do
  require fn_load [(0,"address_stub<bald_elf_ppc32::Slot, 36usize>")]
  require fn_v1 [(5,"::branch"),(6,"::put_all")]
  require fn_v2 [(8,"::branch"),(9,"::write32")]
  unless toc data_fn_v1 true && toc data_fn_v2 false do throw (IO.userError "PPC64 TOC fields")
  rejectChanges data_fn_scratch (p32 data_fn_address) [(0,"_0",.use (.int .u32 12))]
  rejectChanges data_fn_address (p32 · data_fn_scratch) [
    (3,"_28",.binary .or (.int .u32 0x3c0d0000) (.move "_29" .u32)),
    (5,"_39",.binary (.shl .panic) (.move "_40" .u32) (.int .i32 17))]
  rejectChanges data_fn_prefixed power10 [
    (9,"_44",.binary .or (.int .u32 0x04110000) (.move "_45" .u32))]
  rejectChanges Control_bald_elf_sparc64.data_fn_small sparc [
    (3,"_15",.binary .or (.int .u32 0x30690000) (.move "_16" .u32))]

def sh (pic : Bool) (template : Table) := [0,1,0x800,0x40000000].all fun i =>
  [0,0xfffffff8,0x100000000].all fun got => Id.run do
    let some (head :: _) := literals template "_1" .u16 | return false
    let entry := if pic then (24,[98,97]) else (28,[125,126,127,124,123])
    -- SH uses Elf32_Rela. Its size is also checked in the wire layout suite.
    let some fields := wordsAt data_fn_sh4 [("_62",i),("(*_8).addr",got),("_139",12)]
        [(19,[67,66,68,65,69,64]),entry,(30,[138,137]),(31,[141,136,135])]
        [if pic then 97 else 123,135] | return false
    return head :: fields == Rust.sh pic got i

def m68 (template : Table) := addresses.all fun (pc,slot) => Id.run do
  let some bytes := literals template "_1" .u8 | return false
  let some state := run data_fn_m68k [("(*_3).addr",pc),("_65",0),("(*_4).addr",slot),("_59",0)]
      [(23,[113,114,115,112,118,119,120,117,121,116,111])] | return false
  let some delta := state.lookup "_111" | return false
  let some word := wordsAt data_fn_m68word [("_2.2",delta)] [(0,[5,10,9])] [9] | return false
  return (bytes.drop 6).take 4 ++ word == Rust.m68 pc slot

def s390 (t : Table) := writes t [
  (1,"_6",.cast .i64 (.move "_7" .u64)),
  (1,"_5",.binary (.shr .panic) (.move "_6" .i64) (.int .i32 1)),
  (1,"_0",.cast .u32 (.move "_5" .i64))]

theorem starts :
    (literals data_fn_s390b "_1" .u8).map (·.take 2) = some (Rust.s390 0 0 |>.take 2) := by
  decide +kernel

def literalsAndBranches : IO Unit := do
  require fn_sh4 [(30,"::reloc_entry_size")]
  decisions "SH PIC" fn_sh4 1 (fun b => [(22,bit (b 0))]) (fun b => b 0)
    [(23,"::write_plt_sh4::{promoted_const}<",true),
     (26,"::write_plt_sh4::{promoted_const#1}<",false)] {entry := 22, stop := [30]} [22]
  unless sh false data_fn_shA do throw (IO.userError "SH absolute literals")
  checkMutation "SH mov.l" (sh true data_fn_shC)
    (sh true (← splice data_fn_shC "_1" .u16 0 0xd003))
  checkMutation "m68k indirect jump" (m68 data_fn_m68b)
    (m68 (← splice data_fn_m68b "_1" .u8 7 0xfa))
  rejectChanges data_fn_s390word s390 [
    (1,"_5",.binary (.shr .panic) (.move "_6" .i64) (.int .i32 2))]

end PltWords

def main : IO Unit := do
  PltWords.power
  PltWords.literalsAndBranches
  IO.println "Checked PowerPC, SPARC, SH, m68k and s390x PLT fields and mutations."
