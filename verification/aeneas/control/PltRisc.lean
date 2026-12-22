import PltFields
import Control_bald_output_plt
import Control_bald_aarch64_encoding
import Control_bald_riscv_encoding
import Control_bald_elf_loongarch

/-! Check the opcodes, registers and caller choices supplied to the
functional RISC-V, LoongArch and ARM proofs. For ARM32, also replay
the ordinary and long instruction sequences from typed writes. -/
open Aeneas.Control.Data Observe PltFields Relr.Dynamic.PltArch
open Control_bald_output_plt
namespace PltRisc
set_option maxRecDepth 8192
set_option maxHeartbeats 4400000

def rvEntry (t : Table) := writes t [
  (0,"_9",.use (.copy "_5" .u64)),(0,"_8",.cast .i64 (.move "_9" .u64)),
  (0,"_11",.use (.copy "_4" .u64)),(0,"_10",.cast .i64 (.move "_11" .u64)),
  (0,"_12",.binary (.sub .panic) (.copy "_8" .i64) (.copy "_10" .i64)),
  (0,"_7",.use (.move "_12" .i64)),
  (0,"_13",.use (.copy "(*(*_1)._0)" .bool)),(0,"_14",.use (.copy "(*(*_1)._1)" .bool)),
  (0,"_6",.call "bald_riscv_encoding::plt_entry" [.move "_7" .i64,.move "_13" .bool,.move "_14" .bool]),
  (1,"_18",.use (.copy "_6" .other)),
  (10,"_28",.use (.copy "_23" .usize)),
  (10,"_29",.binary (.mul .panic) (.copy "_28" .usize) (.int .usize 4)),
  (10,"_27",.use (.move "_29" .usize)),(10,"_30",.use (.copy "_24" .u32)),
  (10,"_25",.call "bald_binary_read::endian::ByteOrder::put_at"
    [.move "_26" .other,.move "_27" .usize,.move "_30" .u32])]

def rvHeader (t : Table) := writes t [
  (1,"_13",.use (.copy "_8" .bool)),
  (2,"_12",.construct "()<u32, u32>" none [.int .u32 0x235313,.int .u32 0x42a283]),
  (3,"_12",.construct "()<u32, u32>" none [.int .u32 0x135313,.int .u32 0x82b283]),
  (4,"_21",.use (.copy "_4" .bool)),
  (6,"_26",.use (.copy "_8" .bool)),
  (7,"_25",.use (.int .u32 0xe2383)),(8,"_25",.use (.int .u32 0xe3383)),
  (13,"_36",.use (.copy "_8" .bool)),
  (14,"_35",.use (.int .u32 0x3ae03)),(15,"_35",.use (.int .u32 0x3be03)),
  (28,"_72",.other "&_8"),(28,"_73",.other "&_4")] &&
  match at? t 28 "_71" with
  | some (.construct _ none [.move "_72" .other,.move "_73" .other]) => true
  | _ => false

/-- A landing pad moves the PC of AUIPC forward by one instruction.
Only the padded sequence adjusts the distance and jumps through t2. -/
def rvWords (t : Table) := writes t [
  (0,"_4",.use (.copy "_3" .bool)),
  (1,"_6",.use (.copy "_1" .i64)),
  (1,"_7",.cast .i64 (.read "bald_riscv_encoding::PAD_SIZE" .u64)),
  (1,"_5",.call "core::num::{i64}::wrapping_sub" [.move "_6" .i64,.move "_7" .i64]),
  (2,"_9",.use (.copy "_5" .i64)),
  (2,"_8",.call "bald_riscv_encoding::patch_hi20" [.int .u32 0x397,.move "_9" .i64]),
  (3,"_12",.use (.copy "_2" .bool)),
  (4,"_11",.use (.int .u32 0x3a383)),(5,"_11",.use (.int .u32 0x3b383)),
  (6,"_13",.use (.copy "_5" .i64)),
  (6,"_10",.call "bald_riscv_encoding::patch_lo12_i" [.move "_11" .u32,.move "_13" .i64]),
  (7,"_0",.array [.int .u32 0x17,.move "_8" .u32,.move "_10" .u32,.int .u32 0x38367]),
  (8,"_15",.use (.copy "_1" .i64)),
  (8,"_14",.call "bald_riscv_encoding::patch_hi20" [.int .u32 0xe17,.move "_15" .i64]),
  (9,"_18",.use (.copy "_2" .bool)),
  (10,"_17",.use (.int .u32 0xe2e03)),(11,"_17",.use (.int .u32 0xe3e03)),
  (12,"_19",.use (.copy "_1" .i64)),
  (12,"_16",.call "bald_riscv_encoding::patch_lo12_i" [.move "_17" .u32,.move "_19" .i64]),
  (13,"_0",.array [.move "_14" .u32,.move "_16" .u32,.int .u32 0xe0367,.int .u32 0x13])]

def carry (t : Table) := writes t [
  (0,"_8",.binary (.add .panic) (.copy "_7" .i64) (.int .i64 2048)),
  (0,"_11",.binary (.shl .panic) (.move "_12" .u32) (.int .i32 12))]

def template (head : Int) : Rhs := .array [
  .int .u32 head,.int .u32 0x28c001ef,.int .u32 0x4c0001ed,.read "bald_elf_loongarch::BREAK" .u32]

def adr (t : Table) := writes t [(0,"_9",.binary .and (.move "_10" .u32) (.int .u32 3))]

def registers (t : Table) := writes t [
  (29,"_131",.construct "()<u32, u64, u64>" none [.int .u32 16,.move "_132" .u64,.move "_139" .u64]),
  (30,"_142",.construct "()<u32, u32, u64>" none [.int .u32 17,.int .u32 16,.move "_143" .u64]),
  (31,"_146",.construct "()<u32, u32, u64>" none [.int .u32 16,.int .u32 16,.move "_147" .u64]),
  (32,"_128",.array [.move "_129" .u32,.move "_140" .u32,.move "_144" .u32]),
  (34,"_115[copy _158]",.use (.int .u32 0xd61f0220))]

theorem arguments :
    rvEntry data_fn_rvEntry && rvHeader data_fn_riscv &&
    rvWords Control_bald_riscv_encoding.data_fn_rvWords &&
    carry Control_bald_riscv_encoding.data_fn_hi20 &&
    writes Control_bald_elf_loongarch.data_fn_entry [(0,"_0",template 0x1a00000f)] &&
    adr Control_bald_aarch64_encoding.data_fn_adr && registers data_fn_arm64 := by decide +kernel

def armFields (t : Table) : Bool := Id.run do
  let some (.call "bald_binary_read::endian::ByteOrder::put_at" [_,_,.int .u32 thumb]) :=
    at? t 19 "_94" | return false
  for d in [0,1,0xfff,0x1000,0x12abcde,0xfffffff,0x10000000,0xf1234567,0xffffffff] do
    let pc := 0x1000
    let slot := (pc + 12 + d) % 2^32
    let some e := run t [("_77",slot),("_67",pc+4)]
        [(18,[88,90,91,89,87]),(19,[86,93,92])] | return false
    let some long := wordsAt t e [(21,[106,105,104]),(22,[115,114,113,112]),
      (23,[124,123,122,121]),(24,[132,131,130])] [104,112,121,130] | return false
    unless thumb :: long == Rust.arm true pc slot do return false
    if d < 2^28 then
      let some short := wordsAt t e [(27,[139,138,137,143,142,141,140,146,145,144])]
          [137,140,144] | return false
      unless thumb :: short == Rust.arm false pc slot do return false
  return true

private def pair (n : Int) (p : String) : Rhs :=
  .construct "()<u32, u32>" none [.int .u32 n,.move p .u32]

def split (t : Table) := writes t [
  (14,"_29",pair 0xe28fc000 "_30"),(15,"_33",pair 0xe24fc000 "_34"),
  (29,"_53",pair 0xe28cc000 "_54"),(30,"_55",pair 0xe24cc000 "_56"),
  (52,"_99",.binary .le (.move "_100" .u32) (.int .u32 4095)),
  (53,"_103",.binary .ge (.move "_104" .i32) (.int .i32 0)),
  (54,"_102",.use (.int .u32 0xe5bcf000)),(55,"_102",.use (.int .u32 0xe53cf000)),
  (56,"_114",.call "core::num::{i32}::unsigned_abs" [.move "_115" .i32]),
  (57,"_112",.binary .or (.move "_113" .u32) (.move "_114" .u32)),
  (57,"_105",.array [.move "_106" .u32,.move "_109" .u32,.move "_112" .u32])]

def check : IO Unit := do
  sequences "RISC-V header" fn_riscv 2
    (fun b => [(1,bit (b 0)),(4,bit (b 1)),(6,bit (b 0)),(13,bit (b 0))])
    (fun b => [if b 0 then 4 else 8,
      if b 1 then (if b 0 then 0xe2383 else 0xe3383) else (if b 0 then 0x3ae03 else 0x3be03)])
    [(2,"2315027u32",4),(3,"1266451u32",8),(7,"926595u32",0xe2383),(8,"930691u32",0xe3383),
     (14,"241155u32",0x3ae03),(15,"245251u32",0x3be03)]
    {entry := 1,stop := [19]} [1,4,6,13]
  decisions "RISC-V PLT entry" Control_bald_riscv_encoding.fn_rvWords 2
    (fun b => [(0,bit (b 1)),(3,bit (b 0)),(9,bit (b 0))])
    (fun b => if b 1 then (if b 0 then 0x3a383 else 0x3b383) else (if b 0 then 0xe2e03 else 0xe3e03))
    [(4,"238467u32",0x3a383),(5,"242563u32",0x3b383),
     (10,"929283u32",0xe2e03),(11,"933379u32",0xe3e03)]
    {stop := [14]} [0,3,9]
  require fn_loongEntry [(0,"::plt_entry")]
  require fn_arm [(26,"const 28i32"),(26," < move")]
  decisions "ARM32 form" fn_arm 2 (fun b => [(20,bit (b 0)),(26,bit (b 1))])
    (fun b => if b 0 then 4 else if b 1 then 3 else 0)
    [(21,"3801072128u32",4),(27,"3801073152u32",3),(28,"::arm_plt_split",0)]
    {entry := 20,stop := [22,29,31]} [20,26]
  sequences "ARM32 final offset" fn_armSplit 2 (fun b => [(52,bit (b 0)),(53,bit (b 1))])
    (fun b => if b 0 then [Rust.armLast (if b 1 then 1 else -1)] else [])
    [(54,"3854364672u32",0xe5bcf001),(55,"3845976064u32",0xe53cf001)]
    {entry := 52,stop := [56,65]} [52,53]
  rejectChanges data_fn_arm armFields [(23,"_121",.binary .or (.int .u32 0xe28ccb00) (.move "_122" .u32))]
  rejectChanges data_fn_armSplit split [(15,"_33",pair 0xe28fc000 "_34")]
  rejectChanges data_fn_rvEntry rvEntry [
    (0,"_12",.binary (.sub .panic) (.copy "_10" .i64) (.copy "_8" .i64)),
    (10,"_29",.binary (.mul .panic) (.copy "_28" .usize) (.int .usize 8))]
  rejectChanges data_fn_riscv rvHeader [(28,"_73",.other "&_8")]
  rejectChanges Control_bald_riscv_encoding.data_fn_rvWords rvWords [
    (1,"_5",.use (.copy "_1" .i64)),
    (7,"_0",.array [.int .u32 0x13,.move "_8" .u32,.move "_10" .u32,.int .u32 0x38367]),
    (13,"_0",.array [.move "_14" .u32,.move "_16" .u32,.int .u32 0xe0167,.int .u32 0x13])]
  rejectChanges Control_bald_riscv_encoding.data_fn_hi20 carry [
    (0,"_8",.binary (.add .panic) (.copy "_7" .i64) (.int .i64 1024)),
    (0,"_11",.binary (.shl .panic) (.move "_12" .u32) (.int .i32 11))]
  rejectChanges Control_bald_aarch64_encoding.data_fn_adr adr [
    (0,"_9",.binary .and (.move "_10" .u32) (.int .u32 1))]
  rejectChanges Control_bald_elf_loongarch.data_fn_entry
    (fun t => writes t [(0,"_0",template 0x1a00000f)]) [(0,"_0",template 0x1a000010)]

end PltRisc

def main : IO Unit := do
  PltRisc.check
  IO.println "Checked ARM, RISC-V and LoongArch PLT callers, instruction fields and branch mutations."
