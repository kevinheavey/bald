import PltFields
import Control_bald_output_plt
import Control_bald_output_dyn_tables
import Control_bald_x86_retpoline

/-! Replay the i386 operand writes using the actual instruction widths,
table offsets and branch targets. The split table has distinct lazy and
indirect entries. Merged IBT measures its branch relative to PLT0. -/
open Observe Aeneas.Control.Data Relr.Dynamic.PltArch PltFields
open Control_bald_output_plt Control_bald_x86_retpoline
open Control_bald_output_dyn_tables (data_fn_splitWrite fn_splitWrite)
namespace PltI386
set_option maxRecDepth 8192

private def opcodes (t : Table) (push jump : Nat) (p j : Nat) : Option (List Int) := do
  let byte := fun pc ref => byteStore t pc (ElfExpr.reg ref) (ElfExpr.reg (ref+1)) (ElfExpr.reg (ref+2))
  return [← byte push p, ← byte jump j]

private def entryWords (bytes ops fields : List Int) : Option (List Int) := do
  let [a,b] := bytes | none
  let [push,jump] := ops | none
  let [slot,rel,disp] := fields | none
  return [a,b,slot,push,rel,jump,disp]

def classic (t template : Table) (pic : Bool) (got i plt : Nat) : Option (List Int) := do
  let bytes ← literals template "_1" .u8
  let ops ← opcodes t 35 37 178 193
  let fields ← wordsAt t [("(*_3).addr",plt),("(*_4).addr",got),("_109",i)]
    [(24,[111,115,114,116,113,117,112,118,110,122,121,123,120,124,119,126,127,128,125]),
     if pic then (29,[158,157]) else (33,[177,176]),(36,[191,190,192,189,188]),
     (38,[206,205,209,208,210,207,211,204,203])] [if pic then 157 else 176,188,203]
  entryWords bytes ops fields

private def indirect (t : Table) (bb : Nat) (p : String) (e : Observe.Math.Env) :
    Option (List Int) := do
  let some (.array [a,b]) := at? t bb p | none
  return [← ElfExpr.operand e a, ← ElfExpr.operand e b]

def merged (t : Table) (pic : Bool) (got i : Nat) : Option (List Int) := do
  let bytes ← indirect t 35 "_124" (← run t [] [(if pic then 33 else 34,[125])])
  let ops ← opcodes t 42 44 153 167
  let fields ← wordsAt t [("(*_4).addr",got),("_80",i),("_81",16+32*i)]
    [(29,[95,94,96,93,97,92]),if pic then (37,[134,132]) else (38,[136,137,138,135,132]),
     (43,[165,166,164,163]),(45,[181,182,180,179,183,178,177])] [132,163,177]
  entryWords bytes ops fields

def separate (t : Table) (pic : Bool) (got i plt : Nat) : Option (List Int) := do
  let bytes ← indirect t 63 "_214" (← run t [] [(if pic then 61 else 62,[215])])
  let ops ← opcodes t 83 88 273 289
  let fields ← wordsAt t [("(*_8).addr",plt),("(*_9).addr",got),("_152",i),("_39",4)]
    [(51,[155,154,158,159,157,161,162,160,163,156,171,174,175,173,176,177,172,178,170]),
     if pic then (68,[226,227,225,228,229,218]) else (69,[218]),
     (71,[236,235]),(84,[285]),(86,[286]),(87,[288,284,283]),(89,[301,303,304,302,300]),
     (90,[299])] [235,283,299]
  entryWords bytes ops fields

private def edge (t : Table) (entry : Nat) (e : Observe.Math.Env) (i opcode : Nat) :
    Option Int := do
  let [off,.int .u8 op,target] ← fieldArgs t 10 (ElfExpr.reg i) "()<usize, u8, u64>" | none
  guard (op == (opcode : Int))
  let j ← ElfExpr.operand e off
  let dst ← ElfExpr.operand e target
  let loopBody ← run t [("_60",j),("_62",dst),("_6",entry)]
    [(18,[71,74,76,75,77,73,78,72,70])]
  return (← loopBody.lookup "_70") % (2^32 : Nat)

def retpoline (t : Table) (pic : Bool) (plt entry : Nat) : Option (List Int) := do
  let len ← literal t (if pic then 6 else 8) "_14" .usize
  let e ← run t [("_5",plt),("_14",len),("_32",if pic then 0 else 1)]
    [(10,[35,31,39,41,42,40,45,46,44,48,49,50,47,53,54,52,55])]
  return [← edge t entry e 38 0xe8, ← edge t entry e 43 0xe9, ← edge t entry e 51 0xe9]

def matrix (picTemplate ret : Table) : Bool := Id.run do
  for pic in [false,true] do
    for i in ([0,1,32,0x200001] : List Nat) do
      for (plt,got) in ([(0,0),(0x1000,0xfffe),(0x8000000,0xfffffff0)] : List (Nat × Nat)) do
        let entry := plt + 16 + i*16
        let templ := if pic then picTemplate else data_fn_i386a
        let expected := fun ibt split =>
          some (Rust.x86 pic got i plt (if ibt && !split then plt + 16 + i*32 else entry)
            (Rust.x86Size ibt split))
        unless classic data_fn_i386Classic templ pic got i plt == expected false false &&
            merged data_fn_i386Ibt pic got i == expected true false &&
            separate data_fn_splitWrite pic got i plt == expected true true &&
            retpoline ret pic plt entry == some (Rust.retpoline pic plt entry) do return false
  return true

def check : IO Unit := do
  decisions "classic PIC" fn_i386Classic 1 (fun b => [(26,bit (b 0))]) (fun b => b 0)
    [(28,"::{promoted_const}<",true),(32,"::{promoted_const#1}<",false)]
    {entry := 26, stop := [35]} [26]
  decisions "merged IBT" fn_i386Ibt 1 (fun b => [(32,bit (b 0)),(36,bit (b 0))])
    (fun b => if b 0 then 0xa3 else 0x25)
    [(33,"163u8",0xa3),(34,"37u8",0x25)] {entry := 32,stop := [39]} [32]
  decisions "split IBT" fn_splitWrite 1 (fun b => [(60,bit (b 0))])
    (fun b => if b 0 then 0xa3 else 0x25)
    [(61,"163u8",0xa3),(62,"37u8",0x25)] {entry := 60,stop := [63]} [60]
  decisions "retpoline load" fn_ret 1 (fun b => [(2,bit (b 0))])
    (fun b => if b 0 then 7 else 6)
    [(6,"7usize",7),(8,"6usize",6)] {entry := 2,stop := [9]} [2]
  require fn_ret [(9,"~(move _34)"),(9,"::from"),(19,"::put32")]
  checkMutation "i386 PIC" (matrix data_fn_i386f data_fn_ret)
    (matrix (← splice data_fn_i386f "_1" .u8 1 0xa2) data_fn_ret)
  rejectChanges data_fn_ret (matrix data_fn_i386f)
    [(10,"_42",.binary (.add .panic) (.copy "_41" .u64) (.int .u64 33))]

end PltI386

def main : IO Unit := do
  PltI386.check
  IO.println "Checked classic, split and merged IBT, and retpoline i386 PLT operands."
