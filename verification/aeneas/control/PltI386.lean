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

private def opcodes (t : Table) (push jump : Nat) (p j : String) : Option (List Int) := do
  return [← literal t push p .u8, ← literal t jump j .u8]

private def entryWords (bytes ops fields : List Int) : Option (List Int) := do
  let [a,b] := bytes | none
  let [push,jump] := ops | none
  let [slot,rel,disp] := fields | none
  return [a,b,slot,push,rel,jump,disp]

def classic (t template : Table) (pic : Bool) (got i plt : Nat) : Option (List Int) := do
  let bytes ← literals template "_1" .u8
  let ops ← opcodes t 35 36 "(*_1)[copy _178]" "(*_1)[copy _191]"
  let fields ← wordsAt t [("(*_3).addr",plt),("(*_4).addr",got),("_109",i)]
    [(24,[111,115,114,116,113,117,112,118,110,122,121,123,120,124,119,126,127,128,125]),
     if pic then (29,[158,157]) else (33,[177,176]),(35,[189,188,190,187,186]),
     (36,[202,201,205,204,206,203,207,200,199])] [if pic then 157 else 176,186,199]
  entryWords bytes ops fields

private def indirect (t : Table) (bb : Nat) (p : String) (e : Observe.Math.Env) :
    Option (List Int) := do
  let some (.array [a,b]) := at? t bb p | none
  return [← ElfExpr.operand e a, ← ElfExpr.operand e b]

def merged (t : Table) (pic : Bool) (got i : Nat) : Option (List Int) := do
  let bytes ← indirect t 35 "_124" (← run t [] [(if pic then 33 else 34,[125])])
  let ops ← opcodes t 42 43 "(*_1)[copy _153]" "(*_1)[copy _165]"
  let fields ← wordsAt t [("(*_4).addr",got),("_80",i),("_81",16+32*i)]
    [(29,[95,94,96,93,97,92]),if pic then (37,[134,132]) else (38,[136,137,138,135,132]),
     (42,[163,164,162,161]),(43,[177,178,176,175,179,174,173])] [132,161,173]
  entryWords bytes ops fields

def separate (t : Table) (pic : Bool) (got i plt : Nat) : Option (List Int) := do
  let bytes ← indirect t 63 "_211" (← run t [] [(if pic then 61 else 62,[212])])
  let ops ← opcodes t 83 87 "(*_1)[copy _270]" "(*_1)[copy _284]"
  let fields ← wordsAt t [("(*_8).addr",plt),("(*_9).addr",got),("_149",i),("_36",4)]
    [(51,[152,151,155,156,154,158,159,157,160,153,168,171,172,170,173,174,169,175,167]),
     if pic then (68,[223,224,222,225,226,215]) else (69,[215]),
     (71,[233,232]),(83,[280]),(85,[281]),(86,[283,279,278]),(87,[294,296,297,295,293]),
     (88,[292])] [232,278,292]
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
