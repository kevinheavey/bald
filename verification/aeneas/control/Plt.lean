import RelaFields
import DynPltX86Mir
import Decision
import Control_bald_elf_abi

/-! Byte and location checks for x86-64 classic and split IBT PLTs.
Classic writes must tile each stub, in order. Split writes patch the
literal arrays at the extracted offsets. The input index fits u32 and
the successful, fully backed branches supply all section bases. -/
open Aeneas.Control.Data Control_bald_output_dyn_tables Control_bald_elf_types
open Observe Observe.Math Relr Relr.Dynamic.PltX86 ElfExpr
open RelaFields (classicPath put)
open Control_bald_output_plt (fn_writeRel data_fn_writeRel)
open Control_bald_elf_abi (data_fn_narrow)

set_option maxRecDepth 8192
set_option maxHeartbeats 12000000

namespace Stub

abbrev Piece := Nat × List Nat

def byte (t : Table) (pc ref : Nat) (e : Env) : Option Piece := do
  let .ofNat n ← byteStore t pc (reg ref) (reg (ref+1)) (reg (ref+2)) | none
  return (← e.lookup (reg (ref+2)), [n])

def word (t : Table) (pc i : Nat) (e : Env) : Option Piece := do
  let .call "bald_binary_read::endian::ByteOrder::put_at" [_,p,.move v .u32] ← at? t pc (reg i) | none
  return (← operand e p, octets 4 (← e.lookup v))

def padding (t : Table) (e : Env) : Option Piece := do
  let some [a,b] := fieldArgs t 16 "_86" "core::ops::range::Range<usize>" | none
  let .call "core::slice::{[T]}::fill" [_,.int .u8 (.ofNat n)] ← at? t 17 "_82" | none
  let lo ← operand e a
  return (lo, List.replicate ((← operand e b) - lo) n)

def tile (pieces : List Piece) : Option (List Nat) := do
  let mut out := []
  for (pos,bytes) in pieces do
    guard (out.length == pos)
    out := out ++ bytes
  guard (out.length == 16)
  return out

def header (t : Table) (v : Bases) : Option (List Nat) := do
  let e ← trace t (("_29",0) :: RelaFields.addresses v.got v.plt) [
    (10,[34]), (11,[38,39,37]),
    (12,[43,44,42,49,48,50,47,53,52,54,51,55,46,45]),
    (13,[59,60,58]), (14,[64,65,63]),
    (15,[69,70,68,75,74,76,73,79,78,80,77,81,72,71]),
    (16,[88,89,87,91,92,90])]
  tile [← byte t 10 32 e, ← byte t 11 35 e, ← word t 12 40 e, ← byte t 13 56 e,
    ← byte t 14 61 e, ← word t 15 66 e, ← padding t e]

def entry (t : Table) (v : Bases) (i : Nat) : Option (List Nat) := do
  let e ← trace t (("_121",0) :: ("_101",i) :: RelaFields.addresses v.got v.plt)
    (classicPath ++ [
      (27,[133]), (28,[137,138,136]), (29,[142,143,141,147,146,150,149,151,148,152,145,144]),
      (30,[156,157,155]), (31,[161,162,160,164,163]), (32,[168,169,167]),
      (33,[173,174,172,178,177,181,180,182,179,183,176,175])])
  tile [← byte t 27 131 e, ← byte t 28 134 e, ← word t 29 139 e, ← byte t 30 153 e,
    ← word t 31 158 e, ← byte t 32 165 e, ← word t 33 170 e]

theorem headerBytes (v : Bases) : header data_fn_classic v = some (Mir.header v false) := by rfl
theorem entryBytes (v : Bases) (i : Nat) : entry data_fn_classic v i = some (Mir.entry v i false) := by rfl

def patch (t : Table) (pc i : Nat) (pieces : List Piece) : Option (List Nat) := do
  let .array args ← at? t pc (reg i) | none
  let mut out ← args.mapM fun a => match a with
    | .int .u8 (.ofNat n) => some n
    | _ => none
  guard (out.length == 16)
  for (pos,bytes) in pieces do
    guard (pos + bytes.length ≤ 16)
    out := out.take pos ++ bytes ++ out.drop (pos + bytes.length)
  return out

def split (v : Bases) (i : Nat) : Env :=
  [("_59",i), ("(*_5).addr",v.bound), ("(*_6).addr",v.plt), ("(*_7).addr",v.got)]
def splitPath : Trace := [(18,[62,61,65,66,64,68,69,67,70,63,72,74,75,73,76,71,78,81,82,80,83,79,84,77])]

def splitHeader (t : Table) (v : Bases) : Option (List Nat) := do
  let e ← trace t (split v 0) [(2,[22,21]), (3,[24,25,23,20]), (4,[19]),
    (5,[32,31]), (6,[34,35,33,30]), (7,[29])]
  patch t 2 15 [← word t 4 16 e, ← word t 7 26 e]

def splitEntry (t : Table) (v : Bases) (i : Nat) : Option (List Nat) := do
  let e ← trace t (split v i) (splitPath ++ [(18,[91,93,94,92,90]), (19,[89])])
  patch t 18 85 [← word t 19 86 e]

def tailCode (t : Table) (v : Bases) (i : Nat) : Option (List Nat) := do
  let e ← trace t (split v i) (splitPath ++ [(24,[119,118]), (25,[125,127,128,126,124]), (26,[123])])
  patch t 24 114 [← word t 24 115 e, ← word t 26 120 e]

def low (x y : Nat) := (x + 2^64 - y) % 2^64 % 2^32
theorem narrow (x y : Nat) : low x y = disp x y :=
  Nat.mod_mod_of_dvd _ (by decide : 2^32 ∣ (2^64 : Nat))

theorem splitHeaderBytes (v : Bases) (fit : v.got + 16 < 2^64) :
    splitHeader data_fn_split v = some (Mir.header v true) := by
  change some ([255,53] ++ octets 4 (low ((v.got + 8) % 2^64) (v.plt + 6)) ++ [255,37] ++
    octets 4 (low ((v.got + 16) % 2^64) (v.plt + 12)) ++ [144,144,144,144]) = _
  rw [Nat.mod_eq_of_lt (show v.got + 8 < 2^64 by omega), Nat.mod_eq_of_lt fit, narrow, narrow]
  rfl

theorem splitBytes (v : Bases) (i : Nat) : splitEntry data_fn_split v i = some (Mir.entry v i true) := by
  change some ([243,15,30,250,255,37] ++ octets 4 (low (v.got + (3+i)*8) (v.bound + i*16 + 10)) ++
    [102,15,31,68,0,0]) = _
  rw [narrow]
  rfl

theorem tailBytes (v : Bases) (i : Nat) (fit : i < 2^32) : tailCode data_fn_split v i = some (Mir.tailCode v i) := by
  change some ([243,15,30,250,104] ++ octets 4 (i % 2^32) ++ [233] ++
    octets 4 (low v.plt (v.plt + 16 + i*16 + 14)) ++ [102,144]) = _
  rw [narrow, Nat.mod_eq_of_lt fit]
  rfl


def rows (t : Table) (v : Bases) (i sym : Nat) (marked : Bool) : Option (List Nat) := do
  let kind ← constant data_fn_jumpNum .u32
  fields t (("_166",sym) :: ("bald_elf_types::R_X86_64_JUMP_SLOT",kind) :: split v i)
    (splitPath ++ [(35,[162]), (37,[165]), (38,[164,170]), (39,[163])] ++
      if marked then [(40,[174,173,175,171])] else [(41,[171])]) 42 161

theorem splitFields (v : Bases) (i sym : Nat) (marked : Bool) :
    rows data_fn_split v i sym marked = some (Mir.fields v i sym marked true) := by
  cases marked <;> rfl

theorem classicFields (v : Bases) (i sym : Nat) (marked : Bool) :
    RelaFields.jump {} v.got i sym (if marked then v.plt else 0) false marked =
      some (Mir.fields v i sym marked false) := by
  cases marked <;> rfl

/-- Check that the architecture passed to jump_slot is the same one
used by put_reloc and the output buffer comes from the caller. -/
def jumpArgs (t : Table) (pc dest row : Nat) (arch : String) :=
  writes t [
    (pc-1,reg (row+2),.use (.copy arch .other)),
    (pc-1,reg row,.call "bald_output_plt::{bald_output_plt::PltSymbols<'_0>}::jump_slot"
      [.move (reg (row+1)) .other,.move (reg (row+2)) .other,.move (reg (row+3)) .other,
       .move (reg (row+4)) .u64,.move (reg (row+5)) .i64]),
    (pc,reg (dest+1),.other "&two-phase-mut (*_1)")]

theorem callers :
    writes data_fn_classic [
      (0,"_7",.use (.copy "_3[const 0usize]" .other)),
      (0,"_8",.use (.copy "_3[const 1usize]" .other)),
      (0,"_9",.use (.copy "_3[const 2usize]" .other)),
      (0,"_10",.use (.copy "_6" .bool)),
      (1,"_13",.other "&(*_7)"),(1,"_14",.other "&(*_8)"),(1,"_15",.other "&(*_9)"),
      (1,"_0",.call "bald_output_dyn_tables::plt::write_x86_64_ibt" [
        .move "_11" .other,.move "_12" .other,.move "_13" .other,.move "_14" .other,
        .move "_15" .other,.move "_16" .u64,.move "_17" .bool]),
      (3,"_19",.use (.constant "const X32")),
      (4,"_18",.construct "bald_elf_types::Arch" (some 22) []),
      (5,"_18",.construct "bald_elf_types::Arch" (some 0) [])] &&
    writes data_fn_ibt [
      (0,"_9",.use (.constant "const X32")),
      (1,"_8",.construct "bald_elf_types::Arch" (some 22) []),
      (2,"_8",.construct "bald_elf_types::Arch" (some 0) [])] &&
    jumpArgs data_fn_classic 41 209 202 "_18" &&
    jumpArgs data_fn_ibt 42 228 221 "_8" := by decide +kernel

/-- On the ELF64 path put_reloc advances the cursor after copying one record.
Wire.lean checks the branch, copy and update order. -/
def recordWidth (t : Table) : Option Nat := do
  let .binary (.add .panic) (.copy "(*_4)" .usize) (.int .usize (.ofNat n)) ←
    at? t 46 "_21" | none
  guard (writes t [
    (43,"_13",.use (.copy "(*_4)" .usize)), (43,"_15",.use (.copy "(*_4)" .usize)),
    (43,"_16",.binary (.add .panic) (.copy "_15" .usize) (.int .usize n)),
    (43,"_14",.use (.move "_16" .usize)),
    (43,"_12",.construct "core::ops::range::Range<usize>" none [.move "_13" .usize,.move "_14" .usize]),
    (44,"_20",.other "&_5"), (44,"_19",.other "&(*_20)"),
    (44,"_18",.call "bytemuck::bytes_of" [.move "_19" .other]),
    (45,"_8",.call "core::slice::{[T]}::copy_from_slice" [.move "_9" .other,.move "_17" .other]),
    (46,"(*_4)",.use (.move "_21" .usize))])
  return n

/-- Successful ELF32 RELA writes advance by the length returned by put_reloc32. -/
def recordWidth32 (t narrow : Table) : Option Nat := do
  let .construct "core::result::Result<usize, bald_elf_abi::Elf32RangeError>" (some 0)
      [.int .usize (.ofNat n)] ← at? narrow 7 "_0" | none
  guard (writes t [
    (4,"_32",.use (.copy "(*_4)" .usize)),
    (4,"_34",.use (.copy "(*_4)" .usize)),
    (4,"_35",.binary (.add .panic) (.copy "_34" .usize) (.int .usize n)),
    (4,"_33",.use (.move "_35" .usize)),
    (4,"_31",.construct "core::ops::range::Range<usize>" none [.move "_32" .usize,.move "_33" .usize]),
    (5,"_37",.other "&_5"),(5,"_36",.other "&(*_37)"),
    (5,"_26",.call "bald_elf_abi::put_reloc32" [.move "_27" .other,.move "_36" .other,.bool true]),
    (8,"_40",.use (.copy "(_25 as variant core::ops::control_flow::ControlFlow::Continue)._0" .usize)),
    (8,"_24",.use (.copy "_40" .usize)),
    (8,"_41",.binary (.add .panic) (.copy "(*_4)" .usize) (.copy "_24" .usize)),
    (8,"(*_4)",.use (.move "_41" .usize))])
  return n

def cursor (start step : Nat) : Nat → Nat
  | 0 => start
  | i+1 => cursor start step i + step

theorem cursor_eq (start step i : Nat) : cursor start step i = start + i * step := by
  induction i with
  | zero => simp [cursor]
  | succ i ih => rw [cursor, ih, Nat.succ_mul, Nat.add_assoc]

def relOffset (t : Table) (rel i : Nat) (ibt x32 : Bool) : Option Nat := do
  let init ← if ibt then do
      let e ← trace t [("(*_5).offset",rel)] [(3,[12,11]),(4,[10])]
      e.lookup "_10"
    else do
      let e ← trace t [("(*_9).offset",rel)] [(6,[22,21]),(7,[20])]
      e.lookup "_20"
  let step ← if x32 then recordWidth32 data_fn_writeRel data_fn_narrow else recordWidth data_fn_writeRel
  return cursor init step i

theorem relOffsets (rel i : Nat) (ibt x32 : Bool) :
    relOffset (if ibt then data_fn_ibt else data_fn_classic) rel i ibt x32 =
      some (rel + i * (if x32 then 12 else 24)) := by
  cases ibt <;> cases x32 <;> exact congrArg some (cursor_eq rel _ i)

def locations (t : Table) (f v : Bases) (i : Nat) : Option (List Nat × Nat) := do
  let rel ← relOffset t f.rel i false false
  let e ← trace t [("_101",i), ("(*_7).offset",f.plt)]
    [(9,[31,30]), (10,[29]), (25,[124,128,127,129,126,130,125,123]), (26,[122]), (27,[121])]
  let (got,cold) ← RelaFields.gotWord {classic := t} f.got v.plt i false
  return ([← e.lookup "_29", ← e.lookup "_121", got, rel],cold)

def splitLocations (t : Table) (f v : Bases) (i : Nat) : Option (List Nat × Nat) := do
  let e ← trace t ([("(*_5).offset",f.bound), ("(*_6).offset",f.plt),
    ("(*_7).offset",f.got), ("(*_8).offset",f.rel)] ++ split v i)
    ([(8,[38,37]), (9,[36])] ++ splitPath ++ [
      (20,[98,100,101,99,97]), (21,[96]), (22,[95]), (27,[133,132]),
      (28,[135,136,134,131]), (29,[130]), (30,[129]),
      (32,[154,157,158,156,159,155,153]), (33,[152]), (34,[151,160]),
      (42,[179,181,182,180,178]), (43,[177]), (44,[176])])
  let (got,cold) ← put t e 34 149
  return ([← e.lookup "_36", ← e.lookup "_95", ← e.lookup "_129", got, ← e.lookup "_176"],cold)

theorem classicOffsets (f v : Bases) (i : Nat) : locations data_fn_classic f v i =
    some (Mir.locations f i false, Mir.cold v i false) := by
  have off : relOffset data_fn_classic f.rel i false false = some (f.rel + i*24) :=
    relOffsets f.rel i false false
  unfold locations
  rw [off]
  rfl

theorem splitOffsets (f v : Bases) (i : Nat) : splitLocations data_fn_split f v i =
    some (Mir.locations f i true, Mir.cold v i true) := by rfl

/-- The first GOT word holds the dynamic section address. -/
theorem dynamic (off addr : Nat) :
    (do let e ← trace data_fn_classic [("(*_8).offset",off), ("_4",addr)] [(7,[27,26]), (8,[25,28])]
        put data_fn_classic e 8 23) = some (off,addr) ∧
    (do let e ← trace data_fn_ibt [("(*_4).offset",off), ("_6",addr)] [(4,[17,16]), (5,[15,18])]
        put data_fn_ibt e 5 13) = some (off,addr) ∧
    (do let e ← trace data_fn_split [("(*_7).offset",off), ("_4",addr)] [(0,[13,12]), (1,[11,14])]
        put data_fn_split e 1 9) = some (off,addr) := ⟨rfl,rfl,rfl⟩

/-- Both callers pass their mutable cursor and the just-built JUMP_SLOT record. -/
def sink (t : Table) (pc dest : Nat) (arch cursor record : String) : Bool :=
  writes t [
    (pc,reg (dest+2),.use (.copy arch .other)),
    (pc,reg (dest+5),.other ("&mut " ++ cursor)),
    (pc,reg (dest+4),.other ("&two-phase-mut (*" ++ reg (dest+5) ++ ")")),
    (pc,reg (dest+6),.use (.copy record .other)),
    (pc,reg dest,.call "bald_output_plt::put_reloc" [
      .move (reg (dest+1)) .other,.move (reg (dest+2)) .other,.move (reg (dest+3)) .other,
      .move (reg (dest+4)) .other,.move (reg (dest+6)) .other])]

theorem widths :
    sink data_fn_classic 41 209 "_18" "_20" "_202" &&
    sink data_fn_ibt 42 228 "_8" "_10" "_221" &&
    recordWidth data_fn_writeRel == some 24 &&
    recordWidth32 data_fn_writeRel data_fn_narrow == some 12 &&
    writes data_fn_split [
      (42,"_182",.binary (.mul .panic) (.copy "_181" .u64) (.int .u64 24)),
      (44,"_191",.binary (.add .panic) (.copy "_190" .usize) (.int .usize 24)),
      (44,"_189",.use (.move "_191" .usize))] := by decide +kernel

def checkLoops : IO Unit := do
  require fn_payloads [(32,"::write_x86_64<"),(205,"::write_x86_64<")]
  require fn_classic [(1,", X32>(")]
  for x32 in [false,true] do
    rejectExchange fn_payloads 29 "X86_64" "X32" [[x32]]
      [(32,", false>(",false),(205,", true>(",true)]
      {entry := 29,stop := [32,205],
       choices := [[(29,arm x32 "X32" "X86_64"),(30,"false"),(184,"false")]]}
  decisions "x86-64 PLT dispatch" fn_classic 1 (fun b => [(0,bit (b 0))]) (· 0)
    [(1,"::write_x86_64_ibt<",true),(3,"const X32",false)] {stop := [1,3]} [0]
  for (p,arch,next,mark,putRel) in [(fn_classic,3,22,37,41),(fn_ibt,0,21,38,42)] do
    decisions "x86-64 PLT ABI" p 1 (fun b => [(arch,bit (b 0))]) (· 0)
      [(arch+1,"::X32",true),(arch+2,"::X86_64",false)] {entry := arch,stop := [arch+3]} [arch]
    sequences "one relocation per PLT symbol" p 3
      (fun b => [(next+1,arm (b 0) "Some" "None"),(mark,bit (b 1)),(putRel+2,residual (b 2))])
      (fun b => if !b 0 then ["done"] else if b 2 then ["slot","write","error"]
        else ["slot","write","continue"])
      [(next+2,"::Ok","done"),(putRel-1,"::jump_slot","slot"),(putRel,"::put_reloc","write"),
       (putRel+3,"::Continue","continue"),(putRel+4,"::from_residual","error")]
      {entry := next,iteration := true} [next+1,putRel+2]

end Stub

private def literal (v : Nat) := Rhs.use (.int .u8 v)
private def changedTemplate : IO Rhs := do
  let some (.array args) := at? data_fn_split 18 "_85" | throw (IO.userError "missing stub")
  return .array (args.set 3 (.int .u8 251))

def main : IO Unit := do
  require fn_classic [(5,"::Arch::X86_64"), (41,"::put_reloc")]
  require fn_ibt [(2,"::Arch::X86_64"), (42,"::put_reloc")]
  Stub.checkLoops
  require fn_writeRel [(44,"::bytes_of"), (45,"::copy_from_slice")]
  rejectChanges data_fn_writeRel (fun t => Stub.recordWidth t == some 24)
    [(46,"_21",.binary (.add .panic) (.copy "(*_4)" .usize) (.int .usize 12))]
  rejectChanges data_fn_writeRel (fun t => Stub.recordWidth32 t data_fn_narrow == some 12)
    [(4,"_35",.binary (.add .panic) (.copy "_34" .usize) (.int .usize 8))]
  rejectChanges data_fn_classic (fun t => Stub.sink t 41 209 "_18" "_20" "_202")
    [(41,"_214",.other "&mut _29")]
  rejectChanges data_fn_ibt (fun t => Stub.sink t 42 228 "_8" "_10" "_221")
    [(42,"_234",.use (.copy "_220" .other))]
  require fn_split [(10,"::copy_from_slice"), (23,"::copy_from_slice"), (31,"::copy_from_slice"),
    (45,"::bytes_of"), (46,"::copy_from_slice")]
  let v : Bases := ⟨8192,16384,32768,65536⟩
  rejectChanges data_fn_classic (fun t =>
    Stub.header t v == some (Mir.header v false) && Stub.entry t v 3 == some (Mir.entry v 3 false) &&
    Stub.locations t v v 3 == some (Mir.locations v 3 false, Mir.cold v 3 false))
    [(11,"_35",imageByte "_36" "_34"), (12,"(*_35)",literal 37), (33,"(*_165)",literal 232),
     (25,"_118",.binary (.add .panic) (.int .u64 4) (.copy "_116" .u64)),
     (36,"_198",.binary (.add .panic) (.copy "_197" .u64) (.int .u64 7))]
  rejectChanges data_fn_split (fun t =>
    Stub.splitEntry t v 3 == some (Mir.entry v 3 true) &&
    Stub.tailCode t v 3 == some (Mir.tailCode v 3) &&
    Stub.rows t v 3 11 true == some (Mir.fields v 3 11 true true) &&
    Stub.splitLocations t v v 3 == some (Mir.locations v 3 true, Mir.cold v 3 true))
    [(18,"_85",← changedTemplate),
     (25,"_128",.binary (.add .panic) (.copy "_127" .u64) (.int .u64 12)),
     (40,"_175",.binary (.add .panic) (.copy "_173" .i64) (.int .i64 5)),
     (42,"_182",.binary (.mul .panic) (.copy "_181" .u64) (.int .u64 16))]
  IO.println "Checked PLT bytes, locations, RELA cursors and thirteen operand mutations."
