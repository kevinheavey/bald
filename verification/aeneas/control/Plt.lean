import RelaFields
import DynPltX86Mir
import Observe

/-! Byte and location checks for x86-64 classic and split IBT PLTs.
Classic writes must tile each stub, in order. Split writes patch the
literal arrays at the extracted offsets. The input index fits u32 and
the successful, fully backed branches supply all section bases. -/
open Aeneas.Control.Data Control_bald_output_dyn_tables Control_bald_elf_types
open Observe Observe.Math Relr Relr.Dynamic.PltX86 ElfExpr
open RelaFields (classicPath put)

set_option maxRecDepth 8192
set_option maxHeartbeats 12000000

namespace Stub

abbrev Piece := Nat × List Nat

def byte (t : Table) (pc i : Nat) (e : Env) : Option Piece := do
  let .use (.int .u8 (.ofNat n)) ← at? t pc ("(*_1)[copy " ++ reg i ++ "]") | none
  return (← e.lookup (reg i), [n])

def word (t : Table) (pc i : Nat) (e : Env) : Option Piece := do
  let .call "bald_binary_read::endian::ByteOrder::put_at" [_,p,.move v .u32] ← at? t pc (reg i) | none
  return (← operand e p, octets 4 (← e.lookup v))

def padding (t : Table) (e : Env) : Option Piece := do
  let some [a,b] := fieldArgs t 5 "_63" "core::ops::range::Range<usize>" | none
  let .call "core::slice::{[T]}::fill" [_,.int .u8 (.ofNat n)] ← at? t 6 "_59" | none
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
  let e ← trace t (("_14",0) :: RelaFields.addresses v.got v.plt) [
    (3,[17,19,20,18,24,25,23,30,29,31,28,34,33,35,32,36,27,26]),
    (4,[38,39,37,41,42,40,46,47,45,52,51,53,50,56,55,57,54,58,49,48]),
    (5,[65,66,64,68,69,67])]
  tile [← byte t 3 17 e, ← byte t 3 18 e, ← word t 3 21 e, ← byte t 4 37 e,
    ← byte t 4 40 e, ← word t 4 43 e, ← padding t e]

def entry (t : Table) (v : Bases) (i : Nat) : Option (List Nat) := do
  let e ← trace t (("_98",0) :: ("_78",i) :: RelaFields.addresses v.got v.plt)
    (classicPath ++ [
      (16,[108,110,111,109,115,116,114,120,119,123,122,124,121,125,118,117]),
      (17,[127,128,126,132,133,131,135,134]),
      (18,[137,138,136,142,143,141,147,146,150,149,151,148,152,145,144])])
  tile [← byte t 16 108 e, ← byte t 16 109 e, ← word t 16 112 e, ← byte t 17 126 e,
    ← word t 17 129 e, ← byte t 18 136 e, ← word t 18 139 e]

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
  [("_61",i), ("(*_5).addr",v.bound), ("(*_6).addr",v.plt), ("(*_7).addr",v.got)]
def splitPath : Trace := [(18,[64,63,67,68,66,70,71,69,72,65,74,76,77,75,78,73,80,83,84,82,85,81,86,79])]

def splitHeader (t : Table) (v : Bases) : Option (List Nat) := do
  let e ← trace t (split v 0) [(2,[23,22]), (3,[25,26,24,21]), (4,[20]),
    (5,[34,33]), (6,[36,37,35,32]), (7,[31])]
  patch t 2 15 [← word t 4 16 e, ← word t 7 27 e]

def splitEntry (t : Table) (v : Bases) (i : Nat) : Option (List Nat) := do
  let e ← trace t (split v i) (splitPath ++ [(18,[94,96,97,95,93]), (19,[92])])
  patch t 18 87 [← word t 19 88 e]

def tailCode (t : Table) (v : Bases) (i : Nat) : Option (List Nat) := do
  let e ← trace t (split v i) (splitPath ++ [(24,[123,122]), (25,[130,132,133,131,129]), (26,[128])])
  patch t 24 117 [← word t 24 118 e, ← word t 26 124 e]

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
  fields t (("_171",sym) :: ("bald_elf_types::R_X86_64_JUMP_SLOT",kind) :: split v i)
    (splitPath ++ [(35,[167]), (37,[170]), (38,[169,175]), (39,[168])] ++
      if marked then [(40,[179,178,180,176])] else [(41,[176])]) 42 166

theorem splitFields (v : Bases) (i sym : Nat) (marked : Bool) :
    rows data_fn_split v i sym marked = some (Mir.fields v i sym marked true) := by
  cases marked <;> rfl

theorem classicFields (v : Bases) (i sym : Nat) (marked : Bool) :
    RelaFields.jump {} v.got i sym (if marked then v.plt else 0) false marked =
      some (Mir.fields v i sym marked false) := by
  cases marked <;> rfl

def locations (t : Table) (f v : Bases) (i : Nat) : Option (List Nat × Nat) := do
  let e ← trace t [("_78",i), ("(*_3).offset",f.plt), ("(*_5).offset",f.rel)]
    [(2,[16,15]), (3,[14]), (14,[101,105,104,106,103,107,102,100]), (15,[99]), (16,[98]),
     (26,[180,183,182,184,181,179]), (27,[178]), (28,[177])]
  let (got,cold) ← RelaFields.gotWord {classic := t} f.got v.plt i false
  return ([← e.lookup "_14", ← e.lookup "_98", got, ← e.lookup "_177"],cold)

def splitLocations (t : Table) (f v : Bases) (i : Nat) : Option (List Nat × Nat) := do
  let e ← trace t ([("(*_5).offset",f.bound), ("(*_6).offset",f.plt),
    ("(*_7).offset",f.got), ("(*_8).offset",f.rel)] ++ split v i)
    ([(8,[40,39]), (9,[38])] ++ splitPath ++ [
      (20,[101,103,104,102,100]), (21,[99]), (22,[98]), (27,[138,137]),
      (28,[140,141,139,136]), (29,[135]), (30,[134]),
      (32,[159,162,163,161,164,160,158]), (33,[157]), (34,[156,165]),
      (42,[184,186,187,185,183]), (43,[182]), (44,[181])])
  let (got,cold) ← put t e 34 154
  return ([← e.lookup "_38", ← e.lookup "_98", ← e.lookup "_134", got, ← e.lookup "_181"],cold)

theorem classicOffsets (f v : Bases) (i : Nat) : locations data_fn_classic f v i =
    some (Mir.locations f i false, Mir.cold v i false) := by rfl

theorem splitOffsets (f v : Bases) (i : Nat) : splitLocations data_fn_split f v i =
    some (Mir.locations f i true, Mir.cold v i true) := by rfl

/-- The first GOT word holds the dynamic section address. -/
theorem dynamic (off addr : Nat) :
    (do let e ← trace data_fn_classic [("(*_4).offset",off), ("_6",addr)] [(0,[12,11]), (1,[10,13])]
        put data_fn_classic e 1 8) = some (off,addr) ∧
    (do let e ← trace data_fn_split [("(*_7).offset",off), ("_4",addr)] [(0,[13,12]), (1,[11,14])]
        put data_fn_split e 1 9) = some (off,addr) := ⟨rfl,rfl⟩

def width (t : Table) (a b c d e : Nat) (x y : String) :=
  writes t [(a, reg b, .binary (.mul .panic) (.copy x .u64) (.int .u64 24)),
    (c, reg d, .binary (.add .panic) (.copy y .usize) (.int .usize 24)),
    (c, reg e, .use (.move (reg d) .usize))]

theorem widths : width data_fn_classic 26 184 28 193 191 "_182" "_192" &&
    width data_fn_ibt 38 229 40 238 236 "_227" "_237" &&
    width data_fn_split 42 187 44 196 194 "_186" "_195" := by decide +kernel

end Stub

private def literal (v : Nat) := Rhs.use (.int .u8 v)
private def changedTemplate : IO Rhs := do
  let some (.array args) := at? data_fn_split 18 "_87" | throw (IO.userError "missing stub")
  return .array (args.set 3 (.int .u8 251))

def main : IO Unit := do
  require fn_classic [(29,"::bytes_of"), (30,"::copy_from_slice")]
  require fn_ibt [(41,"::bytes_of"), (42,"::copy_from_slice")]
  require fn_split [(10,"::copy_from_slice"), (23,"::copy_from_slice"), (31,"::copy_from_slice"),
    (45,"::bytes_of"), (46,"::copy_from_slice")]
  let v : Bases := ⟨8192,16384,32768,65536⟩
  rejectChanges data_fn_classic (fun t =>
    Stub.header t v == some (Mir.header v false) && Stub.entry t v 3 == some (Mir.entry v 3 false) &&
    Stub.locations t v v 3 == some (Mir.locations v 3 false, Mir.cold v 3 false))
    [(3,"(*_1)[copy _18]",literal 37), (18,"(*_1)[copy _136]",literal 232),
     (14,"_95",.binary (.add .panic) (.int .u64 4) (.copy "_93" .u64)),
     (21,"_167",.binary (.add .panic) (.copy "_166" .u64) (.int .u64 7))]
  rejectChanges data_fn_split (fun t =>
    Stub.splitEntry t v 3 == some (Mir.entry v 3 true) &&
    Stub.tailCode t v 3 == some (Mir.tailCode v 3) &&
    Stub.rows t v 3 11 true == some (Mir.fields v 3 11 true true) &&
    Stub.splitLocations t v v 3 == some (Mir.locations v 3 true, Mir.cold v 3 true))
    [(18,"_87",← changedTemplate),
     (25,"_133",.binary (.add .panic) (.copy "_132" .u64) (.int .u64 12)),
     (40,"_180",.binary (.add .panic) (.copy "_178" .i64) (.int .i64 5)),
     (42,"_187",.binary (.mul .panic) (.copy "_186" .u64) (.int .u64 16))]
  IO.println "Checked classic and split IBT PLT bytes, locations, RELA records and eight mutations."
