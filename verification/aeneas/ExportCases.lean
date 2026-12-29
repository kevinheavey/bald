import PeExport
import PeBytes
import PeLinkTablesRead

/-! A small export table of `b`: `f` with ordinal 5, no ordinal 6, and ordinal
7 forwarded to `h`. -/
open Aeneas Aeneas.Std Result bald_pe_export
namespace ExportCases

def text (b : Std.U8) : bstr.bstring.BString := ⟨alloc.vec.Vec.from [b] (by scalar_tac)⟩

def plan : Edata (Slice Std.U8) :=
  ⟨64#u64,0#u64,40#u64,52#u64,56#u64,5#u16,
    alloc.vec.Vec.from [some ⟨(text 102#u8).bytes.deref,.Local none⟩,none,
      some ⟨(text 103#u8).bytes.deref,.Forward (text 104#u8) 60#u64⟩] (by scalar_tac),
    alloc.vec.Vec.from [⟨(text 102#u8).bytes.deref,58#u64,0#u16⟩] (by scalar_tac),62#u64,text 98#u8⟩

def bytes : Option (List Nat) :=
  match (encode ⟨ok⟩ plan 0x1000#u64 (alloc.vec.Vec.from [0x2000#u32,0#u32,0#u32] (by scalar_tac)).deref).match with
  | .ok (.Ok out) => some (out.val.map (·.val))
  | _ => none

/-- The directory. -/
def ExportDirectory := bytes.map (·.take 40)

/-- The addresses of the functions. -/
def ExportForward := bytes.map fun b => (b.drop 40).take 12

/-- The ordinal table and the names. -/
def ExportName := bytes.map (·.drop 52)

/-! A table from its plan: `g` is number 9 for the symbol `_g`, `f` number 7, number 8 has no name, and `h` is a forwarder with number 6. -/

private def word (s : String) : bstr.bstring.BString := 
  ⟨alloc.vec.Vec.from ((s.toList.map fun c => ⟨BitVec.ofNat _ c.toNat⟩).take 9) (by simp only [List.length_take]; scalar_tac)⟩

private def entries : List Entry :=
  [⟨word "g",some (word "_g"),9#u16,false,none⟩,⟨word "f",none,7#u16,false,none⟩,⟨word "e",none,8#u16,true,none⟩,
    ⟨word "h",none,6#u16,false,some (word "far.k")⟩]

private def places : std.collections.hash.map.HashMap bstr.bstring.BString Std.U64 :=
  ⟨[(word "_g",0x2000#u64),(word "f",0x3000#u64),(word "e",0x4000#u64)]⟩

private def target : PeLink.ExportTarget → String
  | .address a => toString a
  | .forward s => s

/-- What the loader finds. -/
def found (first : Bool) (entries : List Entry) : Option (List (Nat × List String × String)) := do
  let entries : Slice Entry ← if h : entries.length ≤ Std.Usize.max then some (.from entries h) else none
  let .ok (.Ok ()) := (validate_strings entries (word "a.dll").bytes.deref).match | none
  let .ok (.Ok ed) := (plan_inner first entries (word "a.dll").bytes.deref false).match | none
  let .ok (.Ok addresses) := (addresses ed places).match | none
  let .ok (.Ok out) := (encode ⟨ok⟩ ed 0x1000#u64 addresses.deref).match | none
  let bytes := PeBytes.raw out.val
  let m : PeLink.Tables.Memory := ⟨0x1000+bytes.length,fun a => if a < 0x1000 then none else bytes[a-0x1000]?⟩
  let x ← (m.exports 0x1000 bytes.length).toOption
  some (x.exports.map fun e => (e.ordinal,e.names,target e.target))

/-- Whether there is a plan. -/
def accepted (entries : List Entry) : Option Bool := do
  let entries : Slice Entry ← if h : entries.length ≤ Std.Usize.max then some (.from entries h) else none
  match (plan_inner false entries (word "a.dll").bytes.deref false).match with
  | .ok (.Ok _) => some true
  | _ => some false

/-- The names of the functions. -/
def ExportIndex := found false entries
/-- The order of the names. -/
def ExportSorted := found false entries
/-- Strings end with a zero. -/
def ExportEnded := found false entries
/-- Symbols with other names than their exports. -/
def ExportSymbol := found true entries
/-- Names in other DLLs. -/
def ExportElsewhere := found true entries
/-- The rows from the lowest number to the highest. -/
def ExportLowest := found true entries
/-- The row of a number. -/
def ExportTwice := found false (entries ++ [⟨word "f2",some (word "f"),7#u16,true,none⟩])
/-- The place of the tables. -/
def ExportPlaces := found false entries
/-- One name for two functions. -/
def ExportRepeated := accepted (entries ++ [⟨word "f",some (word "_g"),10#u16,false,none⟩])
/-- A name with a zero byte. -/
def ExportZero := found false [⟨word "f\x00g",some (word "f"),1#u16,false,none⟩]

end ExportCases
