import PeImportSelection

/-! Small observations of how Bald collects the imports of a link. -/
open Aeneas Aeneas.Std Result bald_pe_import_selection
open bald_coff_archive (ShortImport)
namespace NeededCases

private def word (s : String) : bstr.bstring.BString :=
  ⟨alloc.vec.Vec.from ((s.toList.map fun c => ⟨BitVec.ofNat _ c.toNat⟩).take 9) (by simp only [List.length_take]; scalar_tac)⟩

private def said (n : bstr.bstring.BString) : String := String.ofList (n.bytes.val.map fun b => Char.ofNat b.val)

/-- An import from `a.dll` or another library, of code, data or a number. -/
private def record (symbol called : String) (kind : Std.U16) (name_type : Std.U8) (number : Std.U16) (dll : String := "a.dll") : ShortImport :=
  ⟨0x8664#u16,word dll,word symbol,word called,kind,name_type,false,number,"",(0#usize,0#u64)⟩

/-- A call, another call, a slot, data and the slot of a function with a number. -/
def chosen : Option chosen.Chosen := match (do
    let c ← chosen.Chosen.add ⟨.new _,⟨[]⟩,.new _,⟨[]⟩⟩ (record "f" "ff" 0#u16 1#u8 7#u16) false
    let c ← chosen.Chosen.add c (record "f" "ff" 0#u16 1#u8 7#u16) false
    let c ← chosen.Chosen.add c (record "f" "ff" 0#u16 1#u8 7#u16) true
    let c ← chosen.Chosen.add c (record "g" "gg" 1#u16 1#u8 0#u16) false
    chosen.Chosen.add c (record "h" "" 0#u16 0#u8 9#u16 "B.dll") true).match with
  | .ok c => some c
  | _ => none

def NeededOnce := chosen.map fun c => c.needed.val.length
def NeededThunks := chosen.map fun c => c.thunk_symbols.val.map said
def NeededCalls := NeededThunks
def NeededRows := chosen.map fun c => c.needed.val.map fun n => (said n.dll,said n.name,n.hint.val,n.by_ordinal)
def NeededSymbols := chosen.map fun c => c.needed.val.map fun n => said n.symbol
/-- The symbols from a DLL that is loaded late, and the others. -/
def NeededLate : Option (List String × List String) := match (do
    match chosen with
    | none => fail .panic
    | some c => chosen.split_late c.needed (.from ["b.DLL"] (by simp; scalar_tac))).match with
  | .ok (l,e) => some (l.val.map fun n => said n.symbol,e.val.map fun n => said n.symbol)
  | _ => none

end NeededCases
