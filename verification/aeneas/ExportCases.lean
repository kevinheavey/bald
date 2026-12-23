import PeExport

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

end ExportCases
