import ElfCrel

/-! Compact relocation tables with changed fields, long numbers and a row that
does not fit into twelve bytes. -/
open Aeneas Aeneas.Std Result bald_elf_crel
namespace CrelCases

def value {α : Type} (r : Result α) : Option α := match r.match with | .ok a => some a | _ => none

def input (l : List Std.U8) (h : l.length ≤ Std.Usize.max := by simp; scalar_tac) : Slice Std.U8 := .from l h

def full (b : Slice Std.U8) (n : Std.Usize) : Option (List (Nat × Nat × Int)) := do
  let (.Ok _,out) ← value (decode_into b (Array.repeat n none).to_slice) | none
  out.val.mapM fun slot => slot.map fun x => (x.r_offset.val,x.r_info.val,x.r_addend.val)

/-- Two rows with explicit addends. The second only moves the offset by 2^4 and the type by minus one. -/
def Rows := full (input [20#u8,15#u8,1#u8,2#u8,124#u8,130#u8,1#u8,127#u8]) 2#usize

/-- A number that ends with its tenth digit. -/
def Longest := (value (leb true (input [128#u8,128#u8,128#u8,128#u8,128#u8,128#u8,128#u8,128#u8,128#u8,127#u8]) 0#usize)).bind
  fun (r,p) => match r with | .Ok (v : Std.U64) => some (v.val,p.val) | .Err _ => none

def far := input [12#u8,132#u8,128#u8,128#u8,128#u8,128#u8,1#u8,5#u8]

/-- An offset of 2^32 needs the full form. -/
def Far := full far 1#usize
def Wide := (value (try_decode_compact_into far
  (Array.repeat 1#usize none).to_slice)).map fun (r,_) =>
  match r with | .Ok (some (m : Std.U32)) => some (some m.val) | .Ok none => some none | .Err _ => none

def packed (info : Std.U64) : Option (Option Nat) :=
  value (bald_reloc_records.CompactRela.encode ⟨4294967295#u64,info,(-1)#i64⟩ >>= fun
    | some c => do
      let x ← bald_reloc_records.CompactRela.decode c
      ok (some x.r_info.val)
    | none => ok none)

/-- The largest type and symbol that fit, and the next symbol. -/
def Packed := [packed 4503595332407295#u64,packed 4503599627370496#u64]

end CrelCases
