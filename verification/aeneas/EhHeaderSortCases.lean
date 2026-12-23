import ElfReplaceEh

/-! A table of two FDEs, the first for address 9 and the second for address 5, and one or two records for the rest. -/
open Aeneas Aeneas.Std Result bald_elf_replace_eh
namespace EhHeaderSortCases

private def fde (start begin : Std.Usize) : Fde := ⟨start,start,0#usize,begin,4#usize,2#u8,none⟩

private def frames : Frames where
  data := (Array.make 6#usize [9#u8,0#u8,5#u8,0#u8,1#u8,0#u8]).to_slice
  cies := ⟨[]⟩
  fdes := .from [fde 0#usize 0#usize,fde 8#usize 2#usize] (by simp; scalar_tac)
  «end» := 16#usize

/-- The rows of the table, after the header's twelve bytes. -/
def HeaderRows : Option (List Nat) :=
  match (header .alone frames 100#u64 0#u64).match with
  | .ok (some out) => some ((out.val.drop 12).map (·.val))
  | _ => none

/-- The pointer to the frames, which is relative to its own place. -/
def HeaderBase : Option (List Nat) :=
  match (header .alone frames 100#u64 0#u64).match with
  | .ok (some out) => some (((out.val.drop 4).take 4).map (·.val))
  | _ => none

/-- The range of the first function is one, and that of the second is zero. -/
def RowEmpty : List (Nat × Nat) :=
  let empty_ : Frames := ⟨(Array.make 6#usize [9#u8,0#u8,0#u8,0#u8,1#u8,0#u8]).to_slice,⟨[]⟩,
    .from [fde 0#usize 0#usize,⟨8#usize,8#usize,0#usize,2#usize,2#usize,2#u8,none⟩] (by simp; scalar_tac),16#usize⟩
  match (append_header_entries empty_ 100#u64 (alloc.vec.Vec.new _)).match with
  | .ok (some _,rows) => rows.val.map fun r => (r.1.val,r.2.val)
  | _ => []

def CieDistance : Option Nat :=
  match (cie_pointer 20#usize 8#usize).match with
  | .ok (some d) => some d.val
  | _ => none

private def shift (value : Std.U8) (src dst : Std.U64) : Option (List Nat) :=
  match (move_records (core.iter.traits.iterator.IteratorSliceIter (Std.Usize × Std.U8))
      (Array.make 4#usize [value,0#u8,0#u8,0#u8]).to_slice ⟨.from [] (by simp),0⟩
      (.from [⟨0#usize,4#usize,0#usize,0#usize,0#usize,0x1b#u8,none⟩] (by simp; scalar_tac)) src dst).match with
  | .ok (some out) => some (out.val.map (·.val))
  | _ => none

/-- A pointer of ten whose section moves four bytes down, and one of zero. -/
def MoveDown := shift 10#u8 100#u64 96#u64
def MoveZero := shift 0#u8 100#u64 96#u64

def RangeEmpty : List Nat :=
  match (empty (Array.make 4#usize [1#u8,0#u8,2#u8,0#u8]).to_slice ⟨0#usize,4#usize,0#usize,0#usize,2#usize,2#u8,none⟩).match with
  | .ok (_,out) => out.val.map (·.val)
  | _ => []

private def answer {A B : Type} (f : A → B) : core.ops.function.Fn Unit A B where
  FnMutInst := { FnOnceInst := ⟨fun _ a => ok (f a)⟩, call_mut := fun _ a => ok (f a,()) }
  call _ a := ok (f a)

private def place : core.ops.function.FnMut (Option Std.Usize) (Std.Usize × Std.Usize) CiePlacement where
  FnOnceInst := ⟨fun _ _ => ok (.CopyThrough 8#usize)⟩
  call_mut s a := match s with
    | some at_ => ok (.Placed at_,s)
    | none => ok (.CopyThrough 8#usize,some a.2)

/-- A CIE and two FDEs of eight bytes each. Only the second function is live. The section and the relocation. -/
private def second : List Nat × List Nat :=
  let rela (at_ : Std.U64) (sym : Std.U32) : bald_elf_replace_elf.Rela := ⟨at_,sym,1#u32,0#i64⟩
  let at_ (start stop begin : Std.Usize) : Fde := ⟨start,stop,0#usize,begin,begin,2#u8,none⟩
  match (select_fdes (answer fun r : bald_elf_replace_elf.Rela => some (UScalar.cast .Usize r.sym)) (answer fun s : Std.Usize => decide (s.val = 2)) place
      (Array.make 24#usize ((List.range 24).map fun i => (⟨BitVec.ofNat 8 i⟩ : Std.U8)) (by simp)).to_slice
      (.from [at_ 8#usize 16#usize 15#usize,at_ 16#usize 24#usize 22#usize] (by simp; scalar_tac))
      (.from [rela 15#u64 1#u32,rela 22#u64 2#u32] (by simp; scalar_tac)) () () false none).match with
  | .ok (.Ok s) => (s.functions.val.map (·.val),s.relocations.val.map (·.offset.val))
  | _ => ([],[])

def SelectPlace := second.2
def SelectLive := second.1

private def fields (stop : Std.Usize) (augmented : Bool) : Option (Nat × Nat × Option Nat) :=
  match (parse_fde (Array.make 24#usize ((List.replicate 24 1#u8)) (by simp)).to_slice 0#usize stop 0#usize
      { fde := 0x1b#u8, lsda := some 0x1#u8, personality := none, augmented }).match with
  | .ok (.Ok f) => some (f.begin.val,f.range.val,f.lsda.map (·.1.val))
  | _ => none

/-- An address and a range of four bytes each, an augmentation of one byte, and its length before it. -/
def ParseFields := fields 24#usize true
def ParseShort := fields 12#usize false

end EhHeaderSortCases
