import BaldElfRelr.Funs

/-! Minimal witnesses for the five program-header and tag edits. -/
open Aeneas Aeneas.Std Result bald_elf_relr decode

private def load (file : Std.U64) : Segment :=
  ⟨1#u32, 0#u32, file, 4096#u64, 16#u64, 24#u64, 8#u64⟩

private def tiny : Slice Std.U8 := .from [1#u8, 2#u8, 3#u8] (by simp; scalar_tac)

private def address (p : Std.U64) : Option Nat :=
  let elf := Elf.mk (.from [load 100#u64, load 200#u64] (by simp; scalar_tac)) tiny
  match (elf.offset_of p).match with
  | .ok (some a) => some a.val
  | _ => none

-- The two loads overlap. The first one determines the file offset.
def X178 := address 4096#u64

-- A file-backed interval stops before the zero-fill tail.
def X179 : Option Nat :=
  match (do let h ← (load 100#u64).encode
            Segment.read h.to_slice 0#usize : Result (Option Segment)).match with
  | .ok (some s) => some s.filesz.val
  | _ => none

-- Distinct adjacent words in one PT_LOAD cannot alias in the file.
def X180 := address 4104#u64

-- The mapped first byte does not imply that the entire span fits.
def X181 : Option (Option Nat) :=
  match (span tiny 1#u64 3#u64).match with
  | .ok xs => some (xs.map fun b => b.val.length)
  | _ => none

-- A later duplicate DT_RELR must not move the destination of a patch.
def X182 : Option Nat :=
  let d : decode.Dynamic := ⟨.from
    [(32#u64, ⟨36#u64, 4096#u64⟩), (48#u64, ⟨36#u64, 8192#u64⟩)] (by simp; scalar_tac)⟩
  match (d.get 36#u64).match with
  | .ok (some (pos, _)) => some pos.val
  | _ => none
