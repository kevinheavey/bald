import OutputDynSymbols

/-! A copy of three bytes, and a small symbol table. -/
open Aeneas Aeneas.Std Result bald_output_dyn_symbols
namespace DynSymbolsCopyCases

def CopyPieces : Option (List Nat) :=
  match (par_copy .alone (Array.to_slice (Array.repeat 3#usize 0#u8))
      (Array.to_slice (Array.make 3#usize [1#u8,2#u8,3#u8]))).match with
  | .ok out => some (out.val.map UScalar.val)
  | _ => none

def symbol (n : Std.U32) : bald_elf_abi.Sym := ⟨n,0#u8,0#u8,0#u16,0#u64,0#u64⟩

/-- Each row names its alias or its position. -/
def maker : MakeRows Unit Unit where
  of_alias _ a := ok (.Ok (symbol a.«name»))
  ordinary _ position _ slots := ok (.Ok (symbol (UScalar.cast .U32 position)),slots)

/-- Rows 1 to 4 with an alias in row 2. -/
def AliasRow : Option (List Nat) :=
  match (fill_rows maker (Array.to_slice (Array.repeat 4#usize (symbol 9#u32))) 1#usize
      (Array.to_slice (Array.make 1#usize [⟨100#u32,0#u32,2#u32,0#u8,false,false,0#u64⟩])) () (.new Unit)).match with
  | .ok (.Ok (),rows,_) => some (rows.val.map fun s => s.st_name.val)
  | _ => none

/-- The same rows as a run of the whole table. -/
def TableRows : Option (List Nat) :=
  match (fill_runs maker .alone (Array.to_slice (Array.repeat 4#usize (symbol 9#u32)))
      (Array.to_slice (Array.make 1#usize [⟨100#u32,0#u32,2#u32,0#u8,false,false,0#u64⟩])) ()
      (Slice.from [.Ok (.new Unit)] (by simp; scalar_tac))).match with
  | .ok (rows,_) => some (rows.val.map fun s => s.st_name.val)
  | _ => none

/-- The strings 5 6 and the rows 7 8 in a file of eight zeros. -/
def Payloads : Option (List Nat) :=
  let slice := fun (l : List Std.U8) (h : l.length ≤ 8) => (Slice.from l (by scalar_tac) : Slice Std.U8)
  match (copy_payloads (core.ops.index.IndexMutSlice (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)) ⟨fun (_ : Unit) _ s => ok s⟩
      (slice (List.replicate 8 0#u8) (by simp)) none (⟨1#usize,3#usize⟩,slice [5#u8,6#u8] (by simp)) (⟨4#usize,6#usize⟩,slice [7#u8,8#u8] (by simp)) ()).match with
  | .ok (.Ok _,t) => some (t.val.map UScalar.val)
  | _ => none

private def output : bald_layout_merge_types.OutputSection :=
  { «name» := Slice.from [] (by simp), flags := 0#u64, sh_type := 1#u32, script_command := none, align := 1#u64, size := 8#u64, entsize := 0#u64, addr := 0#u64,
    lma := 0#u64, offset := 20#u64, rank := 0#u16, mbind_node := 0#u16, inputs := 0#u8, script_name_primary := false, backend_metadata := 0#u8,
    script_input_policy := 0#u8 }

/-- The range of 8 bytes in a section at 20, for files of 28 and 27 bytes. -/
def PayloadRange : List (Option (Nat × Nat)) := [28#usize,27#usize].map fun file =>
  match (validate_payload_range file (Slice.from [output] (by simp; scalar_tac)) 0#u32 8#usize (toStr "")).match with
  | .ok (.Ok r) => some (r.start.val,r.end.val)
  | _ => none

end DynSymbolsCopyCases
