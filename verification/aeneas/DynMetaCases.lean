import OutputDynMeta
import LeFields

/-! Small tables: the hashes 2, 4 and 3 in two buckets, from symbol 5 on, a `.hash` table, and versions of two libraries and of the file itself. -/
open Aeneas Aeneas.Std Result
open bald_output_dyn_meta
namespace DynMetaCases

private def hashes : core.ops.function.Fn Unit Std.Usize (core.result.Result Std.U32 anyhow.Error) where
  FnMutInst := ⟨⟨fun _ _ => fail .panic⟩,fun _ _ => fail .panic⟩
  call _ i := ok (.Ok (([2#u32,4#u32,3#u32] : List Std.U32).getD i.val 0#u32))

/-- What the function leaves in a section full of ones. -/
private def table : Option (List Std.U8) :=
  match (write_gnu_table hashes (Slice.from (List.replicate 44 255#u8) (by simp; scalar_tac)) ⟨2#u32,1#u32⟩ 64#u32 5#u32 3#usize ()).match with
  | .ok (.Ok _,t) => some t.val
  | _ => none

private def words (from_ count : Nat) : Option (List Nat) := table.map fun t => (List.range count).map fun i => LeFields.word t (from_+4*i)

/-- The first symbol of each bucket. -/
def GnuHeads : Option (List Nat) := words 24 2

/-- The hashes, with the ends of the buckets. -/
def GnuChains : Option (List Nat) := words 32 3

/-- The bits of the filter. -/
def GnuFilter : Option (List Nat) := words 16 2

private def ones (n : Nat) (small : n ≤ 1000 := by decide) : Slice Std.U8 := .from (List.replicate n 255#u8) (by simp; scalar_tac)

private def vec {α : Type} (l : List α) (small : l.length ≤ 1000 := by decide) : alloc.vec.Vec α := .from l (by scalar_tac)

private def slice {α : Type} (l : List α) (small : l.length ≤ 1000 := by decide) : Slice α := .from l (by scalar_tac)

private def needs : Slice bald_layout_types.VerNeed :=
  slice [⟨1#u32,vec [⟨7#u32,0#u16,2#u16,3#u32⟩,⟨8#u32,2#u16,3#u16,4#u32⟩]⟩,⟨9#u32,vec [⟨5#u32,0#u16,4#u16,6#u32⟩]⟩]

private def definitions : Slice bald_layout_types.VerDef :=
  slice [⟨1#u16,1#u16,3#u32,7#u32,vec []⟩,⟨2#u16,0#u16,5#u32,8#u32,vec [3#u32]⟩]

private def links (t : Option (Slice Std.U8)) (places : List Nat) : Option (List Nat) := t.map fun t => places.map (LeFields.word t.val)

/-- The numbers of two symbols. The second is hidden. -/
def VersionSymbols : Option (List Nat) := match (write_symbol_versions (ones 4) (slice [2#u16,0x8003#u16])).match with
  | .ok t => some (t.val.map UScalar.val)
  | _ => none

/-- The size of the table of needed versions. -/
def VersionNeedsSize : Option Nat := match (needs_size needs).match with
  | .ok (.Ok n) => some n.val
  | _ => none

/-- Where the next record is: from each library, and from each of their versions. -/
def VersionNeeds : Option (List Nat) := links (match (write_needs (ones 80) needs).match with
  | .ok (.Ok _,t) => some t
  | _ => none) [12,28,44,60,76]

/-- The size of the table of defined versions. -/
def VersionDefinitionsSize : Option Nat := match (definitions_size definitions).match with
  | .ok (.Ok n) => some n.val
  | _ => none

/-- Where the next record is: from each definition, and from each of their names. -/
def VersionDefinitions : Option (List Nat) := links (match (write_definitions (ones 64) definitions).match with
  | .ok (.Ok _,t) => some t
  | _ => none) [16,24,44,52,60]

private def output (size offset : Std.U64) : bald_layout_merge_types.OutputSection :=
  { «name» := slice [], flags := 0#u64, sh_type := 0#u32, script_command := none, align := 1#u64, size, entsize := 0#u64, addr := 0#u64,
    lma := 0#u64, offset, rank := 0#u16, mbind_node := 0#u16, inputs := 0#u8, script_name_primary := false, backend_metadata := 0#u8,
    script_input_policy := 0#u8 }

/-- The place of a table of 8 bytes in a file of 28: in a section that has room, in one that is too small and in one that ends behind the file. -/
def TablePlace : List (Option Nat) := [output 8#u64 20#u64,output 7#u64 20#u64,output 8#u64 21#u64].map fun s =>
  match (section_start 28#usize (slice [s] (by simp)) 0#u32 8#usize (toStr "")).match with
  | .ok (.Ok n) => some n.val
  | _ => none

/-- The stored hash of symbol 2, and the hash of a symbol with the name `a`. -/
def SymbolHash : List (Option Nat) :=
  let ask := fun (stored : Slice bald_layout_types.DynamicSymbolHash) (i : Std.Usize) =>
    match (gnu_hash_of ⟨.X86_64,slice [],slice [0#u8,97#u8,0#u8],stored,none,none,1#u32,0#u32⟩ (slice [⟨0#u32,0#u8,0#u8,0#u16,0#u64,0#u64⟩,⟨1#u32,0#u8,0#u8,0#u16,0#u64,0#u64⟩]) i).match with
    | .ok (.Ok h) => some h.val
    | _ => none
  [ask (slice [⟨1#u32,2#u32⟩,⟨3#u32,4#u32⟩]) 2#usize,ask (slice []) 1#usize]

/-- The same for the `.hash` table. -/
def SymbolSysvHash : List (Option Nat) :=
  let ask := fun (stored : Slice bald_layout_types.DynamicSymbolHash) (i : Std.Usize) =>
    match (elf_hash_of ⟨.X86_64,slice [],slice [0#u8,97#u8,0#u8],stored,none,none,1#u32,0#u32⟩ (slice [⟨0#u32,0#u8,0#u8,0#u16,0#u64,0#u64⟩,⟨1#u32,0#u8,0#u8,0#u16,0#u64,0#u64⟩]) i).match with
    | .ok (.Ok h) => some h.val
    | _ => none
  [ask (slice [⟨1#u32,2#u32⟩,⟨3#u32,4#u32⟩]) 2#usize,ask (slice []) 1#usize]

/-- The two buckets and four chain words of a `.hash` table for symbols 1 to 3, with the hashes 4, 3 and 0. -/
def SysvWords : Option (List Nat) :=
  match (write_sysv_table hashes (Slice.from (List.replicate 32 0#u8) (by simp; scalar_tac)) 2#u32 4#u32 ()).match with
  | .ok (.Ok _,t) => some ((List.range 6).map fun i => LeFields.word t.val (8+4*i))
  | _ => none

end DynMetaCases
