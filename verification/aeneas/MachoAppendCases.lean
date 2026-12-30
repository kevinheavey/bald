import MachoSectionMerge

/-! An atom of 5 bytes behind 3 others, whose address leaves 2 when divided by 8, and an object with six sections. -/
open Aeneas Aeneas.Std Result
open bald_macho_section_merge
namespace MachoAppendCases

def section_ : bald_macho_core.OutSec :=
  ⟨"__TEXT","__text",0#u32,1#u32,⟨3#u64,0#u64⟩,0#u64,0#u32,false,0#u32,0#u32,alloc.vec.Vec.new _⟩

/-- Its offset, the section's new size, and the alignment. -/
def placed : Option (Nat × Nat × Nat) :=
  match (append section_ ⟨0#u32,1#u32⟩ ⟨2#u64,3#u32,0#u32⟩ 5#u64).match with
  | .ok (some o,s) => some (o.val,s.extent.size.val,s.align_pow2.val)
  | _ => none

def few {α : Type} (l : List α) (h : l.length ≤ 100 := by decide) : Slice α := .from l (by scalar_tac)
def vec {α : Type} (l : List α) (h : l.length ≤ 100 := by decide) : alloc.vec.Vec α := .from l (by scalar_tac)

def part (title : Str) (flags : Std.U32) (size : Std.U64) : bald_macho_input.MachoSection := ⟨toStr "__TEXT",title,0#u64,size,0#u32,2#u32,0#u64,flags,0#u32,vec [],none⟩

/-- Code under two names, constants, C strings under the same name, and code that is folded into the first. -/
def object : bald_macho_input.MachoObject := {
  copy_hashes := none, «name» := "a.o", data := few [], cputype := 0#i32, cpusubtype := 0#i32, flags := 0#u32, layout_order := 0#u32, platform := 0#u8, minimum_os := 0#u32
  has_weak_definitions := false, lto_generated := false, lto_mtime := 0#u32, lto_weak_losers := none
  sections := vec [part (toStr "__text") 0#u32 8#u64,part (toStr "__StaticInit") 0#u32 4#u64,part (toStr "__const") 0#u32 3#u64,part (toStr "__StaticInit") 0#u32 4#u64,
    part (toStr "__const") 2#u32 5#u64,part (toStr "__text") 0#u32 4#u64]
  symbols := vec [], references := (), has_indirect_symbols := false, sym_name_lens := few [], sym_name_starts := few [], sym_name_hashes := few [], linker_options := vec []
  optimization_hints := vec [], data_in_code := (0#u32,0#u32), sym_sect := vec [], strtab_off := 0#usize, strtab_len := 0#usize }
def header : bald_macho_core.HeaderOptions := ⟨false,false,false,none,false,none,false,false,0#u64,none,false,false,false,none,0#u64,0#u64,false,false,false,false,false,false,false,vec [],few [],
  none,true,few [],few [],false,none,false,none⟩
def atom (k : Std.U32) : bald_macho_ids.AtomId := ⟨0#u32,k⟩

/-- Where the atoms of the object are: a section, and an offset there. The last is the second half of the first. -/
def places : Option (List (Option (Nat × Nat))) :=
  let kept := few [atom 0#u32,atom 1#u32,atom 2#u32,atom 3#u32,atom 4#u32]
  match (settle (few [object]) kept (false,⟨header,⟨[]⟩,⟨[]⟩⟩) ⟨false,few [],⟨0#u64,.Ladder⟩⟩).match with
  | .ok (.Ok (_,p)) =>
    match (do
      let p ← place_folded (core.iter.traits.iterator.IteratorSliceIter _) p ⟨few [(atom 5#u32,atom 0#u32)],0⟩
      place_within p (few [(atom 5#u32,4#u64)])).match with
    | .ok p => some ((show List (List _) from p.entries).flatten.map (·.map fun (q : bald_macho_core.Placement) => (q.out_sec.val,q.offset.val)))
    | _ => none
  | _ => none

/-- The atoms that stay, on one thread and on many: the last is folded. -/
def lists : Option (List Nat × List Nat) :=
  let all := vec [atom 0#u32,atom 1#u32,atom 2#u32,atom 3#u32,atom 4#u32,atom 5#u32]
  let folds := fun (a : bald_macho_ids.AtomId) => if a.section = 5#u32 then some (atom 0#u32) else none
  match (do
    let a ← keep none (few [object]) folds none all
    let b ← keep (some default) (few [object]) folds none all
    ok (a.val.map (·.section.val),b.val.map (·.section.val)) : Result (List Nat × List Nat)).match with
  | .ok r => some r
  | _ => none

def ListKeep := lists
def ListFlag := lists
def ListFold := lists

def RouteNames := places
def RouteKey := places
def RouteCode := places
def SettleTable := places
def SettleRoom := places
def FoldPlace := places
def WithinPlace := places

def SeatModulus := placed
def SeatRoom := placed
def SeatAlign := placed

end MachoAppendCases
