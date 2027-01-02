import GcStartStop

/-! A walk over eleven sections, of which some have the wanted name. -/
open Aeneas Aeneas.Std Result bald_gc_start_stop
namespace SelectionCases

instance : Foreign Unit := ⟨Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit⟩
instance : Calls Unit := ⟨fun _ => ok (.new _),fun s _ => ok s⟩

private def header (name_ : Std.U32) (flags : Std.U64) : bald_elf_abi.Shdr := ⟨name_,1#u32,flags,0#u64,0#u64,0#u64,0#u32,0#u32,0#u64,0#u64⟩

/-- `aa` is at 0 and `b` at 2. Sections 1, 5, 7 and 10 are loaded and have the name `aa`. Section 5 has SHF_LINK_ORDER. -/
private def file : bald_input_types.ObjectFile :=
  let headers := [header 0#u32 0#u64,header 0#u32 2#u64,header 2#u32 2#u64,header 0#u32 0#u64,header 2#u32 2#u64,header 0#u32 130#u64,
    header 2#u32 2#u64,header 0#u32 2#u64,header 2#u32 2#u64,header 2#u32 2#u64,header 0#u32 2#u64]
  let lengths : List Std.U32 := [1#u32,3#u32,2#u32,3#u32,2#u32,3#u32,2#u32,3#u32,2#u32,2#u32,3#u32]
  let classes : List Std.U8 := [0#u8,1#u8,1#u8,0#u8,1#u8,1#u8,1#u8,1#u8,1#u8,1#u8,1#u8]
  ⟨toStr "",none,.new _,62#u16,false,false,0#u32,(),0#u8,0#u16,none,false,none,.from headers (by simp [headers]; scalar_tac),
    .from [97#u8,97#u8,98#u8] (by simp; scalar_tac),.new _,.new _,.new _,0#usize,none,(),.new _,(),0#usize,.new _,.new _,
    Array.repeat 17#usize 0#u32,.new _,.new _,.from lengths (by simp [lengths]; scalar_tac),.from classes (by simp [classes]; scalar_tac),
    0#u64,(),0#u64,false,(),false,false,false,false,.new _,.new _,.new _,none⟩

/-- `aa` has number 7. -/
private def names : selection.Wanted Unit :=
  ⟨fun _ text => ok (if text.val.map (·.val) = [97,97] then some 7#u32 else none),fun _ _ => ok ()⟩

private def walk : Nat → selection.Selection → Option (List Nat)
  | 0,_ => none
  | n+1,s => match (s.advance names file ()).match with
    | .ok (some (i,_),s') => (walk n s').map (i.val :: ·)
    | .ok (none,_) => some []
    | _ => none

/-- The sections that `__start_aa` selects without `link_order`. The length test lets only names of two bytes through. -/
def Selected : Option (List Nat) := match (selection.Selection.start names file () false 4#u64).match with
  | .ok s => walk 20 s
  | _ => none

/-- The same, for the parts of the walk. -/
def Selected.order := Selected
def Selected.start := Selected
def Selected.length := Selected

/-- What is left of `__start_x`, `__stop_y`, `__start_` and `x`. -/
def MarkerNames : Option (List (Option (List Nat))) :=
  let spell (s : String) (h : (s.toList.map fun c => Std.U8.ofNat (c.toNat % 256) (by scalar_tac)).length ≤ Std.Usize.max) := Slice.from _ h
  [spell "__start_x" (by simp; scalar_tac),spell "__stop_y" (by simp; scalar_tac),spell "__start_" (by simp; scalar_tac),spell "x" (by simp; scalar_tac)].mapM fun name_ =>
    match (bald_resolve_types.start_stop_suffix name_).match with
    | .ok o => some (o.map fun s => s.val.map (·.val))
    | _ => none

/-- The numbers of `a`, `b` and `a` again, and how many names there are then. -/
def NumberedMarkers : Option (List Nat × Nat) :=
  let a : Slice Std.U8 := .from [97#u8] (by simp; scalar_tac)
  let b : Slice Std.U8 := .from [98#u8] (by simp; scalar_tac)
  match (do
    let names ← Names.Insts.CoreDefaultDefault.default
    let (i,names) ← names.add a
    let (j,names) ← names.add b
    let (k,names) ← names.add a
    ok ([i.val,j.val,k.val],names.list.val.length)).match with
  | .ok x => some x
  | _ => none

end SelectionCases
