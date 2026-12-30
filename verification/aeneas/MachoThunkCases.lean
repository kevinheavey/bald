import MachoThunks

/-! Thunks at the edges of a page and of a branch's reach. -/
open Aeneas Aeneas.Std Result bald_macho_thunks
namespace MachoThunkCases

def word (l : List Std.U8) (k : Nat) : Nat :=
  ((l.drop k).take 4).foldr (fun b rest => b.val + 256 * rest) 0

/-- The first word of a thunk, or none if the encoder refuses it. -/
def first (at_ target : Std.U64) : Option (Option Nat) :=
  match (encode at_ target).match with
  | .ok (.Ok bytes) => some (some (word bytes.val 0))
  | .ok (.Err _) => some none
  | _ => none

def reach (place target : Std.U64) : Option Bool :=
  match (direct place target).match with
  | .ok b => some b
  | _ => none

def ThunkPage := first 0xffc#u64 0x8001000#u64
def ThunkRange := first 0#u64 0x100000000#u64
def ThunkReach := reach 0#u64 0x8000000#u64
def ThunkAlign := reach 0#u64 2#u64

/-! ### Two atoms that call each other's symbols -/

def observed {α : Type} (r : Result α) : Option α := match r.match with | .ok x => some x | _ => none
def vec {α : Type} (n : Std.Usize) (x : Array α n) : alloc.vec.Vec α := alloc.slice.Slice.into_vec (Array.to_slice x)
def none_ {α : Type} : alloc.vec.Vec α := alloc.vec.Vec.new α

/-- 16 bytes with a call of the first symbol, 16 bytes past it. -/
def atom : bald_macho_input.MachoSection :=
  ⟨toStr "__TEXT",toStr "__text",0#u64,0x10#u64,0#u32,2#u32,0#u64,0#u32,0#u32,
    vec 2#usize (Array.make 2#usize [⟨0#i32,0xa4000010#u32⟩,⟨0#i32,0x2d000000#u32⟩]),none⟩

def file : Result bald_macho_input.MachoObject := do
  let text ← toStr "a.o" |> alloc.string.String.Insts.CoreConvertFromShared0Str.from
  ok { copy_hashes := none, «name» := text, data := Array.to_slice (Array.make 1#usize [0#u8]), cputype := 0x100000c#i32, cpusubtype := 0#i32
       flags := 0#u32, layout_order := 0#u32, platform := 1#u8, minimum_os := 0#u32, has_weak_definitions := false, lto_generated := false
       lto_mtime := 0#u32, lto_weak_losers := none, sections := vec 2#usize (Array.make 2#usize [atom,atom])
       symbols := vec 1#usize (Array.make 1#usize [⟨0#u32,1#u8,0#u8,0#u16,0#u64⟩]), references := ()
       has_indirect_symbols := false, sym_name_lens := .from [] (by simp), sym_name_starts := .from [] (by simp), sym_name_hashes := .from [] (by simp)
       linker_options := none_, optimization_hints := none_, data_in_code := (0#u32,0#u32), sym_sect := none_, strtab_off := 0#usize, strtab_len := 0#usize }

def nothing : BranchThunks := ⟨⟨[]⟩,⟨[]⟩,⟨[]⟩⟩

/-- The thunks of two atoms, each with two calls of its name: the place of each, and whether the call writes it. -/
def slots (first second : Std.U32) : Option (List (Nat × Bool)) := observed do
  let x ← file
  let calls := fun n => vec 2#usize (Array.make 2#usize [⟨0#u32,0#u64,.Name n⟩,⟨1#u32,4#u64,.Name n⟩])
  let (_,th) ← place_islands nothing (vec 2#usize (Array.make 2#usize [(0#u64,⟨0#u32,0#u32⟩,calls first),(0x10#u64,⟨0#u32,1#u32⟩,calls second)]))
    (Array.to_slice (Array.make 1#usize [x])) (0#u32,4#u64) false
  ok (th.sites.entries.reverse.map fun e => (e.2.offset.val,e.2.writes))

/-- The second atom's island comes after the first one's. -/
def ThunkIsland := slots 5#u32 6#u32
/-- One call writes the thunk for all four. -/
def MAC3 := slots 5#u32 5#u32

/-- Whether a call with an addend shares a thunk with those that have none. -/
def ThunkAddend : Option Bool := observed do
  let x ← file
  let (s,_) ← sites.closure_1.Insts.CoreOpsFunctionFnMutTuplePairUsizeShared1RelocationInfoSite.call_mut
    (atom,x,⟨vec 2#usize (Array.make 2#usize [0#usize,1#usize]),vec 1#usize (Array.make 1#usize [7#u32])⟩,⟨0#u32,0#u32⟩) (1#usize,⟨0#i32,0x2d000000#u32⟩)
  ok (match s.target with | .Name _ => true | _ => false)

def ThunkShift : Option Nat := observed do
  let n ← island_shift (Array.to_slice (Array.make 1#usize [(0x10#u64,12#u64)])) 0x10#u64
  ok n.val

/-- A thunk at 8 does not fit an image of 16 bytes. -/
def ThunkField : Option Bool := observed do
  let text ← toStr "__text" |> alloc.string.String.Insts.CoreConvertFromShared0Str.from
  let image : Islands := ⟨Array.to_slice (Array.repeat 16#usize 0#u8),16#usize,()⟩
  let out : bald_macho_core.OutSec := ⟨text,text,0#u32,0#u32,⟨0x100#u64,0#u64⟩,0x4000#u64,0#u32,false,0#u32,0#u32,none_⟩
  let r ← route image (Array.to_slice (Array.make 1#usize [out])) ⟨⟨[((⟨0#u32,0#u32⟩,1#u32),⟨0#u32,8#u64,true⟩)]⟩,⟨[]⟩,⟨[]⟩⟩
    (⟨0#u32,0#u32⟩,1#usize) 0x4000#u64 0x10000000#u64
  ok (match r with | .Ok _ => true | .Err _ => false)

end MachoThunkCases
