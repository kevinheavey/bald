import PeImageRelocations
import ByName

/-! Observations of the shared steps and of section numbers. -/
open Aeneas Aeneas.Std Result bald_pe_image_relocations
namespace PeRelocationCases

def slots (g : Std.U32) (p : relocations.Pairs) : relocations.Slots := ⟨g,.from [p] (by simp; scalar_tac),alloc.vec.Vec.new _,alloc.vec.Vec.new _⟩

def full (g : Std.U32) : relocations.Pairs := ⟨g,2#u32,Array.make 2#usize [(5#u16,123#u32),(6#u16,234#u32)]⟩

/-- Start a section with two symbols, and look for a type that the first symbol had before. -/
def started (g old : Std.U32) : Option (Nat × List (Option Nat)) :=
  match (do
    let (n,t) ← relocations.Slots.start (slots g (full old)) 2#usize
    let hits ← t.pairs.val.mapM fun p => relocations.Pairs.find p n 5#u16
    ok (n,hits)).match with
  | .ok (n,hits) => some (n.val,hits.map (·.map (·.val)))
  | _ => none

/-- The generation wraps to one, which an old stamp also holds. -/
def CacheWrap := started 4294967295#u32 1#u32
def CacheStale := started 7#u32 7#u32

/-- Three types arrive at one symbol. Then look for each. -/
def filled : Option (List Bool × List (Option Nat)) :=
  match (do
    let (a,p) ← relocations.Pairs.insert (full 3#u32) 4#u32 7#u16 0#u32
    let (b,p) ← relocations.Pairs.insert p 4#u32 8#u16 1#u32
    let (c,p) ← relocations.Pairs.insert p 4#u32 9#u16 2#u32
    let hits ← [5#u16,7#u16,8#u16,9#u16].mapM fun kind => relocations.Pairs.find p 4#u32 kind
    ok ([a,b,c],hits)).match with
  | .ok (stored,hits) => some (stored,hits.map (·.map (·.val)))
  | _ => none

def CacheFill := filled
def CacheKind := filled

/-- The header number after 65,534 and 65,535 sections. -/
def SectionLimit : List (Option (Option Nat)) :=
  [65534#usize,65535#usize].map fun i => match (bald_pe_image_section_layout.next_section_number i).match with
    | .ok (.Ok n) => some (some n.val)
    | .ok (.Err _) => some none
    | _ => none

/-- The number in an absolute symbol's field. -/
def SectionSentinel : List (Option (Option Nat)) :=
  [(3#usize,10#u16),(65535#usize,13#u16),(3#usize,11#u16)].map fun (n,k) =>
    match (bald_pe_relocation_routing.absolute_section_number n k).match with
    | .ok r => some (r.map (·.val))
    | _ => none

/-! ## One field -/

-- The tables that Bald looks into are functions and lists here. No example reaches the other types.
by_name Foreign Unit where
  | bald_coff_index.symbols.Symbols := List bald_coff_types.Symbol
  | bald_pe_placements.Placements := List Bool
  | bald_pe_names.names.NameMap := fun V => List Std.U8 → Option V
  | bstr.bstring.BString := Slice Std.U8
  | core.iter.sources.successors.Successors := fun T _ => List T
  else by intros; exact Unit

def slice {α : Type} (l : List α) (h : l.length ≤ Std.Usize.max := by simp; scalar_tac) : Slice α := .from l h

/-- The bytes of a short name before the first zero. -/
def bytes (s : bald_coff_types.Symbol) : Slice Std.U8 :=
  .from (s.name_raw.val.takeWhile (· != 0#u8)) (by
    have := (List.takeWhile_sublist (p := (· != 0#u8)) (l := s.name_raw.val)).length_le
    have : s.name_raw.val.length = 8 := by simp
    scalar_tac)

/-- Section `n` of the object is at offset `16 n` of output section 1, if it stays. -/
def place (n : Nat) (kept : Bool) : bald_pe_write_plan.Placement :=
  ⟨0#u32,1#u32,⟨BitVec.ofNat 64 (16*n)⟩,if kept then .Retained else .Discarded,false,false⟩

-- What the examples look up. Nothing else matters.
by_name Calls Unit where
  | bald_coff.CoffObject.symbol_name := fun _ s => ok (bytes s)
  | bald_coff.CoffObject.section_data := fun _ _ => ok (slice [8#u8,0#u8,0#u8,0#u8])
  | bald_coff_index.section_headers.SectionHeaders.Insts.CoreOpsDerefDerefSliceSectionHeader.deref := fun _ => ok (slice [by blank])
  | bald_coff.CoffObject.weak_fallback_index := fun _ i => ok (if i = 1#u32 then some 2#u32 else none)
  | bald_coff_index.symbols.Symbols.get := fun (l : List bald_coff_types.Symbol) i => ok l[i.val]?
  | bald_pe_placements.Placements.get := fun (l : List Bool) i => ok (l[i.val]?.map (place i.val))
  | bald_pe_placements.Placements.len := fun (l : List Bool) => if h : l.length ≤ Std.Usize.max then ok (.ofNatCore l.length (by scalar_tac)) else fail .panic
  -- The numbers of the sections, and with each its place.
  | bald_pe_placements.Placements.kept := fun (l : List Bool) =>
      if h : (l.mapIdx place).length ≤ Std.Usize.max then ok ⟨⟨⟨none,(),some ⟨((List.range l.length).map fun n => (⟨BitVec.ofNat 64 n⟩ : Std.U64) : List Std.U64),0#usize⟩⟩,⟨.from (l.mapIdx place) h,0⟩⟩,()⟩ else fail .panic
  | core.iter.sources.successors.Successors.Insts.CoreIterTraitsIteratorIterator.next := fun _ (l : List _) => ok (l.head?,l.tail)
  | bald_pe_placements.Slots.sections.closure.closure_2.Insts.CoreOpsFunctionFnMutTupleU64Usize.call_mut := fun c n => ok (UScalar.cast .Usize n,c)
  | bald_pe_placements.Placements.kept.closure.Insts.CoreOpsFunctionFnMutTupleShared2PairUsizeShared1PlacementBool.call_mut := fun c _ => ok (true,c)
  | bald_pe_names.names.NameMap.get := fun _ m n => ok (m n.val)
  | std.collections.hash.set.HashSet.is_empty := fun s => ok s.keys.isEmpty
  | bstr.bstring.BString.Insts.CoreBorrowBorrowSliceU8.borrow := fun s => ok s
  | bald_pe_resolve_target.fallback_dropped := fun _ _ _ => ok false
  | bald_pe_resolve_target.dropped_local := fun _ _ _ _ => ok (.Err ())
  | bald_pe_resolve_target.listed := fun _ _ _ _ => ok (.Err ())
  | Shared0T.Insts.CoreBorrowBorrow.borrow := fun x => ok x
  | P.Insts.CoreOpsFunctionFnOnceTupleShared0PlacementBool.call_once := fun f p => f p
  | bald_pe_write_plan.Def.Insts.CoreCloneClone.clone := fun d => ok d
  | P.Insts.CoreOpsFunctionFnOnceTupleNonZeroT.call_once := fun _ f x => f x
  else by intros; first | (refine ok ?_; blank) | exact fail .panic

def inputs : relocations.RelocationInputs :=
  let i : relocations.RelocationInputs := by blank
  {i with opts := {i.opts with image_base := 0x400000#u64}}

/-- A section of a program for x64. -/
def section_ : relocations.Decide :=
  let d : relocations.Decide := by blank
  {d with inputs, machine := 0x8664#u16}

def address : bald_pe_write_types.RelocTarget := ⟨0x1000#u64,.Image none⟩
def number : bald_pe_write_types.RelocTarget := ⟨5#u64,.Absolute⟩

/-- The type and the bytes of the short form of an address of 64 bits. -/
def quick (t : bald_pe_write_types.RelocTarget) : Option (Option Nat) :=
  match (relocations.Decide.plan section_ t 1#u16).match with
  | .ok (.Ok p) => some (match p.fast with | .Address64 a => some a.val | _ => none)
  | _ => none

/-- The program moves, so the address contains its base. -/
def FieldPlanned := quick address
/-- A number doesn't move with the program. -/
def FieldNumber := quick number

def site (kind : Std.U16) : relocations.FieldSite :=
  let s : relocations.FieldSite := by blank
  {s with rva := 0x2000#u64, reloc := ⟨4#u32,0#u32,kind⟩}

def planned (t : bald_pe_write_types.RelocTarget) : relocations.Plan :=
  let p : relocations.Plan := by constructor <;> first | exact t | blank
  {p with fast := .No}

def FieldAim : Option (Nat × Bool) :=
  match (relocations.aim (by blank) inputs.prepared (site 1#u16) (planned number)).match with
  | .ok (.Ok (a,b)) => some (a.val,b)
  | _ => none

/-- An address of 32 bits in a program for i386: the contents and the base relocations. -/
def FieldInput : Option (List Nat × List (Nat × Nat)) :=
  match (relocations.write (by blank) inputs (by blank) 0x14c#u16 (Slice.from (List.replicate 8 0#u8) (by scalar_tac)) (site 6#u16) (planned address) (alloc.vec.Vec.new _)).match with
  | .ok (.Ok _,file,moves) => some (file.val.map (·.val),moves.val.map fun m => (m.1.val,m.2.val))
  | _ => none

/-- A third type at a symbol goes to the map. Look for it and for type 0. -/
def StepMemo : Option (List (Option Nat)) :=
  match (do
    let (_,s,memo) ← relocations.keep (slots 3#u32 (full 3#u32)) ⟨[]⟩ 3#u32 ⟨0#u32,0#u32,7#u16⟩ .Skip true
    [7#u16,0#u16].mapM fun kind => relocations.known s.pairs.deref memo 3#u32 ⟨0#u32,0#u32,kind⟩).match with
  | .ok found => some (found.map (·.map (·.val)))
  | _ => none

/-- The addresses in the list of base relocations, for a section's field from its step. -/
def FieldApplied : Option (List Nat) :=
  let f : relocations.Fields := by blank
  let s : relocations.State := by blank
  let s := {s with slots := ⟨3#u32,alloc.vec.Vec.new _,.from [.Apply (planned address)] (by simp; scalar_tac),alloc.vec.Vec.new _⟩}
  match (relocations.Fields.Insts.Bald_pe_fast_relocFieldsStepsStateError.apply {f with machine := 0x14c#u16} s (Slice.from (List.replicate 8 0#u8) (by scalar_tac)) 0#usize
      ⟨4#u32,0#u32,6#u16⟩ 0x2000#u64 0#usize (alloc.vec.Vec.new _)).match with
  | .ok (_,_,_,moves) => some (moves.val.map (·.1.val))
  | _ => none

/-! ## The target of a relocation -/

/-- `w` is a weak name, whose fallback `z` is the number seven. `n` is defined as a number here, but an earlier file has it. `l` is a label in the
first section, and `m` one in the second, which is not in the image. -/
def symbol (c : Std.U8) (value : Std.U32) (part : Std.I32) (storage : Std.U8) : bald_coff_types.Symbol :=
  ⟨Array.make 8#usize [c,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8],0#u32,value,part,0#u16,storage,0#u8⟩
def symbols : List bald_coff_types.Symbol :=
  [symbol 108#u8 4#u32 1#i32 3#u8,symbol 119#u8 0#u32 0#i32 105#u8,symbol 122#u8 7#u32 (-1)#i32 2#u8,symbol 110#u8 9#u32 (-1)#i32 2#u8,
   symbol 109#u8 4#u32 2#i32 3#u8,symbol 106#u8 0#u32 0#i32 2#u8,symbol 97#u8 0#u32 0#i32 2#u8,symbol 113#u8 0#u32 0#i32 2#u8]

abbrev Name := Slice Std.U8
def one (c : Std.U8) : Name := slice [c]
def imported (c : Std.U8) : Name := slice [95#u8,95#u8,105#u8,109#u8,112#u8,95#u8,c]

/-- `n` is at 5000 and `d` at 6000, the import slot of `x` at 7000 and the jump of `j` at 8000. `w` falls back to `d`, `a` is another name for `j`, and `q`
for `__imp_x`. -/
def context : bald_pe_resolve_target.RelocTargetContext where
  objects := Slice.new _
  absolutes := ⟨[(one 122#u8,7#u64)]⟩
  unresolved := ⟨[]⟩
  definitions := fun n => if n = [110#u8] then some ⟨5000#u64,1#u32,none⟩ else if n = [100#u8] then some ⟨6000#u64,1#u32,none⟩ else none
  alternate_names := ⟨[(one 97#u8,one 106#u8),(one 113#u8,imported 120#u8)]⟩
  coff_weak := ⟨[(one 119#u8,one 100#u8)]⟩
  local_rvas := .Placed symbols [true,false] (slice [0#u64,4096#u64]) none
  placements := [true,false]
  comdats := Slice.new _
  import_slot_rvas := ⟨[(one 120#u8,7000#u64)]⟩
  thunk_rvas := ⟨[(one 106#u8,8000#u64)]⟩
  x64_import_slots := none
  null_weak := ⟨[]⟩

def object : bald_coff.CoffObject :=
  let o : bald_coff.CoffObject := by blank
  {o with symbols, header := {o.header with machine := 0x8664#u16}}

/-- Whether it is a number, and the address or the number. -/
def target (i : Std.U32) : Option (Bool × Nat) :=
  match symbols[i.val]? with
  | none => none
  | some s => match (bald_pe_resolve_target.resolve_target object s i context .Forbid).match with
    | .ok (.Ok t) => some (match t.kind with | .Image _ => false | _ => true,t.rva.val)
    | _ => none

/-- The label is at 4096+4, the weak name is the number seven, `n` is where the earlier file has it, and nothing can lead to `m`. -/
def ResolveNull := target 1#u32
def ResolveOuter := target 3#u32
def ResolveKept := (target 0#u32,target 4#u32)
def ResolveThunk := target 6#u32
def ResolveSlot := target 7#u32

/-- No weak name has a fallback of its own here. -/
def nowhere : core.ops.function.Fn Unit Name (Option bald_pe_write_plan.Def) where
  FnMutInst := { FnOnceInst := { call_once := fun _ _ => ok none }, call_mut := fun _ _ => ok (none,()) }
  call _ _ := ok none

/-- What a table of handlers lists for a name. -/
def listed (n : Name) : Option Nat :=
  match (bald_pe_resolve_target.guard.search nowhere n context false ()).match with
  | .ok (some (.Definition d)) => some d.rva.val
  | .ok (some (.Import a)) => some a.val
  | _ => none

/-- `a` leads to the jump of `j`. Only a slot has the name `x`, and that is under `__imp_x`. -/
def ListedNumber := listed (one 97#u8)
def ListedThunk := listed (one 120#u8)
/-! ## The section of a target -/

/-- A section at 4096 with the number one. `/merge` has put the thread-local template into it, 16 bytes at 6144. -/
def layout : bald_pe_write_prepare.Prepared :=
  let s : bald_pe_write_plan.OutSec := by blank
  let one : core.num.nonzero.NonZero Std.U16 core.num.niche_types.NonZeroU16Inner := ⟨⟨1#u16,by decide⟩⟩
  {inputs.prepared with
    merged_tls := some 1#u32
    outsecs := .from [{s with number := some one, rva := 4096#u64, size := 4096#u64},{s with rva := 6144#u64, size := 16#u64}] (by simp; scalar_tac)}

/-- The offset of a variable at 6152 and the number of its section. -/
def housed : Option (Option Nat × Option Nat) :=
  match (bald_pe_relocation_routing.target_section ⟨6152#u64,.Image (some 0#u32)⟩ layout 0x8664#u16 11#u16).match with
  | .ok (.Ok (o,n)) => some (o.map (·.val),n.map (·.val))
  | _ => none

def HomeTemplate := housed
def HomeNumber := housed

/-! ## A section in the file -/

/-- Output section 1 is at 4096 in memory and at 512 in the file. Bald puts four bytes at offset 16 of it, in a file of `len` bytes. -/
def job (len : Std.Usize) : Option (Option (Nat × Nat × Nat)) :=
  let s : bald_pe_write_plan.OutSec := by blank
  let p := {inputs.prepared with outsecs := .from [s,{s with rva := 4096#u64, file_off := 512#u64, has_raw := true}] (by simp; scalar_tac)}
  match (relocations.section_job 0#usize 0#usize object (place 1 true) p len).match with
  | .ok (.Ok j) => some (j.map fun j => (j.file.start.val,j.file.end.val,j.rva.val))
  | _ => none

def PlaceFile := job 2048#usize
def PlaceMemory := job 1024#usize
/-- The file ends before the section does. -/
def PlaceEnd := (job 532#usize,job 531#usize)

/-! ## All sections, and the lists of the workers -/

/-- Whether Bald gets through an object with one section, when the caller fails at each section that it gets. -/
def JobsGiven : Option Bool :=
  let refuse : core.ops.function.FnMut Unit relocations.SectionJob (core.result.Result Unit anyhow.Error) := ⟨⟨fun _ _ => ok (.Err ())⟩,fun _ _ => ok (.Err (),())⟩
  let s : bald_pe_write_plan.OutSec := by blank
  let p := {inputs.prepared with
    outsecs := .from [s,{s with rva := 4096#u64, file_off := 512#u64, has_raw := true}] (by simp; scalar_tac)
    placements := .from [([true] : List Bool)] (by simp; scalar_tac)}
  match (relocations.object_jobs refuse 0#usize object p 1024#usize ()).match with
  | .ok (.Ok _) => some true
  | .ok (.Err _) => some false
  | _ => none

/-- Two workers, with a base relocation each. -/
def ListsInOrder : Option (List Nat) :=
  let of (a : Std.U64) : relocations.Applied := ⟨.from [(a,10#u16)] (by simp; scalar_tac),.new _,.new _⟩
  match (relocations.concat () (.from [.Ok (of 4096#u64),.Ok (of 8192#u64)] (by simp; scalar_tac))).match with
  | .ok (.Ok a) => some (a.base_relocations.val.map (·.1.val))
  | _ => none
end PeRelocationCases

