import PeImageRelocations

/-! Observations of the shared steps and of section numbers. -/
open Aeneas Aeneas.Std Result bald_pe_image_relocations
namespace StepCacheCases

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

instance : Foreign Unit := by constructor <;> intros <;> exact Unit

/-- A value whose content doesn't matter. -/
syntax "blank" : tactic
macro_rules | `(tactic| blank) => `(tactic| first
  | exact none | exact "" | exact false | exact () | exact 0#u8 | exact 0#u16 | exact 0#u32 | exact 0#u64 | exact 0#usize | exact alloc.vec.Vec.new _
  | exact Slice.from [] (by simp) | exact ⟨[]⟩ | (constructor! <;> blank))

/-- Nothing else matters. -/
instance : Calls Unit := by
  constructor <;> intros <;> first | (refine ok ?_; blank) | exact fail .panic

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

end StepCacheCases
