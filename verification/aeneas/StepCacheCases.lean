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

end StepCacheCases
