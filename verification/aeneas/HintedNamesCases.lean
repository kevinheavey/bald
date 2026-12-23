import LayoutBinHinted

/-! Two hinted names in a table that has another section first. -/
open Aeneas Aeneas.Std Result
open bald_layout_bin_hinted
open bald_layout_script_types (OutSecs)
open bald_layout_merge_types (OutputSection OutputSectionId)
namespace HintedNamesCases

/-- Name `k` is the byte `k`. -/
private instance : Foreign Unit := ⟨fun k => ok (Array.make 1#usize [UScalar.cast .U8 k]).to_slice⟩

private def start : OutSecs := ⟨false,alloc.vec.Vec.new _,[],⟨[]⟩⟩

private def other : Slice Std.U8 := (Array.make 1#usize [9#u8]).to_slice

private def value {α β} (r : Result α) (f : α → β) : Option β :=
  match r.match with
  | .ok a => some (f a)
  | _ => none

/-- The second lookup of a name. -/
def HintedStore : Option Nat :=
  value (do
    let (_,out) ← start.get_sec_for other 0#u64 1#u32 true
    let cache ← HintedSections.new
    let (_,cache,out) ← cache.section out 1#usize 0#u64 1#u32
    let (i,_,_) ← cache.section out 1#usize 0#u64 1#u32
    ok i) UScalar.val

/-- The type that a section gets from inputs of two types. -/
def HintedType : Option (List Nat) :=
  value (do
    let cache ← HintedSections.new
    let (_,cache,out) ← cache.section start 1#usize 0#u64 8#u32
    let (_,_,out) ← cache.section out 1#usize 0#u64 14#u32
    ok out) (·.secs.val.map (·.sh_type.val))

/-- The number of sections after two inputs of one name. -/
def LldAdded : Option Nat :=
  value (do
    let (_,out) ← start.get_sec_for other 0#u64 1#u32 true
    let (_,out) ← out.get_sec_for other 0#u64 7#u32 true
    ok out) (·.secs.val.length)

/-- GNU mode: an input with contents, then two without. The class keeps them apart. -/
private def gnu : Option (List Nat) :=
  value (do
    let (i,out) ← start.get_or_add true other 2#u64 1#u32
    let (j,out) ← out.get_or_add true other 2#u64 8#u32
    let (k,_) ← out.get_or_add true other 2#u64 8#u32
    ok [i,j,k]) (·.map UScalar.val)

def GnuOrphan : Option (List Nat) := gnu
def GnuStatement : Option (List Nat) := gnu
def GnuEmpty : Option (List Nat) := gnu

end HintedNamesCases
