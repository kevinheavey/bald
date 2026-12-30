import ResourceMerge
import ResourceObject
import ResourceHeld
import ResourceCases

/-! `merge_reads` for two resources of a program: an icon image and a manifest that isn't the default one. `#guard` runs the merge. -/
open Aeneas Aeneas.Std Result bald_pe_resource_values
open PeLink PeLink.Meaning ResourceMerge ResourceRead ResourceFill ResourceHeld ResourceCases
namespace ResourceMergeExample

def icon : merge.Piece := piece 3#u32 1033#u32 [40#u8,0#u8] (by simp; scalar_tac)
def manifest : merge.Piece := piece 24#u32 1033#u32 [60#u8,97#u8] (by simp; scalar_tac)
def pieces : Slice merge.Piece := .from [manifest,icon] (by simp; scalar_tac)

/-- The memory with the tree as Bald wrote it, at the start of the image. -/
theorem stands {types : Slice tree.Typed} {gnu : Bool} {out : alloc.vec.Vec Std.U8} {relocations : alloc.vec.Vec Std.Usize}
    (h : tree.write types gnu = ok (some (out,relocations))) : Placed (held out.val) 0 out.val (relocations.val.map (·.val)) := by
  obtain ⟨s,is,complete⟩ := write_reads h
  refine ⟨fun p n room _ => by rw [Nat.zero_add]; exact number room,fun r mem => ?_⟩
  obtain ⟨_,_,_,waits⟩ := complete.words r mem
  rw [Nat.zero_add,Nat.add_zero]
  exact number (by have := waits.room; rwa [is] at this)

#guard match (merge.merge pieces ⟨true,false⟩).match, (merge.merge pieces ⟨false,false⟩).match with
  | .ok a, .ok b => a.tree.isSome && b.tree.isSome && a.clashes.val.length + b.clashes.val.length == 0
  | _, _ => false

/-- Windows finds both. -/
theorem both {l : Link} {out : alloc.vec.Vec Std.U8} {relocations : alloc.vec.Vec Std.Usize} {manifests}
    (run : merge.merge pieces ⟨l.options.bfd,false⟩ = ok ⟨some (out,relocations),alloc.vec.Vec.new _,manifests⟩) :
    ∃ t found, (held out.val).resourcesAt 0 out.val.length = .ok t ∧ (held out.val).stock t = .ok found ∧ found.length ≥ 2 := by
  have small : Small pieces.val := by
    intro p mem
    simp only [pieces,Slice.from_val,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl <;> simp [manifest,icon,piece]
  have placed : Placed (held out.val) 0 out.val (relocations.val.map (·.val)) := by
    obtain ⟨_,_,_,ts,_,_,_,_,write⟩ := merge_run run (by simp)
    exact stands write
  obtain ⟨t,found,read,stock,stocks⟩ := merge_reads run (by simp) rfl small placed rfl
  refine ⟨t,found,read,stock,?_⟩
  have has : ∀ p ∈ [manifest,icon], ∃ f ∈ found, f.key = (pieceOf p).key := by
    intro p mem
    refine (stocks.1 (pieceOf p) (List.mem_map_of_mem (by simpa [pieces] using mem))).resolve_right ?_
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl <;> simp [ResourceKey.replaced,pieceOf,manifest,icon,piece,idOf]
  obtain ⟨f,mf,ef⟩ := has manifest (by simp)
  obtain ⟨g,mg,eg⟩ := has icon (by simp)
  have ne : f ≠ g := by
    rintro rfl
    rw [ef] at eg
    simp [pieceOf,manifest,icon,piece,idOf] at eg
  match found, mf, mg with
  | [x], mf, mg => simp only [List.mem_singleton] at mf mg; exact absurd (mf.trans mg.symm) ne
  | _ :: _ :: _, _, _ => simp

#guard match (object.wrap (.from [7#u8,8#u8] (by simp; scalar_tac)) (.from [1#usize] (by simp; scalar_tac)) 34404#u16 5#u32).match with
  | .ok (some _) => true
  | _ => false

/-- The object of `ResourceCases.wrapped`: two bytes with a relocation at the second. The Lean linker reads it as that. -/
theorem read_back {out : alloc.vec.Vec Std.U8} (run : object.wrap (.from [7#u8,8#u8] (by simp; scalar_tac)) (.from [1#usize] (by simp; scalar_tac)) 34404#u16 5#u32 = ok (some out)) :
    ∃ o, PeLink.readObject "resources" ⟨(PeBytes.raw out.val).toArray⟩ = Except.ok o ∧ o.sections.size = 1 :=
  ⟨_,ResourceObject.wrap_reads (m := .x64) rfl run (by simp) (by simp) "resources",rfl⟩

#print axioms both
#print axioms read_back
end ResourceMergeExample
