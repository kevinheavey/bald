import FrameServed
import FrameTaken

/-! What the collector's result says about the fragments that the writer gets: they lie one after another with an end mark behind the last (`Lined`), the table has a
row for each frame description, and each description names a header before it, one that says the same as its own. -/
open Aeneas Aeneas.Std Result
open bald_output_eh_record
open FrameBody (Frag)
open FrameGather (isFde Item)
open FrameServed (frag)
open FrameTaken (Known)
namespace FrameDrawn

abbrev Got := _root_.bald_eh_frame_collect.bald_layout_script_types.Frag

theorem lined : ∀ {gs : List Got} {at_ stop : Nat}, FrameCollect.Tight at_ gs stop → FrameFilled.Lined at_ (gs.map frag) ∧ stop = at_+((gs.map frag).map (·.len.val)).sum
  | [], _, _, h => by cases h; exact ⟨trivial,by simp⟩
  | g :: gs, at_, stop, ⟨here,rest⟩ => by
    obtain ⟨a,b⟩ := lined rest
    refine ⟨⟨here,a⟩,?_⟩
    simp only [List.map_cons,List.sum_cons] at b ⊢
    change stop = at_+(g.len.val+_)
    omega

theorem ends : ∀ {gs : List Got} {at_ stop : Nat}, FrameCollect.Tight at_ gs stop → at_ ≤ stop ∧ ∀ g ∈ gs, g.out_off.val+g.len.val ≤ stop
  | [], _, _, h => by cases h; exact ⟨Nat.le_refl _,by simp⟩
  | g :: gs, at_, stop, ⟨here,rest⟩ => by
    obtain ⟨a,b⟩ := ends rest
    refine ⟨by omega,fun h m => ?_⟩
    rcases List.mem_cons.mp m with rfl | m
    · omega
    · exact b h m

variable {σ : Type} [_root_.bald_eh_frame_collect.Foreign σ] {K : Type} [DecidableEq K]
variable {τ : Type} [Foreign τ] [Calls τ]
variable {eh : _root_.bald_eh_frame_collect.bald_layout_script_types.EhFrames (σ := σ)} {out : List (Item K × Nat)}

omit [DecidableEq K] in
/-- The section's size counts all fragments and the end mark. -/
theorem sized (made : FrameGather.Collected eh out) (some_ : out ≠ []) :
    FrameFilled.Lined 0 (eh.frags.val.map frag) ∧ eh.size.val = ((eh.frags.val.map frag).map (·.len.val)).sum+4 := by
  obtain ⟨a,b⟩ := lined made.tight
  exact ⟨a,by rw [made.size,ite_eq_right some_]; omega⟩

omit [DecidableEq K] in
/-- Fragment by fragment. -/
theorem drawn (made : FrameGather.Collected eh out) {f : Frag} (mem : f ∈ eh.frags.val.map frag) :
    ∃ (n : Nat) (x : Item K) (c : Nat) (g : Got), out[n]? = some (x,c) ∧ eh.frags.val[n]? = some g ∧ f = frag g ∧ FrameGather.Draws g (x,c) := by
  obtain ⟨g,m,rfl⟩ := List.mem_map.mp mem
  obtain ⟨n,lt,rfl⟩ := List.mem_iff_getElem.mp m
  have len := made.frags.length_eq
  have := (List.forall₂_iff_get.mp made.frags).2 n lt (by omega)
  refine ⟨n,(out[n]'(by omega)).1,(out[n]'(by omega)).2,_,by rw [List.getElem?_eq_getElem (by omega)],List.getElem?_eq_getElem lt,rfl,?_⟩
  simpa using this

omit [DecidableEq K] in
/-- Each fragment ends before the next one starts. -/
theorem before (made : FrameGather.Collected eh out) {d n : Nat} {g h : Got} (lt : d < n) (hg : eh.frags.val[d]? = some g) (hh : eh.frags.val[n]? = some h) :
    g.out_off.val+g.len.val ≤ h.out_off.val := by
  have a := FrameCollect.Tight.offset made.tight d _ hg
  have b := FrameCollect.Tight.offset made.tight n _ hh
  have split := List.take_append_drop (d+1) (eh.frags.val.take n)
  rw [List.take_take,Nat.min_eq_left (by omega)] at split
  rw [a,b,← split,List.take_add_one,hg]
  simp only [Option.toList_some,List.map_append,List.map_cons,List.map_nil,List.sum_append,List.sum_cons,List.sum_nil]
  omega

/-- **The header that a description names** is a fragment before it, whose key is that of the description's own header. -/
theorem owner (made : FrameGather.Collected eh out) (linked : FrameGather.Linked out) {n : Nat} {x : Item K} {c : Nat} (at_ : out[n]? = some (x,c)) (fde : isFde x.record = true) :
    ∃ (y : Item K) (g h : Got), out[c]? = some (y,c) ∧ isFde y.record = false ∧ y.key = x.key ∧ eh.frags.val[c]? = some g ∧ FrameGather.Draws g (y,c) ∧
      eh.frags.val[n]? = some h ∧ g.out_off.val+g.len.val ≤ h.out_off.val := by
  obtain ⟨own,lt⟩ := linked n x c at_
  rw [ite_eq_left fde] at lt
  obtain ⟨e,there,no,key⟩ := FrameGather.owner_there own
  obtain ⟨y,d⟩ := e
  have := (linked c y d there).2
  simp only at no key
  rw [no] at this
  simp only [Bool.false_eq_true,ite_false] at this
  subst this
  have len := made.frags.length_eq
  have inC := (List.getElem?_eq_some_iff.mp there).1
  have inN := (List.getElem?_eq_some_iff.mp at_).1
  have drawn := (List.forall₂_iff_get.mp made.frags).2 d (by omega) inC
  simp only [List.get_eq_getElem,(List.getElem?_eq_some_iff.mp there).2] at drawn
  refine ⟨y,_,_,there,no,key,List.getElem?_eq_getElem (by omega),drawn,List.getElem?_eq_getElem (by omega),?_⟩
  exact before made lt (List.getElem?_eq_getElem (by omega)) (List.getElem?_eq_getElem (by omega))

#print axioms sized
#print axioms drawn
#print axioms owner
end FrameDrawn
