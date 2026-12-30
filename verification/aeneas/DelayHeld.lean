import DelayLoaded
import ImportLoaded
import DelayLists
import PeLinkHeld

/-! Bald's tables of imports have the memory that `Laid.clear_added` asks for ([PeLinkHeld](../PeLinkHeld.lean)): the slots of all DLLs, the functions that load late ones, and the
pointers that move with the image. -/
open Aeneas Aeneas.Std Result bald_pe_delay_import
open PeParts DelayStore DelayRead DelayTables
open DelayPlaces DelayArranged
open PeLink.Meaning (Laid Need Key)
namespace DelayHeld

/-- The slots of DLLs that load at once are in the import table, and those of late DLLs in the writable part of theirs. -/
theorem slots_held {y : Laid} {need : Key → Need} {v : PeLink.View} {w : Nat} {first last : Nat × Nat} {now later : List PeLink.Import} (all : v.imports.toList = now ++ later)
    (early : now ≠ [] → y.Table need first.1 first.2) (late : later ≠ [] → y.Table need last.1 last.2)
    (one : ∀ i ∈ now, ∀ s ∈ i.slots, first.1 ≤ s.1 ∧ s.1+w ≤ first.1+first.2) (two : ∀ i ∈ later, ∀ s ∈ i.slots, last.1 ≤ s.1 ∧ s.1+w ≤ last.1+last.2) :
    ∀ m ∈ v.imports.toList, ∃ from_ size, y.Table need from_ size ∧ ∀ s ∈ m.slots, from_ ≤ s.1 ∧ s.1+w ≤ from_+size := by
  intro m mem
  rw [all] at mem
  rcases List.mem_append.mp mem with mem | mem
  · exact ⟨_,_,early (List.ne_nil_of_mem mem),one m mem⟩
  · exact ⟨_,_,late (List.ne_nil_of_mem mem),two m mem⟩

private theorem coded_in {n : Nat} : ∀ {is : List Import} {a b : Nat}, Coded n a is b → a ≤ b ∧ ∀ i ∈ is, i.thunk.val+n ≤ b
  | [], _, _, h => ⟨Nat.le_of_eq h,by simp⟩
  | _ :: _, _, _, ⟨le,rest⟩ => by
    obtain ⟨up,all⟩ := coded_in rest
    refine ⟨by omega,fun i mem => ?_⟩
    rcases List.mem_cons.mp mem with rfl | mem
    · exact up
    · exact all i mem

private theorem thunks_in {machine : Machine} : ∀ {ds : List Dll} {a b : Nat}, Resolved machine a ds b → a ≤ b ∧ ∀ d ∈ ds, ∀ i ∈ d.imports.val, i.thunk.val+thunkSize machine ≤ b
  | [], _, _, h => ⟨Nat.le_of_eq h,by simp⟩
  | _ :: _, _, _, ⟨own,rest⟩ => by
    obtain ⟨up,all⟩ := thunks_in rest
    obtain ⟨up',here⟩ := coded_in own
    refine ⟨by omega,fun d mem i hi => ?_⟩
    rcases List.mem_cons.mp mem with rfl | mem
    · have := here i hi; omega
    · exact all d mem i hi

/-- **Every pointer of a late DLL that moves with the image is in its code or among its slots.** -/
theorem moves_inside {machine : Machine} {gs : List Library} {t : Plan} (arranged : Arranged machine gs t) (places : write.Places) :
    ∀ d ∈ t.dlls.val, ∀ s ∈ DelayLists.sitesOf machine places d, places.text.val ≤ s.1 ∧ s.1+width machine ≤ places.text.val+t.text_size.val ∨
      places.writable.val ≤ s.1 ∧ s.1+width machine ≤ places.writable.val+t.writable_size.val := by
  intro d mem s hs
  have own := DelayLoaded.inside arranged d mem
  obtain ⟨j,there⟩ := List.mem_iff_getElem?.mp mem
  have lt : j < gs.length := arranged.count ▸ (List.getElem?_eq_some_iff.mp there).1
  obtain ⟨e,there',fits⟩ := arranged.placed j _ (List.getElem?_eq_getElem lt)
  cases there.symm.trans there'
  unfold DelayLists.sitesOf at hs
  rw [fits.unload,List.append_nil] at hs
  rcases List.mem_append.mp hs with hs | hs
  · left
    cases machine with
    | Amd64 | Arm64 => cases hs
    | I386 =>
      have := own.resolver
      simp only [DelayLists.codeSites,List.mem_cons,List.mem_map] at hs
      rcases hs with rfl | ⟨i,hi,rfl⟩
      · simp only [resolverSize,width] at *; omega
      · have := (thunks_in arranged.code).2 d mem i hi
        simp only [thunkSize,width] at *; omega
  · right
    obtain ⟨⟨i,k⟩,hp,hs⟩ := List.mem_flatMap.mp hs
    simp only [DelayLists.pointers,List.mem_singleton] at hs
    subst hs
    have lt : k < d.imports.val.length := (List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp hp)).1
    have := own.slots
    have : k*width machine+width machine ≤ width machine*d.imports.val.length := by
      rw [← Nat.succ_mul,Nat.mul_comm]; exact Nat.mul_le_mul_left _ lt
    dsimp only
    omega

/-- So it is where `Laid.clear_added` wants it, if the layout has a place for both parts. -/
theorem moves_held {y : Laid} {need : Key → Need} {x : PeLink.Meaning.Selected} {l : PeLink.Meaning.Link} {machine : Machine} {gs : List Library} {t : Plan} (arranged : Arranged machine gs t) (places : write.Places)
    (code : y.Table need places.text.val t.text_size.val) (slots : y.Table need places.writable.val t.writable_size.val) :
    ∀ d ∈ t.dlls.val, ∀ s ∈ DelayLists.sitesOf machine places d, y.Holds need x l s.1 (width machine) := by
  intro d mem s hs
  have wide : 0 < width machine := by cases machine <;> decide
  rcases moves_inside arranged places d mem s hs with ⟨lo,hi⟩ | ⟨lo,hi⟩
  · exact code.holds wide lo hi
  · exact slots.holds wide lo hi

#print axioms slots_held
#print axioms moves_inside
#print axioms moves_held
end DelayHeld
