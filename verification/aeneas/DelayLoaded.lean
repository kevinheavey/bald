import DelayGranted
import DelayLists
import PeLinkLoaded

/-! **Where the parts of Bald's delayed imports are**, for the claim's view of a file: the slots and handles in the writable part of the plan, and the code that loads a DLL in its code. -/
open Aeneas Aeneas.Std Result bald_pe_delay_import
open PeParts DelayStore DelayRead DelayTables
open DelayPlaces DelayArranged
namespace DelayLoaded

/-- Each part of a planned DLL is inside the plan's sizes. -/
structure Inside (machine : Machine) (t : Plan) (d : Dll) : Prop where
  slots : d.iat.val+width machine*d.imports.val.length ≤ t.writable_size.val
  handle : d.module.val+width machine ≤ t.writable_size.val
  resolver : d.resolver.val+resolverSize machine ≤ t.text_size.val

private theorem coded_up {n : Nat} : ∀ {is : List Import} {a b : Nat}, Coded n a is b → a ≤ b
  | [], _, _, h => Nat.le_of_eq h
  | _ :: _, _, _, ⟨le,rest⟩ => by have := coded_up rest; omega

private theorem resolved_in {machine : Machine} : ∀ {ds : List Dll} {a b : Nat}, Resolved machine a ds b → a ≤ b ∧ ∀ d ∈ ds, d.resolver.val+resolverSize machine ≤ b
  | [], _, _, h => by cases h; simp
  | _ :: _, _, _, ⟨own,rest⟩ => by
    obtain ⟨up,all⟩ := resolved_in rest
    have := coded_up own
    refine ⟨by omega,fun d mem => ?_⟩
    rcases List.mem_cons.mp mem with rfl | mem
    · exact up
    · exact all d mem

theorem inside {machine : Machine} {gs : List Library} {t : Plan} (h : Arranged machine gs t) : ∀ d ∈ t.dlls.val, Inside machine t d := by
  intro d mem
  obtain ⟨j,there⟩ := List.mem_iff_getElem?.mp mem
  have lt : j < gs.length := h.count ▸ (List.getElem?_eq_some_iff.mp there).1
  obtain ⟨e,there',fits⟩ := h.placed j _ (List.getElem?_eq_getElem lt)
  cases there.symm.trans there'
  have parts : room (width machine) gs = room (width machine) (gs.take j)+(gs[j].2.val.length*width machine+8+room (width machine) (gs.drop (j+1))) := by
    have split : gs = gs.take j ++ (gs[j] :: gs.drop (j+1)) := by rw [← List.drop_eq_getElem_cons lt,List.take_append_drop]
    refine (congrArg (room (width machine)) split).trans ?_
    rw [room_append]
    simp only [room,List.map_cons,List.sum_cons]
  have small : width machine ≤ 8 := by cases machine <;> decide
  refine ⟨?_,by rw [fits.handle,h.writable]; omega,(resolved_in h.code).2 d mem⟩
  rw [fits.iat,h.writable,parts,← fits.imports.length_eq,Nat.mul_comm (width machine) gs[j].2.val.length]
  omega

/-- **In the claim's view, Bald's late DLLs have their slots and handles in the writable part.** -/
theorem table_loads {machine : Machine} {gs : List Library} {t : Plan} {places : write.Places} (arranged : Arranged machine gs t) {b : ByteArray} {v : PeLink.View} (sound : PeLink.Sound b v)
    (same : v.machine = reference machine) (base : v.base = places.base.val) (directory : (v.directory 13).1 = places.data.val) (some_ : v.directory 13 ≠ (0,0))
    (found : Found (v.loads b) machine places t.dlls.val) :
    (∀ i ∈ v.imports.toList, i.delayed = true → i ∈ t.dlls.val.map (fun d => (libraryOf machine places d).imports) ∧
      ∀ s ∈ i.slots, places.writable.val ≤ s.1 ∧ s.1+v.machine.width ≤ places.writable.val+t.writable_size.val) ∧
    ∀ a ∈ v.handles.toList, places.writable.val ≤ a ∧ a+v.machine.width ≤ places.writable.val+t.writable_size.val := by
  have wide : v.machine.width = width machine := by rw [same]; cases machine <;> rfl
  obtain ⟨now,later,all,handles,early,late⟩ := sound.imports
  have are := PeLink.loads_delays sound some_ (by rw [same,base,directory]; exact found.imports) late
  have own := inside arranged
  rw [handles,all,are,wide]
  constructor
  · intro i mem is
    rcases List.mem_append.mp mem with mem | mem
    · rw [early.all_now i mem] at is; cases is
    · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp mem
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
      obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hq
      refine ⟨List.mem_map_of_mem hd,fun s hs => ?_⟩
      obtain ⟨k,name_,is⟩ := ImportPlanned.slot_mem.mp hs
      have lt : k < d.imports.val.length := by simpa [namesOf] using (List.getElem?_eq_some_iff.mp name_).1
      have := (own d hd).slots
      have row : width machine*(k+1) ≤ width machine*d.imports.val.length := Nat.mul_le_mul_left _ lt
      rw [Nat.mul_add,Nat.mul_one] at row
      rw [is]
      omega
  · intro a mem
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp mem
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hq
    have := (own d hd).handle
    change places.writable.val ≤ places.writable.val+d.module.val ∧ places.writable.val+d.module.val+_ ≤ _
    omega

/-- **Each function that gets a row in the exception table is in the plan's code.** -/
theorem rows_inside {machine : Machine} {gs : List Library} {t : Plan} (arranged : Arranged machine gs t) (places : write.Places) :
    ∀ d ∈ t.dlls.val, places.text.val ≤ (DelayLists.rowOf machine places d).start ∧ (DelayLists.rowOf machine places d).stop ≤ places.text.val+t.text_size.val := by
  intro d mem
  have := (inside arranged d mem).resolver
  have same : DelayLists.resolverSize machine = resolverSize machine := by cases machine <;> rfl
  unfold DelayLists.rowOf
  rw [same]
  dsimp only
  omega

#print axioms inside
#print axioms table_loads
#print axioms rows_inside
end DelayLoaded
